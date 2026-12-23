"""Trusted local Lean process boundary; producer source code is never executed."""
from pathlib import Path
from importlib.resources import files
import json,os,re,subprocess,sys,tempfile
from contextlib import contextmanager
from threading import RLock
from .budget import elapsed_deadlines_enabled
from .errors import require,VerificationError
from .codec import raw_digest
from .lean_audit import audit_declaration
from .._vendor.geolean.compiler_process import (
    COMPILER_DIAGNOSTIC_BYTES as COMPILER_DIAGNOSTIC_BYTES,
    _compiler_exited as _compiler_exited,
    _compiler_process as _compiler_process,
    _reap_compiler as _reap_compiler,
    compiler_resource_exhausted as compiler_resource_exhausted,
    require_compiler_success as require_compiler_success,
)

# Host-owned process policy. Bounded stack space accommodates kernel reduction
# of original-byte packets near the declared cap; producers cannot override it.
CHECKER_STACK_KIB = 65536

class LeanInstallation:
    def __init__(self,compiler,dependency_directory,*,environment_root=None,environment_manifest=None,
                 expected_environment=None,timeout=60,artifact_directory=None,owned_library=None,owned_library_digest=None,
                 owned_library_catalog=None,owned_library_catalog_digest=None,measure_compiler=False):
        from .proof_environment import ProofEnvironment
        require(timeout is None or (type(timeout) is int and timeout > 0),'LIMITS_INVALID')
        require(type(measure_compiler) is bool and (not measure_compiler or sys.platform in {'darwin','linux'}),
                'LEAN_MEASUREMENT_PLATFORM')
        require((owned_library is None)==(owned_library_digest is None),'OWNED_LIBRARY_APPROVAL','Supply both a host-selected library and its independent digest')
        require((owned_library_catalog is None)==(owned_library_catalog_digest is None) and
                (owned_library is None or owned_library_catalog is None), 'OWNED_LIBRARY_APPROVAL',
                'Select one host-approved library or catalog by path and digest')
        require(environment_root is not None and environment_manifest is not None and expected_environment is not None,'ENVIRONMENT_MANIFEST_REQUIRED','Supply a host-approved environment root, manifest and external manifest digest')
        self._proof_environment=ProofEnvironment(environment_root,environment_manifest,expected_environment)
        self._compiler=Path(compiler).resolve();self._dependencies=Path(dependency_directory).resolve();self.sources=Path(str(files('scicert.proofs'))).resolve();self.timeout=timeout
        self.proof_environment.require_selection(self.compiler,self.dependencies)
        self.proof_environment.verify()  # Before executing even compiler --version.
        self.artifact_directory=artifact_directory;self._compiled={};self._session_lock=RLock();self._session_depth=0;self._session_scopes=[];self._environment_epoch=0
        self._owned_libraries={}
        self.compiler_measurements=[] if measure_compiler else None
        self._approved_owned_library=(Path(owned_library),owned_library_digest) if owned_library is not None else None
        self._approved_owned_catalog=None
        if owned_library_catalog is not None:
            from .owned_library import read_approved_catalog
            self._approved_owned_catalog=read_approved_catalog(owned_library_catalog,owned_library_catalog_digest)
        self._library_temporary=tempfile.TemporaryDirectory(prefix='scicert-library-')
        self.library_cache=Path(self._library_temporary.name)
        result = self._compiler_identity('--version')
        require(result.returncode==0 and '4.24.0' in result.stdout and '797c613' in result.stdout,'UNSUPPORTED_LEAN_TOOLCHAIN');self.version=result.stdout.strip()
        require(self.version==self.proof_environment.manifest['compiler']['version'],'ENVIRONMENT_COMPILER_VERSION')
        commit = self._compiler_identity('--githash')
        require(commit.returncode==0 and commit.stdout.strip()=='797c613eb9b6d4ec95db23e3e00af9ac6657f24b','UNSUPPORTED_LEAN_TOOLCHAIN')
        self.compiler_digest=raw_digest(self.compiler.read_bytes())
    @property
    def compiler(self):return self._compiler
    @property
    def dependencies(self):return self._dependencies
    @property
    def proof_environment(self):return self._proof_environment
    def proof_command(self,*arguments):
        return [str(self.compiler),'-j','1','--tstack='+str(CHECKER_STACK_KIB),*arguments]

    def _compiler_identity(self, flag):
        timeout = 10 if self.timeout is not None and elapsed_deadlines_enabled() else None
        try:
            result, _ = self.run_compiler(
                [str(self.compiler), flag], cwd=None, timeout=timeout, kind='identity',
            )
        except subprocess.TimeoutExpired as error:
            raise VerificationError('TIME_LIMIT', 'Lean identity check exceeded its deadline') from error
        return result

    def run_compiler(self, command, *, cwd, timeout, kind, local_imports=None):
        """Run an owned command under the same process policy with or without measurements."""
        if not elapsed_deadlines_enabled():
            timeout = None
        measure = self.compiler_measurements is not None and kind in {'method', 'input'}
        source_pin = output = None
        if measure:
            from .proof_environment import file_hash

            source_pin = file_hash(cwd / command[-1])
            if len(command) >= 3 and command[-3] == '-o':
                output = cwd / command[-2]
        environment = self.environment() if local_imports is None else self.environment(local_imports=local_imports)
        result, usage, elapsed, termination = _compiler_process(
            command, cwd=cwd, environment=environment, timeout=timeout,
            diagnostic_limit=COMPILER_DIAGNOSTIC_BYTES,
        )
        measurement = None
        if measure:
            row = {
                'sequence': len(self.compiler_measurements) + 1, 'kind': kind,
                'argv': command, 'cwd': str(cwd.resolve()), 'environment': environment,
                'compiler_sha256': self.compiler_digest,
                'environment_sha256': self.proof_environment.identity,
                'source_sha256': source_pin,
                'object_sha256': file_hash(output) if (output is not None and output.is_file() and
                                                       result.returncode == 0 and termination is None) else None,
                'returncode': result.returncode, 'timed_out': termination == 'timeout',
                'timeout_nanoseconds': None if timeout is None else int(timeout * 1_000_000_000),
                'wall_nanoseconds': elapsed,
                'user_cpu_nanoseconds': round(usage.ru_utime * 1_000_000_000),
                'system_cpu_nanoseconds': round(usage.ru_stime * 1_000_000_000),
                'peak_memory_bytes': usage.ru_maxrss * (1 if sys.platform == 'darwin' else 1024),
                'diagnostics_sha256': raw_digest((result.stdout + result.stderr).encode('utf-8')),
            }
            identity = json.dumps(row, sort_keys=True, separators=(',', ':'), ensure_ascii=True).encode('ascii')
            measurement = raw_digest(identity)
            self.compiler_measurements.append({**row, 'execution_sha256': measurement})
        if termination == 'timeout':
            raise subprocess.TimeoutExpired(command, timeout, output=result.stdout, stderr=result.stderr)
        require(termination != 'diagnostic-limit', 'RESOURCE_LIMIT', 'Lean diagnostic byte limit exceeded')
        return result, measurement

    def environment(self, *, local_imports=None):
        if local_imports is None:
            local_imports = (self.library_cache,)
        paths = [str(path) for path in local_imports]
        paths.extend(str(p/'.lake/build/lib/lean') for p in sorted(self.dependencies.iterdir())
                     if (p/'.lake/build/lib/lean').is_dir())
        # Do not inherit library/preload/plugin/sysroot overrides from the caller.
        env={k:v for k,v in os.environ.items() if k in ['HOME','TMPDIR','TEMP','TMP','LANG','LC_ALL','LC_CTYPE','TZ']}
        env.update(PATH=os.pathsep.join([str(self.compiler.parent),'/usr/bin','/bin']),LEAN_SYSROOT=str(self.compiler.parent.parent),LEAN_PATH=os.pathsep.join(paths))
        return env

    def remaining_timeout(self, budget=None):
        if not elapsed_deadlines_enabled():
            return None
        seconds = None if budget is None else budget.remaining_seconds()
        require(seconds is None or seconds > 0, 'TIME_LIMIT', 'Verification wall time exceeded')
        if self.timeout is None:
            return seconds
        return self.timeout if seconds is None else min(self.timeout, seconds)

    @contextmanager
    def session(self,budget=None):
        def tick():
            if budget is not None:budget.tick()
        tick()
        seconds = self.remaining_timeout(budget)
        acquired = self._session_lock.acquire() if seconds is None else self._session_lock.acquire(timeout=seconds)
        require(acquired,'TIME_LIMIT','Timed out waiting for the proof environment')
        scope=budget if budget is not None else (self._session_scopes[-1] if self._session_scopes else None)
        outer=not self._session_scopes or scope is not self._session_scopes[-1]
        entered_epoch=self._environment_epoch
        stable_exit=False
        try:
            if outer:
                self.proof_environment.require_selection(self.compiler,self.dependencies)
                self.proof_environment.verify(tick=tick)
            self._session_depth+=1
            self._session_scopes.append(scope)
            try:
                yield self.proof_environment
            finally:
                self._session_depth-=1
                self._session_scopes.pop()
                if outer:
                    self.proof_environment.verify(tick=tick)
                    require(entered_epoch==self._environment_epoch,'ENVIRONMENT_SESSION_ABORTED','A nested environment failure prevents the surrounding scope from committing')
                    stable_exit=True
        except BaseException:
            # An interrupted or changed environment cannot lend cached objects to
            # a later replay, even if its external files are subsequently restored.
            if outer and not stable_exit:
                self._environment_epoch+=1
                self._compiled.clear()
                from .owned_library import clear_libraries
                clear_libraries(self)
                import shutil
                for item in self.library_cache.iterdir():
                    if item.is_dir():shutil.rmtree(item)
                    else:item.unlink()
            raise
        finally:self._session_lock.release()
    def compile(self,module,*,timeout=None):
        with self.session():return self._compile(module,timeout=timeout)
    def _compile(self,module,*,timeout=None):
        require(type(module) is str and re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*(\.[A-Za-z][A-Za-z0-9_]*)*',module) is not None,'LEAN_MODULE_NAME')
        relative=Path(*module.split('.'));source=(self.sources/relative).with_suffix('.lean');require(source.resolve().is_relative_to(self.sources) and source.is_file(),'LEAN_SOURCE_MISSING')
        output=(self.library_cache/relative).with_suffix('.olean');output.parent.mkdir(parents=True,exist_ok=True)
        compile_timeout = (timeout or self.timeout) if elapsed_deadlines_enabled() else None
        try:
            run, measurement = self.run_compiler(
                self.proof_command('-o',str(output),str(relative.with_suffix('.lean'))),
                cwd=self.sources, timeout=compile_timeout, kind='method')
        except subprocess.TimeoutExpired as e:raise VerificationError('TIME_LIMIT','Lean compilation exceeded budget') from e
        if run.returncode != 0 and compiler_resource_exhausted(run.stdout+run.stderr):
            require_compiler_success(run.returncode,run.stdout+run.stderr,'LEAN_LIBRARY_REJECTED')
        return {'module':module,'compiler':self.version,'source_sha256':raw_digest(source.read_bytes()),'object_sha256':raw_digest(output.read_bytes()) if run.returncode==0 else None,'accepted':run.returncode==0,'exit_code':run.returncode,'diagnostics':run.stdout+run.stderr,
                **({'execution_sha256':measurement} if measurement is not None else {})}

    def prove_numeric(self,verifier,root,*,working_directory=None):
        with self.session(verifier.budget):
            return self._prove_numeric(verifier,root,working_directory=working_directory)
    def _prove_numeric(self,verifier,root,*,working_directory=None):
        # The same source/environment/object authorization applies to legacy
        # and common roots. An input theorem is always reconstructed afresh.
        modules=['SciCert.Analysis','SciCert.MatrixBounds','SciCert.BoundedMean','SciCert.BernoulliLaw','SciCert.ModelMean','SciCert.TotalProcedure','SciCert.EventBounds','SciCert.PhysicalDecision','SciCert.Semantics','SciCert.Composition','SciCert.RecordedRun']
        from .canonical_admission import selected
        admission=selected(verifier,root) if root['kind']=='certificate' else False
        if admission:modules+=['SciCert.Wire.StrictJson','SciCert.Wire.FormalGrammar','SciCert.Wire.GrammarLemmas','SciCert.Wire.ParserSoundness','SciCert.Wire.RecursiveSoundness','SciCert.Wire.ResourceSoundness','SciCert.Wire.RationalText','SciCert.Wire.Fields','SciCert.CanonicalAdmission']
        from . import compartment_domain_native as compartment
        discrete=compartment.direct(verifier,root)
        source=None
        if discrete:
            reduction=verifier.payload(root)['rule']==compartment.ERROR_RULE
            domain=verifier.payload(verifier.payload(root)['witness']['domain'])
            require(not domain['dependencies'] and verifier.result(root).metadata['domain']['time_support']=='grid-knots',
                    'UNRESOLVED_OBLIGATION','Native replay covers a direct discrete trajectory without imports')
            source,network=compartment.prepare(verifier,root)
            modules=compartment.NETWORK_MODULES if network is not None else (compartment.ERROR_MODULES if reduction else compartment.MODULES)
        from .owned_library import owned_library
        with owned_library(self,modules,[],verifier.budget) as library:
            proof=self._prove_numeric_with_library(verifier,root,modules,library,working_directory,source)
        if discrete:
            proof['original_input_scope']={'profile':compartment.PAIR_PROFILE if reduction else 'direct-discrete-cartesian-trajectory/v1',
                'binding':domain['binding'],**{k:domain[k]['sha256'] for k in ('source','request','model','forcing')},
                'content_address_computation':'host-sha256'}
            if reduction:
                proof['original_input_scope']['uniform_same_input_error_at_all_knots']=True
                if network is not None:
                    proof['original_input_scope'].update(profile=compartment.NETWORK_PROFILE,network=network)
            else:
                proof['original_input_scope']['endpoint_bound']=True
        return proof

    def _prove_numeric_with_library(self,verifier,root,modules,library,working_directory,source=None):
        from .lean_numeric import reconstruct
        def remaining():
            verifier.budget.tick()
            return self.remaining_timeout(verifier.budget)
        if source is None:
            source=reconstruct(verifier,root)
        if working_directory is not None:Path(working_directory).mkdir(parents=True,exist_ok=True)
        with tempfile.TemporaryDirectory(dir=working_directory,prefix='scicert-proof-') as directory:
            path=Path(directory);(path/'Replay.lean').write_text(source)
            try:
                run, _ = self.run_compiler(
                    self.proof_command('Replay.lean'), cwd=path, timeout=remaining(), kind='legacy-input',
                )
            except subprocess.TimeoutExpired as e:raise VerificationError('TIME_LIMIT','Lean theorem reconstruction exceeded budget') from e
        diagnostics='\n'.join((run.stdout,run.stderr))
        require_compiler_success(run.returncode,diagnostics,'LEAN_PROOF_REJECTED')
        from .canonical_admission import selected
        admission=selected(verifier,root) if root['kind']=='certificate' else False
        used=set()
        for name in ['certified']+(['admission'] if admission else []):
            reported = audit_declaration(
                run.stdout, name, 'SciCertReplay.' + name,
                additional_diagnostics=(run.stderr,),
            )
            require(reported['printed'], 'LEAN_AUDIT_MISSING', name)
            require(reported['passed'], 'AXIOM_POLICY', name)
            used.update(reported['axioms'])
        artifact=None
        if self.artifact_directory is not None:
            from .store import ContentStore
            key=ContentStore(self.artifact_directory).put_attachment(source.encode());artifact={'sha256':key,'bytes':len(source.encode()),'media_type':'text/x-lean'}
        proof={'compiler':self.version,'compiler_sha256':self.compiler_digest,'proof_environment':self.proof_environment.receipt(),'library_objects':{r['module']:{k:r[k] for k in ['source_sha256','object_sha256']} for r in library.records},'owned_library':library.receipt,'source_sha256':raw_digest(source.encode()),'source':source,'source_artifact':artifact,'axioms':sorted(used),'kernel_checked':True,'logical_conclusion':'SciCertReplay.certified','host_bridge_in_tcb':True,'checker_threads':1,'checker_stack_kib':CHECKER_STACK_KIB}
        if admission:proof['admission_logical_conclusion']='SciCertReplay.admission'
        return proof
