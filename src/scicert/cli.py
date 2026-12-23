import argparse,json,sys
from pathlib import Path
from . import api
from .core.codec import canonical, decode, raw_digest, read_limited
from .core.budget import Limits
from .core.errors import VerificationError,require
from .core.lean_cli import add_lean_options, selected_lean
from .core.verifier import SUPPORTED_BACKENDS
from .core.scientific_transport import PUBLIC_AFFINE_TARGET_SET_FORMAT
from .frontend.model_graph import FORMAT as MODEL_GRAPH_FORMAT
from .core.general_verifier import NATIVE_GRAPH_FORMAT, NATIVE_GRAPH_PROFILE
from .evidence.scientific_chain_replay import FORMAT as SCIENTIFIC_REPLAY_FORMAT, NATIVE_SCOPE, PROFILE as SCIENTIFIC_REPLAY_PROFILE


def _package_scientific_chain(args):
    from .core.codec import raw_digest
    from .core.store import ContentStore
    from .evidence.scientific_chain_replay import (
        DISCOVERY_LIMITS, HOST_SCOPE, MAX_ARTIFACTS, MAX_TOTAL_ARTIFACT_BYTES,
        NATIVE_OBSERVATION_SCOPE, packaged_example,
    )
    from .sdk import package_scientific_chain_replay, select_scientific_chain_replay

    def read_original(path):
        with path.open("rb") as stream:
            return stream.read(DISCOVERY_LIMITS.bytes + 1)

    if args.example is not None:
        require(args.claim is None and not args.observation, "SCIENTIFIC_REPLAY_EXAMPLE_OPTIONS")
        source, claim = packaged_example(args.example)
    else:
        require(args.claim is not None, "SCIENTIFIC_REPLAY_CLAIM_REQUIRED")
        source, claim = read_original(args.source), read_original(args.claim)
    require(len(args.observation) <= MAX_ARTIFACTS - 2, "SCIENTIFIC_REPLAY_INVENTORY")
    observations = {}
    total = len(source) + len(claim)
    for path in args.observation:
        raw = read_original(path)
        total += len(raw)
        require(total <= MAX_TOTAL_ARTIFACT_BYTES, "BYTE_LIMIT")
        observations[raw_digest(raw)] = raw
    packet, originals = package_scientific_chain_replay(source, claim, observations=observations)
    scope = NATIVE_OBSERVATION_SCOPE if args.scope == "native-observation-links" else HOST_SCOPE
    selection = select_scientific_chain_replay(packet, scope=scope)
    args.output_dir.mkdir(parents=True)
    store = ContentStore(args.output_dir / "store")
    for raw in originals.values():
        store.put_attachment(raw)
    (args.output_dir / "packet.json").write_bytes(packet)
    (args.output_dir / "selection.json").write_bytes(selection)
    return 0


def main(argv=None):
    """Run the public commands. Additional commands require a separate host."""
    return _main(argv)


def _main(argv, *, register=None):
    """The caller may add subparsers with a bound handler for this invocation."""
    source_args = list(sys.argv[1:] if argv is None else argv)
    if source_args and source_args[0] == 'training':
        from .policy.training_cli import main as training_main
        return training_main(source_args[1:])
    if source_args and source_args[0] == 'language':
        from .language.v1.cli import main as language_main
        return language_main(source_args[1:])
    if source_args and source_args[0] == 'campaign':
        from .campaign.validation_cli import main as campaign_main
        return campaign_main(source_args[1:])
    parser=argparse.ArgumentParser(prog='scicert');commands=parser.add_subparsers(dest='command',required=True)
    commands.add_parser('campaign',help='Review and archive recorded signed scientific validations')
    commands.add_parser('training',help='Strict training admission, releases, checkpoints and withdrawals')
    commands.add_parser('language',help='SciCert 1.0 source checking, execution and scoped certification')
    commands.add_parser('profiles', help='List installed verification profiles and receipt versions')
    commands.add_parser('result-schema', help='Print the installed JSON Schema for verification receipts')
    p = commands.add_parser('package-scientific-chain', help='Package original source, claim and observations')
    origin = p.add_mutually_exclusive_group(required=True)
    origin.add_argument('--example', choices=['compatible', 'contradictory'])
    origin.add_argument('--source', type=Path)
    p.add_argument('--claim', type=Path)
    p.add_argument('--observation', type=Path, action='append', default=[])
    p.add_argument('--scope', choices=['host', 'native-observation-links'], default='host')
    p.add_argument('--output-dir', type=Path, required=True)
    p = commands.add_parser('inspect-scientific-chain', help='Inspect a pinned saved preview and prepare its replay')
    p.add_argument('packet', type=Path)
    for option in ('selection', 'report', 'attachment-store', 'output-dir'):
        p.add_argument('--' + option, type=Path, required=True)
    p.add_argument('--report-sha256', required=True, help='Independently selected digest of the saved receipt')
    for name in ['verify','replay','explain','training-export']:
        p=commands.add_parser(name);p.add_argument('bundle',type=Path);p.add_argument('--backend',choices=SUPPORTED_BACKENDS,default='strict-lean');p.add_argument('--output',type=Path)
        p.add_argument('--request',type=Path,help='Separate requested claim for a supported general certificate')
        p.add_argument('--reward-contract',type=Path,help='Adopted immutable task/reward contract for training-export')
        p.add_argument('--generation-authority',type=Path,help='Current host generation authority for training-export')
        p.add_argument('--execution',type=Path,help='Actual backend/profile/resource observation for training-export')
        p.add_argument('--approval',type=Path,help='Separate environment approval for a model-target graph')
        p.add_argument('--model-graph-profile',type=Path,help='Independently selected owned model-mean source profile')
        p.add_argument('--model-graph-cache',type=Path,help='Content-addressed cache for the owned model-graph library')
        p.add_argument('--attachment-store',type=Path,help='ContentStore containing detached proof-program source/request bytes')
        p.add_argument('--seconds',type=int,default=60,help='Verification wall-clock budget')
        p.add_argument('--trust-snapshot', type=Path, help='Current host trust for signed graph or scientific replay inputs')
        p.add_argument('--max-trust-age', type=int, help='Maximum age of the host trust snapshot in seconds')
        if name in ('verify', 'replay'):
            p.add_argument('--resolved-fem-review', type=Path, help='Independently selected native FEM intended-use review')
            p.add_argument('--resolved-fem-review-sha256', help='Expected digest of the FEM review selection')
            p.add_argument('--resolved-fem-review-originals', type=Path, help='Archive of the selected review originals')
        if name in ('verify', 'replay', 'training-export'):
            p.add_argument('--scientific-chain-host', type=Path, help='Separately selected native scientific-chain publication and runner')
            p.add_argument('--scientific-chain-host-sha256', help='Independently approved digest of the scientific-chain host selection')
        if name == 'training-export':
            p.add_argument('--admission', type=Path, help='Check a training record with independent host material')
            p.add_argument('--scientific-exposure', type=Path, help='Selected original scientific exposure declaration')
            p.add_argument('--scientific-exposure-sha256', help='Independent SHA-256 of the exposure original')
        if name=='explain':p.add_argument('--root',help='Legacy root digest; optional for a general certificate, whose canonical source digest may be used')
    p=commands.add_parser('inspect');p.add_argument('bundle',type=Path);p.add_argument('--output',type=Path)
    p=commands.add_parser('diff');p.add_argument('bundle',type=Path);p.add_argument('other',type=Path);p.add_argument('--output',type=Path)
    p=commands.add_parser('rebind',help='Explicit development migration; does not verify');p.add_argument('bundle',type=Path);p.add_argument('output',type=Path)
    migration = commands.add_parser('migrate-receipt', help='Carry a retained receipt into the versioned metadata format')
    migration.add_argument('receipt', type=Path)
    migration.add_argument('--source-version', required=True)
    migration.add_argument('--target-version', required=True)
    p=commands.add_parser('elaborate');p.add_argument('source',type=Path);p.add_argument('output',type=Path)
    p=commands.add_parser('format');p.add_argument('bundle',type=Path);p.add_argument('output',type=Path)
    p=commands.add_parser('assess');p.add_argument('bundle',type=Path);p.add_argument('--case');p.add_argument('--trust-snapshot',required=True,type=Path);p.add_argument('--attachment-store',required=True,type=Path);p.add_argument('--backend',choices=SUPPORTED_BACKENDS,default='strict-lean');p.add_argument('--output',type=Path)
    p.add_argument("--adopted-policy-sha256", help="Independently selected qualification policy definition digest")
    for command in ['verify','replay','explain','training-export','assess']:
        target=commands.choices[command]
        add_lean_options(target)
    if register is not None:
        register(commands)
    args = parser.parse_args(source_args)
    try:
        handler = getattr(args, "_handler", None)
        if handler is not None:
            return handler(args)
        if args.command == 'package-scientific-chain':
            return _package_scientific_chain(args)
        if args.command == 'inspect-scientific-chain':
            from .evidence.scientific_replay_inspection import prepare_inspection

            sys.stdout.write(json.dumps(prepare_inspection(args), indent=2, sort_keys=True) + "\n")
            return 0
        if args.command in ('profiles', 'result-schema'):
            result = api.verification_profiles() if args.command == 'profiles' else api.verification_result_schema()
            sys.stdout.write(json.dumps(result, indent=2, sort_keys=True) + '\n')
            return 0
        if args.command == 'migrate-receipt':
            from .sdk import migrate_legacy_receipt

            with args.receipt.open('rb') as stream:
                raw = stream.read(Limits().bytes + 1)
            result = migrate_legacy_receipt(
                raw, source_version=args.source_version, target_version=args.target_version,
            )
            sys.stdout.write(json.dumps(result, indent=2, sort_keys=True) + '\n')
            return 0
        scientific_host = (getattr(args, 'scientific_chain_host', None),
                           getattr(args, 'scientific_chain_host_sha256', None))
        published_chain_selected = any(value is not None for value in scientific_host)
        if published_chain_selected:
            lean_selection = (
                args.lean, args.lean_dependencies, args.proof_store, args.proof_environment_root,
                args.proof_environment_manifest, args.proof_environment_digest, args.owned_library,
                args.owned_library_digest,
            )
            require(all(value is not None for value in scientific_host) and all(value is None for value in lean_selection),
                    'SCIENTIFIC_CHAIN_NATIVE_HOST_OPTIONS')
        proof_backend = selected_lean(args)
        if args.command=='elaborate':
            from .frontend.language import elaborate
            with args.source.open('rb') as stream:
                result = elaborate(stream.read(Limits().bytes + 1))
            args.output.write_bytes(canonical(result['bundle']) + b'\n')
            return 0
        from .core.codec import ingress
        with args.bundle.open('rb') as stream:source=stream.read(Limits().bytes+1)
        bundle=ingress(source)
        bundle_format = bundle.get('format') if type(bundle) is dict else None
        request=None
        if getattr(args,'request',None) is not None:
            with args.request.open('rb') as stream:request=stream.read(Limits().bytes+1)
        approval=None
        if getattr(args,'approval',None) is not None:
            with args.approval.open('rb') as stream:approval=stream.read(Limits().bytes+1)
        model_graph = bundle_format in (MODEL_GRAPH_FORMAT, PUBLIC_AFFINE_TARGET_SET_FORMAT)
        if args.command in ['verify','replay','explain','training-export'] and model_graph and proof_backend is not None:
            require(args.model_graph_profile is not None,'MODEL_GRAPH_PROFILE_REQUIRED',
                    'Pass an independently selected owned model-mean source profile')
            from .frontend.model_graph import ModelGraphBackend
            proof_backend=ModelGraphBackend(proof_backend,args.model_graph_profile,replay_cache=args.model_graph_cache)
        else:
            require(not model_graph or args.command not in ['verify','replay','explain','training-export'] or
                    (args.model_graph_profile is None and args.model_graph_cache is None),
                    'MODEL_GRAPH_PROFILE_REQUIRED','A native source profile requires an approved Lean backend')
        if args.command=='format':
            from .frontend.language import pretty
            args.output.write_text(pretty(bundle), encoding='utf-8', newline='\n')
            return 0
        if args.command=='rebind':
            from .sdk import rebind_bundle
            args.output.write_bytes(canonical(rebind_bundle(bundle))+b'\n');return 0
        attachments=None
        if args.command in ['verify','replay','explain','training-export'] and args.attachment_store is not None:
            from .core.store import ContentStore, StoredAttachments
            attachments=StoredAttachments(ContentStore(args.attachment_store))
        trust_options = {}
        if args.command in ('verify', 'replay', 'explain', 'training-export'):
            if args.trust_snapshot is not None or args.max_trust_age is not None:
                from time import time
                from .policy.trust_snapshot import read_trust_snapshot
                replay = bundle_format == SCIENTIFIC_REPLAY_FORMAT
                native_graph = bundle_format == NATIVE_GRAPH_FORMAT and args.command in (
                    'verify', 'replay', 'training-export',
                )
                require((replay or native_graph) and args.trust_snapshot is not None
                        and args.max_trust_age is not None,
                        'SCIENTIFIC_REPLAY_TRUST_OPTIONS' if replay else 'NATIVE_GRAPH_TRUST_OPTIONS')
                with args.trust_snapshot.open('rb') as stream:
                    trust = read_trust_snapshot(stream)
                trust_options = {'trust_snapshot': trust, 'now': int(time()), 'max_age': args.max_trust_age}
        if args.command == 'replay' and bundle_format == SCIENTIFIC_REPLAY_FORMAT:
            selection = ingress(request) if type(request) is bytes else None
            require(type(selection) is dict and selection.get('expected_scientific_sha256') is not None,
                    'SCIENTIFIC_REPLAY_EXPECTATION_REQUIRED')
        if published_chain_selected:
            selection = ingress(request) if type(request) is bytes else None
            require(bundle_format == SCIENTIFIC_REPLAY_FORMAT and args.backend == 'strict-lean'
                    and type(selection) is dict and selection.get('scope') == NATIVE_SCOPE
                    and trust_options and attachments is None and approval is None
                    and args.model_graph_profile is None and args.model_graph_cache is None
                    and getattr(args, 'admission', None) is None,
                    'SCIENTIFIC_CHAIN_NATIVE_HOST_OPTIONS')
            from .evidence.scientific_chain_verify import open_published_replay

            proof_backend = open_published_replay(*scientific_host, args.trust_snapshot)
        if args.command in ('verify', 'replay'):
            review_options = (args.resolved_fem_review, args.resolved_fem_review_sha256,
                              args.resolved_fem_review_originals)
            review_selected = any(value is not None for value in review_options)
            require(not review_selected or (bundle_format == NATIVE_GRAPH_FORMAT and trust_options
                    and all(value is not None for value in review_options)), 'RESOLVED_FEM_HOST_REVIEW_OPTIONS')
            from contextlib import ExitStack

            with ExitStack() as review:
                review_kwargs = {}
                if review_selected:
                    from .evidence.resolved_fem_review import open_resolved_fem_review

                    review_kwargs["fem_intended_uses"] = review.enter_context(open_resolved_fem_review(
                        args.resolved_fem_review, args.resolved_fem_review_sha256, graph=source,
                        originals=args.resolved_fem_review_originals, trust=trust_options["trust_snapshot"],
                        now=trust_options["now"], max_age=trust_options["max_age"],
                    ))
                result = api.verify(
                    source if api.is_general_document(bundle) else bundle, backend=args.backend,
                    proof_backend=proof_backend, requested_claim=request, attachments=attachments,
                    limits=Limits(seconds=args.seconds), environment_approval=approval,
                    **review_kwargs, **trust_options,
                )
            outcome = result.get("outcome")
            if review_selected and type(outcome) is dict and "resolved_fem_intended_use" in outcome:
                outcome["resolved_fem_host_review_sha256"] = args.resolved_fem_review_sha256
        elif args.command == 'training-export' and args.admission is not None:
            from .policy.training_cli import _host

            require(all(value is None for value in (
                args.request, args.reward_contract, args.generation_authority, args.execution, args.attachment_store,
                args.approval, args.model_graph_profile, args.model_graph_cache,
                args.scientific_exposure, args.scientific_exposure_sha256,
            )), 'REWARD_ADMISSION_HOST_INPUTS')
            admission, _ = _host(args.admission, native_backend=proof_backend)
            result = api.export_training(source, admission=admission)
        elif args.command=='training-export':
            require(args.reward_contract is not None and args.generation_authority is not None
                    and args.execution is not None,'REWARD_EXPORT_INPUTS_REQUIRED')
            with args.reward_contract.open('rb') as stream:contract=read_limited(stream)
            with args.generation_authority.open('rb') as stream:generation=read_limited(stream)
            with args.execution.open('rb') as stream:execution=read_limited(stream)
            receipt=api.verify(source if api.is_general_document(bundle) else bundle,backend=args.backend,proof_backend=proof_backend,requested_claim=request,attachments=attachments,limits=Limits(seconds=args.seconds),environment_approval=approval,**trust_options)
            exposure = None
            exposure_options = (args.scientific_exposure, args.scientific_exposure_sha256)
            if any(value is not None for value in exposure_options):
                require(bundle_format == SCIENTIFIC_REPLAY_FORMAT
                        and all(value is not None for value in exposure_options), 'SCIENTIFIC_EXPORT_EXPOSURE')
                with args.scientific_exposure.open('rb') as stream:
                    raw = stream.read(Limits().bytes + 1)
                require(0 < len(raw) <= Limits().bytes and raw_digest(raw) == args.scientific_exposure_sha256,
                        'SCIENTIFIC_EXPORT_EXPOSURE')
                snapshot = trust_options.get('trust_snapshot')
                if snapshot is not None:
                    from .evidence.scientific_chain_replay import _premise_digests

                    require(({args.scientific_exposure_sha256} | _premise_digests(decode(raw))).isdisjoint(
                        snapshot.withdrawn | snapshot.advisories,
                    ), 'SCIENTIFIC_EXPORT_EXPOSURE_WITHDRAWN')
                exposure = (raw, args.scientific_exposure_sha256)
            result = api.export_training(receipt, contract, generation, execution=execution, scientific_exposure=exposure)
        elif args.command=='inspect':result=api.inspect(source)
        elif args.command=='explain':
            if api.is_general_document(bundle):root=args.root
            else:root=next((r for r in bundle['roots'] if r['digest']==args.root),None);require(root is not None,'UNKNOWN_ROOT')
            result=api.explain(source if api.is_general_document(bundle) else bundle,root,backend=args.backend,proof_backend=proof_backend,requested_claim=request,attachments=attachments,limits=Limits(seconds=args.seconds),environment_approval=approval,**trust_options)
        elif args.command=='diff':
            with args.other.open('rb') as stream:other=read_limited(stream)
            result=api.diff(source,other)
        elif args.command=='assess':
            from .policy.trust_snapshot import TrustSnapshot
            from .core.store import ContentStore
            with args.trust_snapshot.open('rb') as stream:configuration=read_limited(stream)
            snapshot=TrustSnapshot(configuration['as_of'],configuration['expires_at'],configuration['issuers'],frozenset(configuration.get('withdrawn',[])),frozenset(configuration.get('advisories',[])))
            cases=[r for r in bundle['roots'] if r['kind']=='case' and (args.case is None or r['digest']==args.case)];require(len(cases)==1,'UNKNOWN_ROOT','Choose exactly one case root')
            store=ContentStore(args.attachment_store)
            class Attachments:
                def __contains__(self,key):return store._path(key,'attachment').exists()
                def __getitem__(self,key):return store.get_attachment(key)
            result = api.assess(
                bundle, cases[0], trust_snapshot=snapshot, attachments=Attachments(), backend=args.backend,
                proof_backend=proof_backend, adopted_policy_sha256=args.adopted_policy_sha256,
            )
        rendered=json.dumps(result,indent=2)+'\n'
        if args.output:args.output.write_text(rendered)
        else:sys.stdout.write(rendered)
        if args.command in ['inspect','diff']:return 0 if 'status' not in result else 2
        if args.command=='assess':return 0 if result.get('decision')=='QUALIFIED_FOR_USE' else 2
        if bundle_format == SCIENTIFIC_REPLAY_FORMAT:
            if args.command == 'training-export':
                if (result.get('profile') == SCIENTIFIC_REPLAY_PROFILE
                        and result.get('reward_eligibility', {}).get('eligible') is False):
                    return 3
                return 2
            scoped = result.get('receipt', result)
            return 3 if scoped.get('profile') == SCIENTIFIC_REPLAY_PROFILE and scoped.get('status') == 'OPEN' else 2
        if args.command == 'training-export' and bundle_format == NATIVE_GRAPH_FORMAT and result.get('reported_conditional_targets'):
            return 3
        if args.command=='training-export':return 0 if result.get('format')=='scicert-training-export/0.1' and result.get('outcome') in {'PROVED','CONDITIONAL','INCONCLUSIVE'} else 2
        if args.command=='explain':return 0 if result.get('receipt',{}).get('status') in {'ACCEPTED','CONTRACT_ACCEPTED','OPEN'} else 2
        if args.command in ('verify', 'replay') and bundle_format == NATIVE_GRAPH_FORMAT:
            return 0 if (
                result.get('profile') == NATIVE_GRAPH_PROFILE
                and result.get('kernel_checked') is True
                and result['outcome'].get('all_required_nodes_replayed') is True
            ) else 2
        return 0 if result.get('roots') and all(r['status']=='ACCEPTED' for r in result['roots']) else 2
    except (VerificationError,OSError) as e:
        if isinstance(e, VerificationError):
            result = api._failure(e)
        else:
            result = api._failure(VerificationError('IO_ERROR', 'Could not read or write the requested file.'))
        rendered = json.dumps(result, indent=2) + '\n'
        output = getattr(args, 'output', None)
        if (output is not None and args.command not in ('elaborate', 'format', 'rebind')
                and not getattr(args, "_failure_stdout", False)):
            try:
                output.write_text(rendered)
                return 2
            except OSError:
                pass
        sys.stdout.write(rendered)
        return 2
if __name__=='__main__':raise SystemExit(main())
