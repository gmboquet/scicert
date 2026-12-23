"""Bind solver endpoint arithmetic to a checked conditional theorem for each component."""
from importlib.resources import files
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

from scicert.core.codec import raw_digest
from scicert.core.lean_audit import audit
from scicert.core.lean_bridge import LeanInstallation
from ..ast import LanguageError
from . import encoded
from .balance import wire


def _kernel(installation, study, source, names):
    """Run only generated arithmetic plus the bundled theorems in the approved environment."""
    if len(source) > 8_000_000:
        raise LanguageError("STUDY_PROOF_LIMIT", "Generated step proof exceeds 8 MB", study.span)
    with installation.session(), TemporaryDirectory(prefix="scicert-steps-") as folder:
        root = Path(folder)
        lean = root / "Updates.lean"
        lean.write_bytes(source)
        try:
            result, _ = installation.run_compiler(
                installation.proof_command("Updates.lean"), cwd=root, kind="input",
                timeout=installation.remaining_timeout(), local_imports=())
        except subprocess.TimeoutExpired as exc:
            raise LanguageError("STUDY_PROOF_TIMEOUT", "Lean endpoint check timed out", study.span) from exc
        checked = audit(result.stdout, names)
        if (result.returncode or lean.read_bytes() != source or result.stderr.strip()
                or not all(row["passed"] for row in checked.values())):
            raise LanguageError("STUDY_STEP_PROOF", "Lean refused the numerical bounds or axiom audit. "
                                + (result.stdout + result.stderr)[:400], study.span)
    return checked


# This syntax is the dimensional specialization of TankRange.balances.
# Match all declarations, including the initial data, units, and flux signs.
# Domain start is checked separately. No program, file or author name selects a proof.
_TANK = """language "1.0";
module transport.normalized version "1";
model hydraulic {
    domain = {start: 0 [s], end: 2 [s]};
    input k: Quantity<"1/s">;
    state a: Quantity<"m^3">;
    state b: Quantity<"m^3">;
    initial = {a: 1 [m^3], b: 0 [m^3]};
    output discharge: Quantity<"m^3/s"> = k * a^2 / 1 [m^3];
    output upper: Quantity<"m^3"> = a;
    output lower: Quantity<"m^3"> = b;
    equation drain = dt(a) == -discharge;
    equation receive = dt(b) == discharge;
    equation continuity = a + b == 1 [m^3];
}
"""


def _tank_roles(system):
    """Return each state's Lean Sample.lower flag for this exact balance law."""
    from ..ast import export
    from ..parser import parse

    if system.start != 0 or len(system.states) != 2:
        return None
    # System enforces distinct declarations. Bind only the two state names
    # in the trusted template, simultaneously, so even a swap is unambiguous.
    upper, lower = system.states
    names = {"a": upper, "b": lower}

    def structural(x, bindings):
        if isinstance(x, list):
            return [structural(v, bindings) for v in x]
        if isinstance(x, dict):
            result = {k: structural(v, bindings) for k, v in x.items() if k != "span"}
            kind = x.get("kind")
            if kind in {"name", "property"} or (
                    kind == "model_variable" and x["fields"]["role"] == "state"):
                fields = result["fields"]
                fields["name"] = bindings.get(fields["name"], fields["name"])
            return result
        return x

    def body(block, bindings):
        return structural([export(n) for n in block["members"]
                           if not (n.kind == "property" and n["name"] == "domain")], bindings)

    template = parse(_TANK).declarations[0]
    if body(system.block, {}) != body(template, names):
        return None
    return {upper: False, lower: True}


class Trace:
    def __init__(self, module=None, *, collect=True):
        from hashlib import sha256

        self.rows = []
        self.analytic = None
        self.k = None
        self.parameters = []
        self._system = None
        self._lower = None
        self._match = None
        self._pin = None
        self._module = None
        self._collect = collect
        self._bindings, self._steps = sha256(), sha256()
        self._calls = self._count = 0
        self._trials = []
        if module is not None:
            self.bind(module)

    def bind(self, module):
        if self._pin is not None and self._pin != module.source_sha256:
            raise LanguageError("STUDY_PROOF_SCOPE", "A trace cannot span original sources")
        self._module = module
        self._pin = module.source_sha256

    def begin(self, system, inputs):
        from ..checker import Checker

        if self._module is not None and system.block not in self._module.declarations:
            raise LanguageError("STUDY_PROOF_SCOPE", "Model is absent from the bound original", system.block.span)
        if self._system is None:
            self._system = system
            self._match = Checker.reservoir_premises(system)
            self._lower = self._match.lower
            if self._lower:
                previous = _tank_roles(system)
                if previous is not None and previous != self._lower:
                    self._match.fail("component_binding", system.block, "Resolve the incompatible store flags.")
            if self._count:
                self._match.fail("step_binding", system.block, "Begin a trial before recording any steps.")
        elif system is not self._system:
            self._match.fail("model_binding", system.block, "Use one typed model per trace.")
        self.k = self._match.bind(inputs)
        self.analytic = self.k is not None
        row = {"trial": self._calls, "first_step": self._count, "rate_si": wire(self.k) if self.analytic else None,
               "inputs_si": {key: [wire(box.lo), wire(box.hi)] for key, box in inputs.items()
                             if hasattr(box, "lo") and hasattr(box, "hi")}}
        self._bindings.update(encoded(row) + b"\n")
        self._calls += 1
        if len(self._trials) < 32:
            self._trials.append(row)

    def record(self, state, time, h, *boxes):
        if self._collect and len(self.rows) >= 8192:
            raise LanguageError("STUDY_PROOF_LIMIT", "Exceeds 8192 component steps in one proof")
        if self.analytic and state not in self._lower:
            raise LanguageError("STUDY_PROOF_SCOPE", "Step has no matched reservoir state")
        if self.analytic and (h <= 0 or time < self._system.start or time + h > self._system.end):
            self._match.fail("step_domain", self._system.block, "Keep the complete positive step inside the domain.",
                             start_si=wire(time), step_si=wire(h))
            self.analytic, self.k = False, None
        fields = tuple((v.lo, v.hi) for v in boxes)
        self._steps.update(encoded([self._calls, state, wire(time), wire(h),
                                    [[wire(lo), wire(hi)] for lo, hi in fields]]) + b"\n")
        self._count += 1
        if self._collect:
            self.parameters.append(self.k)
            self.rows.append((state, time, h, fields))

    def premises(self):
        from .proof_premises import report

        if self._match is None:
            raise LanguageError("STUDY_PROOF_SCOPE", "Begin a trial before requesting its premise report")
        return report(self._match, self._pin, self._calls, self._count,
                      "sha256:" + self._bindings.hexdigest(), self._trials, "sha256:" + self._steps.hexdigest())

    def render(self):
        def rational(x):
            return f"({x.numerator}/{x.denominator})"

        def term(h, bounds):
            boxes = [f"⟨{rational(lo)}, {rational(hi)}⟩" for lo, hi in bounds]
            return "⟨" + ", ".join([rational(h), *boxes]) + "⟩"

        # All identifiers are fixed by the checker. Only normalized rationals
        # cross the boundary from a study to generated Lean code.
        methods = files(__package__).joinpath("EnclosedStep.lean").read_bytes()
        code = [methods.decode(), "open SciCert.Dynamics.EnclosedStep",
                "set_option maxRecDepth 8192", "set_option maxHeartbeats 4000000"]
        names = ["SciCert.Dynamics.EnclosedStep.advance", "SciCert.Dynamics.EnclosedStep.member_valid"]
        if self.analytic:
            extra = files(__package__).joinpath("TankRange.lean").read_bytes()
            unique = files(__package__).joinpath("TankUnique.lean").read_bytes()
            methods += extra + unique
            code.insert(0, "import Mathlib.Analysis.Calculus.Deriv.Inv")
            code.extend([extra.decode().split("\n", 2)[2], unique.decode().split("\n", 1)[1],
                         "open SciCert.Dynamics.TankRange"])
            names.extend("SciCert.Dynamics.TankRange." + k for k in (
                "balances", "all_endpoints", "unique_upper", "unique_solution", "solution_endpoint"
            ))
        kind = "Sample" if self.analytic else "Step"
        for start in range(0, len(self.rows), 32):
            items = []
            for i, (state, time, h, bounds) in enumerate(self.rows[start:start+32], start):
                item = term(h, bounds)
                if self.analytic:
                    sign = "true" if self._lower[state] else "false"
                    item = f"⟨{rational(self.parameters[i])}, {rational(time)}, {sign}, {item}⟩"
                items.append(item)
            code.append(f"def rows{start} : List {kind} := [\n" + ",\n".join(items) + "]")
            name = f"checked{start}"
            code.append(f"theorem {name} : rows{start}.all {kind}.valid = true := by decide +kernel")
            names.append(name)
            if self.analytic:
                code.append(f"theorem endpoints{start} : ∀ r ∈ rows{start}, r.step.result.Covers r.value := "
                            f"all_endpoints rows{start} {name}")
                names.append(f"endpoints{start}")
        code.extend("#print axioms " + name for name in names)
        return ("\n".join(code) + "\n").encode(), names, raw_digest(methods)

    def check(self, installation, study):
        if not isinstance(installation, LeanInstallation) or not self.rows:
            raise LanguageError("STUDY_PROOF_SCOPE", "An approved Lean installation and ODE steps are required", study.span)
        source, names, theorem_hash = self.render()
        checked = _kernel(installation, study, source, names)
        rows = [[k, wire(t), wire(h), [[wire(lo), wire(hi)] for lo, hi in fields]]
                for k, t, h, fields in self.rows]
        return {"format": "scicert-step-proof/1", "kernel_checked": True, "steps": len(rows),
                "trace_sha256": raw_digest(encoded(rows)), "theorem_sha256": theorem_hash,
                "generated_proof_sha256": raw_digest(source), "named_axiom_audits": checked,
                "environment": installation.proof_environment.identity,
                "analytic_endpoints_proved": bool(self.analytic),
                "host_premises_sha256": self.premises()["identity"],
                "assumptions": (["host translation and trace provenance are correct"] if self.analytic else
                                ["trajectory exists on each step", "input, rate and derivative bounds hold",
                                 "host translation and trace provenance are correct"]),
                "full_solver_proved": False}


def check_transport(installation, study, verification, *, premises=None):
    """Audit method lemmas and the mass, CFL and budget statements for each mesh trial."""
    if not isinstance(installation, LeanInstallation):
        raise LanguageError("STUDY_PROOF_SCOPE", "Select an approved Lean installation", study.span)
    method = files(__package__).joinpath("MovingTransport.lean").read_bytes()
    names = ["SciCert.Transport.Moving." + key for key in (
        "mesh_width", "paired_balance", "nonnegative_step", "uniform_state",
        "width_growth", "swept_jump", "mean_error_bound", "observed_goal")]
    code = [method.decode(), "set_option maxRecDepth 8192", "set_option maxHeartbeats 4000000"]

    def rat(x):
        # Normalize before generation. Never interpolate arbitrary source strings.
        return f"({wire(Fraction(x))} : ℚ)"

    budget = rat(verification["max_mean_error_si"])
    trials = verification["trials"]
    binding = {}
    if premises is not None:
        if (premises.get("theorem_sha256") != raw_digest(method)
                or premises.get("trace_sha256") != raw_digest(encoded(trials))):
            raise LanguageError("STUDY_PROOF_SCOPE", "Transport premises refer to another trial or method", study.span)
        binding["host_premises_sha256"] = raw_digest(encoded(premises))
    for i, trial in enumerate(trials):
        def n(field):
            return rat(trial[field + "_si"])

        balance = f'{n("initial_mass")} + {n("imported")}'
        direction = "≤" if trial["within_budget"] else ">"
        statement = [
            f'{n("final_mass")} + {n("exported")} = {balance}',
            f'{n("reference_mass")} + {n("reference_exported")} = {balance}',
            f'{n("geometric_residual")} = 0', f'{n("conservation_residual")} = 0',
            f'0 ≤ {rat(trial["max_courant"])}', f'{rat(trial["max_courant"])} ≤ 1',
            f'0 ≤ {n("checkpoint_error")}', f'{n("checkpoint_error")} ≤ {n("peak_error")}',
            f'{n("peak_error")} {direction} {budget}',
        ]
        names.append(f"trial{i}")
        code.append(f"theorem trial{i} : " + " ∧ ".join(statement) + " := by decide +kernel")
        code.append(f"#print axioms trial{i}")
    source = ("\n".join(code) + "\n").encode()
    checked = _kernel(installation, study, source, names)
    return {**binding, "format": "scicert-transport-proof/1", "kernel_checked": True, "trials": len(trials),
            "trace_sha256": raw_digest(encoded(trials)), "theorem_sha256": raw_digest(method),
            "generated_proof_sha256": raw_digest(source), "named_axiom_audits": checked,
            "environment": installation.proof_environment.identity, "full_solver_proved": False,
            "assumptions": ["the host faithfully computed each trial and its spatial error bounds",
                            "the partition and moving-front hypotheses of the transport lemmas hold"]}
