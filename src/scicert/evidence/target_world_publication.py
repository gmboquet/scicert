"""Publish original W38 model, target, QoI and world inputs for GeoLean."""

from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..core.scientific_kernel import _string
from ..core.scientific_types import decode_declaration
from ..core.source_correspondence import decode_request
from .geolean_handoff_common import LIMITS
from .published_originals import write_publication
from .target_world_acceptance import INTAKE, PREFIX, SELECTION_PATH, revalidate_target_world


FORMAT = "scicert-w38-target-world-proof-inputs/1"
MANIFEST = "w38-target-world-proof-inputs.json"
PROOF_FILE = "SelectedTargetWorld.lean"
PRODUCER = "GL-W38-A02-HANDOFF"
THEOREM = "GeoLean.SciCertTargetWorld.selected_observed_target"
_SOURCE = "GeoLean.General.ScientificTypeSource."
_DECLARATIONS = {"model": "Model", "target": "Target", "qoi": "Qoi", "world": "World"}
METHOD_DECLARATIONS = (
    *(_SOURCE + "Original" + name + "Certificate.source_meaning" for name in _DECLARATIONS.values()),
    _SOURCE + "OriginalWorldCertificate.RealizesSelectedObservation.distinctObservedValues_force_setValued",
)
_FUNCTIONALS = {"state-integral/v1": ".stateIntegral", "state-l2-squared/v1": ".stateL2Squared"}
_CODE = "W38_TARGET_WORLD_PUBLICATION"


def _proof_original(role, record, *, kind=None, original=None, decoder=None):
    kind = kind or _DECLARATIONS[role]
    original = original or f"original{kind}"
    decoder = decoder or f"{role}Declaration?"
    source = record["source"]["sha256"]
    request = record["request"]["sha256"]
    return f'''
private def {role}Bytes := bytes (include_str "objects/{source.removeprefix("sha256:")}")
private def {role}RequestBytes := bytes (include_str "objects/{request.removeprefix("sha256:")}")
private def {role}Source : SourceIndex := ⟨{_string(source)}, {record["source"]["bytes"]}⟩
private def {role}Root : String := {_string(record["requested_target"])}
private def {role}Decoded := GeoLean.Wire.Fields.decodeBytes {decoder} {role}Bytes limits
private theorem {role}Present : {role}Decoded.isSome = true := by decide +kernel
private def {role}Declaration : {kind}Declaration := {role}Decoded.get {role}Present
private def {role}RequestDecoded :=
  GeoLean.Wire.Fields.decodeBytes (request? {role}Source.digest) {role}RequestBytes limits
private theorem {role}RequestPresent : {role}RequestDecoded.isSome = true := by decide +kernel
private def {role}Request : ChartRequest := {role}RequestDecoded.get {role}RequestPresent
private def {original} : Original{kind}Certificate {role}Bytes {role}RequestBytes limits
    {role}Source.digest {role}Declaration {role}Request :=
  ⟨Option.eq_some_of_isSome {role}Present, Option.eq_some_of_isSome {role}RequestPresent⟩
'''


def _proof_source(material, preparation_pin):
    unit = ", ".join(str(exponent) for exponent in material["output_unit"])
    kind = _FUNCTIONALS[material["functional"]]
    statement = f"""theorem selected_observed_target
    {{V X : Type*}} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace X]
    {{model : VariationalModel V}} {{world : World}} (realization : VariationalRealization model world)
    (observation : VariationalObservation V X)
    (modelExact : model.source = modelSource) (kindExact : observation.kind = {kind})
    (assumptionMeaning : String → Prop)
    (assumptionsExact : world.assumptions = worldDeclaration.assumptions.map assumptionMeaning)
    (authorityExact : worldDeclaration.authority = authorityName world.authority)
    (independentlyChecked : SourceIndex → String → VariationalRealization model world → Prop)
    (worldChecked : independentlyChecked worldSource worldDeclaration.nonemptyWitness realization)
    (interpreted : SourceIndex → SourceIndex → VariationalModel V → VariationalObservation V X → Prop)
    (interpretation : interpreted modelSource qoiSource model observation)
    (integrable : ∀ state ∈ model.solutionSet, Integrable (observation.integrand state) observation.measure)
    (first second : world.Carrier)
    (distinct : observation.value (realization.state first) ≠ observation.value (realization.state second)) :
    targetDeclaration.mode = "set-valued" ∧ world.assumptions ≠ [] ∧
      independentlyChecked worldSource worldDeclaration.nonemptyWitness realization ∧
      interpreted modelSource qoiSource model observation ∧
      observation.value (realization.state first) ∈ observation.value '' model.solutionSet ∧
      observation.value (realization.state second) ∈ observation.value '' model.solutionSet ∧
      Integrable (observation.integrand (realization.state first)) observation.measure ∧
      Integrable (observation.integrand (realization.state second)) observation.measure"""
    source = f"""import GeoLean.Scientific.VariationalObservedTarget

namespace GeoLean.SciCertTargetWorld

open GeoLean.General GeoLean.General.ScientificTypeSource MeasureTheory

set_option maxRecDepth 30000
set_option maxHeartbeats 72000000

-- Exact host preparation {preparation_pin}
private def bytes (text : String) : List UInt8 := text.toUTF8.data.toList
private def limits : GeoLean.Wire.Limits :=
  {{ bytes := {LIMITS.bytes}, depth := {LIMITS.depth}, nodes := {LIMITS.nodes}, stringChars := {LIMITS.string_chars} }}
private def unit : GeoLean.Dimension := ⟨{unit}⟩
"""
    source += "".join(_proof_original(role, material["records"][role]) for role in _DECLARATIONS)
    source += f"""
{statement} := by
  have checkedWorld : originalWorld.RealizesSelectedObservation worldSource worldRoot assumptionMeaning
      realization independentlyChecked :=
    ⟨⟨rfl, by decide +kernel⟩, by decide +kernel, assumptionsExact, authorityExact, worldChecked⟩
  let witness : VariationalObservationWitness model observation :=
    ⟨targetDeclaration.existence, none, .setValued, by
      change (observation.value '' model.solutionSet).Nonempty
      obtain ⟨state⟩ := world.nonempty
      exact ⟨_, realization.state state, realization.solves state, rfl⟩⟩
  have checked : OriginalVariationalObservation originalModel originalTarget originalQoi
      modelSource targetSource qoiSource modelRoot targetRoot qoiRoot unit witness interpreted := {{
    model_exact := ⟨modelExact, rfl, by decide +kernel⟩
    target_exact := ⟨rfl, by decide +kernel⟩
    qoi_exact := ⟨rfl, by decide +kernel⟩
    requests_exact := by decide +kernel
    links_exact := by decide +kernel
    observable_exact := by rw [kindExact] <;> decide +kernel
    unit_exact := by decide +kernel
    mode_exact := by
      change targetDeclaration.mode = "set-valued"
      decide +kernel
    witnesses_exact := by
      change targetDeclaration.existence = targetDeclaration.existence ∧ targetDeclaration.uniqueness = none
      decide +kernel
    original_interpretation := interpretation
    integrable := integrable
  }}
  exact checkedWorld.distinctObservedValues_force_setValued checked first second distinct

end GeoLean.SciCertTargetWorld

"""
    source += "".join(f"#print axioms {name}\n" for name in (*METHOD_DECLARATIONS, THEOREM))
    return source.encode("utf-8"), statement.encode("utf-8")


def _selected_records(originals, selected, observed):
    roles = {selected[role]: role for role in ("target", "qoi", "world")}
    roles[observed["target_binding"]["model"]] = "model"
    records = {}
    unit = None
    for record in selected["records"]:
        source = originals[record["source"]]
        declaration = decode_declaration(source, limits=LIMITS)
        role = roles.get(declaration.identifier)
        if role is None:
            continue
        request_raw = originals[record["request"]]
        request = decode_request(request_raw, source_digest=declaration.source_digest, limits=LIMITS)
        records[role] = {
            "identifier": declaration.identifier,
            "source": {"sha256": record["source"], "bytes": len(source)},
            "request": {"sha256": record["request"], "bytes": len(request_raw)},
            "requested_target": request.target,
            "request_authority": request.authority,
        }
        if role == "target":
            unit = declaration.payload["output_unit"]
    require(records.keys() == _DECLARATIONS.keys(), _CODE + "_ROLES")
    return records, unit


def assemble_target_world_proof_inputs(artifacts, *, adopted_digest, candidate, trust, now, max_age):
    """Bind the conditional realization proof to the host-selected original context."""
    originals = {path: raw for path, raw in artifacts.items() if path.startswith(PREFIX)}
    observed, paths = revalidate_target_world(
        originals, approval=adopted_digest, candidate=candidate, trust=trust, now=now, max_age=max_age,
    )
    original_paths = {path: raw_digest(originals[path]) for path in paths}
    contents = {pin: originals[path] for path, pin in original_paths.items()}
    selected = decode(originals[SELECTION_PATH], LIMITS)
    records, unit = _selected_records(contents, selected, observed)
    functional = observed["qoi"]["denotation"]["functional"]
    require(functional in _FUNCTIONALS, _CODE + "_FUNCTIONAL")
    material = {
        "target_world_selection_sha256": adopted_digest, "candidate": dict(candidate),
        "trust_snapshot": trust.identity(), "context": observed["context"], "target_binding": observed["target_binding"],
        "records": records, "functional": functional, "output_unit": unit,
        "world_authority": observed["world"]["denotation"]["authority"],
        "request_assumptions": observed["request_assumptions"],
        "remaining_premises": [
            "The original variational problem, field and measure need the selected mathematical interpretation.",
            "The original world requires consistent assumptions and independently checked realization.",
            "The actual outputs need integrability and distinct values in the same world.",
        ],
    }
    preparation = canonical(material, LIMITS)
    preparation_pin = raw_digest(preparation)
    proof, statement = _proof_source(material, preparation_pin)
    source_pin, statement_pin = raw_digest(proof), raw_digest(statement)
    statements = {THEOREM: statement_pin}
    roster = canonical({"format": "scicert-w38-target-world-statements/1", "statements": statements}, LIMITS)
    roster_pin = raw_digest(roster)
    derived = {preparation_pin: preparation, source_pin: proof, statement_pin: statement, roster_pin: roster}
    require(set(derived).isdisjoint(trust.withdrawn | trust.advisories)
            and max(map(len, derived.values())) <= LIMITS.bytes, _CODE + "_DERIVED")
    contents.update(derived)
    files = {pin: {"path": "objects/" + pin.removeprefix("sha256:"), "sha256": pin, "bytes": len(body)}
             for pin, body in contents.items()}
    return {
        "format": FORMAT, "status": "OPEN", "formal_intake": INTAKE, "producer": PRODUCER,
        **material, "originals": original_paths, "files": files, "proof_file": PROOF_FILE,
        "host_preparation_sha256": preparation_pin, "proof_source_sha256": source_pin,
        "statement_sha256": roster_pin, "statements": statements, "required_theorems": list(METHOD_DECLARATIONS),
        "kernel_checked": False, "empirical_applicability_established": False,
    }, contents


def publish_target_world_proof_inputs(artifacts, *, output, **options):
    """Write a source package for the independent original-world proof producer."""
    manifest, contents = assemble_target_world_proof_inputs(artifacts, **options)
    write_publication(output, MANIFEST, canonical(manifest, LIMITS), contents, manifest["files"])
    return manifest
