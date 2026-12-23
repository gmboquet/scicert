"""Bind cited readings and their single deletions to one original coupled world."""
from scicert.core.codec import decode
from scicert.core.errors import require
from scicert.evidence import reading_conflict

from . import calibrated_projection_native as physical
from . import coupled_attainment_native as attained
from . import joint_identification_native as joint


MODULE = "SciCert.UQ.CoupledReadingSubset"
MODULES = [MODULE]
METHODS = [f"{MODULE}.{name}" for name in ("Review.sound", "Review.Sound.verdict", "strict_subsets_fit")]
BINDING = "COUPLED_READING_SUBSET_NATIVE_BINDING"
VERDICTS = {"compatible": "compatible", "minimal-conflict": "minimalConflict",
            "nonminimal-conflict": "nonminimalConflict", "unresolved": "unresolved"}


def _names(names):
    return joint._list(map(joint._string, names))


def _outcome(src, tag, names, result, exclusion, prior, channels):
    require(type(result) is dict and "status" in result, BINDING)
    ordered = sorted(names, key=lambda k: (len(channels[k]["nominal_bands"]), k))
    if result["status"] == "attained":
        require(exclusion is None and result.keys() == {"status", "witness"}, BINDING)
        witness = result["witness"]
        require(type(witness) is dict and witness.keys() == {"bands", "point"}
                and type(witness["bands"]) is dict and witness["bands"].keys() == set(names), BINDING)
        indices = joint._list(attained._natural(witness["bands"][k]) for k in ordered)
        return f".attained ⟨{indices},{attained._point(src, witness['point'])}⟩"
    require(result.keys() == {"status"}, BINDING)
    if result["status"] == "unresolved":
        require(exclusion is None, BINDING)
        return ".unresolved"
    require(result["status"] == "excluded" and type(exclusion) is dict
            and exclusion.get("branches") == [] and type(exclusion.get("channels")) is dict
            and exclusion["channels"].keys() == set(names), BINDING)
    tree = physical._tree(src.lines, tag, prior, exclusion, ordered, src.budget)
    return f".excluded {tree}"


def emit(src, request):
    """Return claims over the original request and the source-bound world reconstruction."""
    if type(request) is bytes:
        request = decode(request, src.budget.limits)
    query = reading_conflict.read_query(request)
    if query is None:
        require("reading_conflict" not in src.finding, BINDING)
        return []
    report = src.finding.get("reading_conflict")
    require(type(report) is dict and report.keys() == {"world", "readings", "status", "cited", "deletions"}
            and report["world"] == query["world"] and report["readings"] == query["readings"]
            and report["status"] in VERDICTS, BINDING)
    world, names = query["world"], query["readings"]
    require(world in src.laws and set(names) <= set(src.channels), BINDING)
    pin = src.laws[world]
    prior, _, _, projection, _, _ = src.raw[pin]
    prior = tuple(prior)
    channels = projection["channels"]
    recorded = projection.get("reading_conflict")
    require(type(recorded) is dict and recorded.keys() == {"cited", "deletions"}
            and type(recorded["deletions"]) is dict and type(report["deletions"]) is dict
            and type(report["cited"]) is dict, BINDING)
    removed = names if report["cited"].get("status") == "excluded" else []
    require(set(removed) == recorded["deletions"].keys() == report["deletions"].keys(), BINDING)
    cited = _outcome(src, "CitedSubset", names, report["cited"], recorded["cited"], prior, channels)
    deletions = []
    for index, name in enumerate(removed):
        remaining = [k for k in names if k != name]
        outcome = _outcome(src, f"DeletedSubset{index}", remaining, report["deletions"][name],
                           recorded["deletions"][name], prior, channels)
        deletions.append(f"({joint._string(name)},{outcome})")

    world_name = joint._string(world)
    # Selection filters this original channel order. Each witness vector therefore
    # pairs its safe-band indices with the published channel names, including deletions.
    original_order = sorted(src.channels, key=lambda k: (len(channels[k]["nominal_bands"]), k))
    src.lines.extend([
        f"def readingSubsetReview : {MODULE}.Review :=",
        f"  ⟨⟨{world_name},{_names(names)}⟩,{cited},{joint._list(deletions)}⟩",
        "def readingSubsetWorld (r : Value) (docs : Materials) :=",
        f"  recoverWorld r docs {world_name} {joint._string(pin)}",
        "def readingSubsetOrder (r : Value) (docs : Materials) :=",
        "  (readingSubsetWorld r docs).map (fun w => w.channels.map SciCert.UQ.CoupledHistoryOriginals.Channel.name)",
    ])
    at_bytes = "requestValue originalValues"
    order = f"some {_names(original_order)}"
    verdict = "." + VERDICTS[report["status"]]
    src.checked("readingSubsetRegistered", f"{MODULE}.Query.read requestValue = some readingSubsetReview.query")
    src.checked("readingSubsetChannelOrder", f"readingSubsetOrder {at_bytes} = {order}")
    src.checked("readingSubsetChecked",
                f"readingSubsetReview.checked requestValue {world_name} (readingSubsetWorld {at_bytes}) = true")
    src.checked("readingSubsetVerdict", f"readingSubsetReview.verdict = {verdict}")
    src.lines.extend([
        "def readingSubsetClaim (r : Value) (docs : Materials) : Prop :=",
        f"  {MODULE}.Query.read r = some readingSubsetReview.query ∧ readingSubsetOrder r docs = {order} ∧",
        f"  readingSubsetReview.verdict = {verdict} ∧",
        f"  readingSubsetReview.Sound r {world_name} (readingSubsetWorld r docs) ∧",
        "  readingSubsetReview.VerdictSound (readingSubsetWorld r docs)",
        f"theorem originalReadingSubset : readingSubsetClaim {at_bytes} := by",
        f"  have sound := {MODULE}.Review.sound readingSubsetChecked",
        "  exact ⟨readingSubsetRegistered,readingSubsetChannelOrder,readingSubsetVerdict,sound,",
        f"    {MODULE}.Review.Sound.verdict sound⟩",
    ])
    src.audit("originalReadingSubset")
    return [("originalReadingSubset", "readingSubsetClaim r docs")]
