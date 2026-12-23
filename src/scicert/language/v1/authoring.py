"""Readable source starters for the installed scientific language."""

from collections.abc import Mapping
from importlib.resources import files
from json import dumps

from scicert.core.budget import Limits
from scicert.core.codec import canonical, raw_digest
from scicert.core.errors import require

from .ast import LanguageError
from .compiler import compile_source
from .formatter import annotation
from .modules import _name_parts, resolve
from .parser import KEYWORDS, parse


TEMPLATES = {
    "water-balance": ("water_balance", "1", "Account for a constant flow through a tank"),
    "composed-mean": ("composed_mean", "1.0", "Compare a mean against observations"),
    "schedule": ("schedule", "1", "Schedule two jobs with order-dependent setup times"),
    "archive": ("archive", "1", "Distinguish fixed and variable record lengths"),
    "flood-warning": ("flood_warning", "1", "Compare infiltration laws and specify warning requirements"),
    "geothermal": ("geothermal", "1", "Compare permeability laws and specify well limits"),
}
ASSESSMENT_REQUEST_BYTES = Limits().bytes
ASSESSMENT_BINDING_LIMIT = 32
ASSESSMENT_ROUTES = ("observational", "attributed-prose")


def study_starter(module_name: str, *, template_name: str = "water-balance") -> tuple[bytes, dict]:
    """Return a checked draft source and its source-owned input declarations."""
    _name_parts(module_name)
    if template_name not in TEMPLATES:
        raise LanguageError("STUDY_TEMPLATE", "Choose a supported study starter")
    template_module, version, _ = TEMPLATES[template_name]
    resource = files("scicert").joinpath("language", "v1", "templates", f"{template_name}.sci")
    template = resource.read_bytes()
    original_module = f'module templates.{template_module} version "{version}";'.encode("ascii")
    if template.count(original_module) != 1:
        raise LanguageError("STUDY_TEMPLATE_MODULE", "The packaged starter has an invalid module header")
    source = template.replace(original_module, f'module {module_name} version "{version}";'.encode("ascii"), 1)
    artifact = compile_source(source)
    module = parse(source)
    inputs = [
        {"name": declaration["name"], "type": annotation(declaration["type"])}
        for declaration in module.declarations
        if declaration.kind == "input"
    ]
    summary = {
        "format": "scicert-language-study-template/1",
        "language": module.language,
        "module": artifact["module"],
        "source_sha256": artifact["source_sha256"],
        "inputs": inputs,
    }
    if "questions" in artifact:
        summary["questions"] = artifact["questions"]
    if template_name == "composed-mean":
        summary["additional_inputs"] = [
            {"role": "observations", "location": "observations in original source or its locked modules"},
            {"role": "certificate_request", "location": "independently adopted original request"},
        ]
    return source, summary


def effort_inventory(source, dependencies=()):
    """Local descriptive counts. No assessment lookup and no performance verdict."""
    from .author_inventory import account, tokenizer_identity
    files = [account("source", source, "scicert", "model", excluded={})]
    for ordinal, raw in enumerate(dependencies, 1):
        files.append(account(f"module-{ordinal}", raw, "scicert", "import", excluded={}))
    return {"format": "author-source-inventory/1", "lexers": tokenizer_identity(),
            "files": files, "scope": "explicit source operands only, no exclusions or adoption"}


def water_balance_starter(module_name: str) -> tuple[bytes, dict]:
    return study_starter(module_name)


def propose_composed_request(
    source: bytes, dependencies: tuple[bytes, ...], *, module_lock: bytes,
) -> tuple[bytes, dict]:
    """Prepare the author's proposed claim targets for independent adoption."""
    from .certificates import ASSUMPTIONS, PROFILE, REQUEST_FORMAT

    if type(module_lock) is not bytes:
        raise LanguageError("MODULE_LOCK_SELECTION", "Supply the original selected module lock")
    artifact = compile_source(source, dependencies, expected_lock=module_lock)
    claims = artifact.get("scientific")
    if claims is None or claims["profile"] != PROFILE:
        raise LanguageError("COMPOSED_REQUEST_PROFILE", "Use a scalar linear and bounded-mean study")
    request = canonical({
        "format": REQUEST_FORMAT, "profile": PROFILE, **claims["targets"], "assumptions": list(ASSUMPTIONS),
    })
    return request, {
        "status": "DRAFT_REQUEST_PREPARED",
        "source_sha256": artifact["source_sha256"],
        "dependency_sha256s": [raw_digest(raw) for raw in dependencies],
        "module_lock_original_sha256": raw_digest(module_lock),
        "compilation_identity": artifact["identity"],
        "request_sha256": raw_digest(request),
        "independent_adoption_required": True,
    }


def prepare_notebook_assessment(
    selection: bytes, *, selection_sha256: str, module_name: str, originals: Mapping[str, bytes],
) -> tuple[bytes, dict]:
    """Prepare an assessment from the adopted notebook custody selection."""
    from scicert.packages import notebook_evidence

    _name_parts(module_name)
    target = notebook_evidence.selected_execution(selection, selection_sha256)
    review = notebook_evidence.verify(notebook_evidence.OPERATOR, target, originals, selection)
    arguments = ", ".join(f'{name}="{digest}"' for name, digest in target.items())
    source = (
        f'language "1.0"; module {module_name} version "1";\n'
        'import scicert.packages.notebook_evidence version "1.0" as notebook;\n'
        'let result = 0;\n'
        f'inference selected {{ definition = notebook.review_execution({arguments}); }}\n'
    ).encode("ascii")
    resolve(source)
    return source, {
        "status": "NOTEBOOK_ASSESSMENT_PREPARED",
        "source_sha256": raw_digest(source),
        "request_sha256": selection_sha256,
        "binding": "selected",
        "notebook_review": review,
    }


def _acquisition_definition(raw):
    from scicert.numerics.rational import format_q

    from .acquisition_source import lower, read_adopted_request, validate_protocol

    adopted = read_adopted_request(raw)
    selected = adopted["source"]
    transformations = lower(selected)
    validate_protocol(adopted["protocol"], selected)
    terms = [dumps(selected[key]) for key in ("dataset_digest", "study", "regime", "unit", "frame")]
    steps = []
    for transform in transformations:
        scale, offset = transform.operator.scale, transform.operator.offset
        # Exact rational strings let the adopted method retain its full numeric range.
        steps.append(f'{{id: {dumps(transform.identifier)}, scale: "{format_q(scale)}", '
                     f'offset: "{format_q(offset)}"}}')
    terms.append("[" + ", ".join(steps) + "]")
    return "acquisition_validation(" + ", ".join(terms) + ")"


def _attributed_definition(raw):
    from scicert.packages.source_synthesis import read_adopted_request

    selected = read_adopted_request(raw)
    arguments = ", ".join(f"{name}={dumps(pin)}" for name, pin in selected.items())
    return f"review.assess({arguments})"


def prepare_original_assessment(
    requests: Mapping[str, bytes], *, expected_request_sha256s: Mapping[str, str], module_name: str, route: str,
) -> tuple[bytes, dict]:
    """Generate source for adopted observation or attribution requests before opening evidence."""
    _name_parts(module_name)
    require(route in ASSESSMENT_ROUTES, "ORIGINAL_ASSESSMENT_ROUTE")
    require(isinstance(requests, Mapping) and isinstance(expected_request_sha256s, Mapping),
            "ORIGINAL_ASSESSMENT_REQUESTS")
    requests, pins = dict(requests), dict(expected_request_sha256s)
    require(requests.keys() == pins.keys() and 0 < len(requests) <= ASSESSMENT_BINDING_LIMIT,
            "ORIGINAL_ASSESSMENT_REQUESTS")
    for binding, raw in requests.items():
        require(type(binding) is str and len(_name_parts(binding)) == 1 and binding not in KEYWORDS and binding != "result",
                "ORIGINAL_ASSESSMENT_BINDING")
        require(type(raw) is bytes and 0 < len(raw) <= ASSESSMENT_REQUEST_BYTES
                and raw_digest(raw) == pins[binding], "ORIGINAL_ASSESSMENT_REQUEST", path=binding)
    lines = [f'language "1.0"; module {module_name} version "1";']
    if route == "attributed-prose":
        lines.append('import scicert.packages.source_synthesis version "1.0" as review;')
        definition = _attributed_definition
    else:
        definition = _acquisition_definition
    lines.append(f"let result = {len(requests)};")
    lines.extend(f"validation {binding} {{ definition = {definition(raw)}; }}" for binding, raw in requests.items())
    source = ("\n".join(lines) + "\n").encode("ascii")
    compile_source(source)
    return source, {
        "status": "ORIGINAL_ASSESSMENT_PREPARED", "route": route, "module": module_name,
        "source_sha256": raw_digest(source), "request_sha256s": pins,
        "evidence_opened": False, "result_role": "selected_assessment_count",
        "scientific_qualification_established": False,
    }
