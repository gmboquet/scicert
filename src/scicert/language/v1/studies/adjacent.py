"""Explicit, same-namespace equation libraries beside a study file."""
from ..modules import MAX_MODULES, MAX_SOURCE_BYTES, MAX_TOTAL_BYTES
from . import _source
from .balance import require
from .portable import valid_path
from .study_libraries import installed, is_packaged, known_installed_original


def module_sources(originals):
    """Capture bounded immutable bytes once, including from one-shot providers."""
    require(not isinstance(originals, (str, bytes)), "Supply a sequence of original module bytes")
    sources = []
    total = 0
    try:
        iterator = iter(originals)
    except TypeError:
        require(False, "Supply an iterable of source module bytes")
    for raw in iterator:
        require(type(raw) is bytes and 0 < len(raw) <= MAX_SOURCE_BYTES, "Supply original SciCert module bytes")
        total += len(raw)
        require(len(sources) < MAX_MODULES - 1 and total <= MAX_TOTAL_BYTES, "Study dependency limit exceeded")
        sources.append(raw)
    return tuple(sources)


def _selection(root):
    studies = [n for n in root.declarations if n.get("category") == "study"]
    if len(studies) != 1:
        return None
    study = studies[0]
    properties = [p for p in study["members"] if p.kind == "property"]
    options = {p["name"]: p["value"] for p in properties}
    if "libraries" not in options or "assurance" not in options:
        return None
    if options["assurance"].get("value") not in ("evidence-study/1", "documentary-review/1"):
        return None
    require(len(options) == len(properties), "Declare each study option only once", study)
    require(options["libraries"].get("value") == "adjacent", "Select adjacent SciCert libraries", study)
    # Legacy science modules are pinned pure sources. Importing the full
    # module does not grant access to any file beside the study.
    for node in root.declarations:
        if node.kind == "import" and "only" not in node.fields:
            require(is_packaged(node["name"]) and node["name"].startswith("science."),
                    "Select adjacent and standard declarations explicitly", node)
    require("." in root.name, "Use a qualified study name", study)
    require(not is_packaged(root.name), "Use a study name outside the packaged libraries", study)
    return study


def originals(path, source, supplied):
    """Load only explicitly selected siblings. Never search for a package on disk.

    Preserve supplied package originals, including recognized earlier editions.
    The study resolver fills implicit package selections from its pinned sources.
    """
    from ..library_sources import check_standard_imports
    from .program import _asset_reader

    if b"libraries" not in source:
        return supplied
    modules = module_sources(supplied)
    root = _source(source)
    study = _selection(root)
    if study is None:
        return modules

    available = {}
    for raw in modules:
        module = _source(raw)
        key = module.name, module.version
        require(key not in available, "Duplicate original library", study)
        available[key] = raw

    prefix = root.name.rpartition(".")[0]
    read = _asset_reader(path.parent, MAX_SOURCE_BYTES)
    filenames = set()
    selected = {}
    pending = [root]
    total = len(root.source)
    while pending:
        module = pending.pop()
        check_standard_imports(module)
        imports = [node for node in module.declarations if node.kind == "import"]
        # Resolve reserved names first, regardless of import order. In particular,
        # an unknown edition cannot become a request for a sibling file.
        for node in sorted(imports, key=lambda d: not is_packaged(d["name"])):
            key = node["name"], node["version"]
            if key in selected:
                continue
            require(len(selected) < MAX_MODULES - 1, "Study dependency limit exceeded", node)
            if is_packaged(node["name"]):
                current = installed(*key)
                require(current is not None, "Select a known edition of the installed library", node)
                raw = available.get(key, current)
                require(known_installed_original(*key, raw, current), "Cannot shadow an installed study module", node)
            else:
                owner, _, leaf = node["name"].rpartition(".")
                filename = leaf + ".sci"
                require(owner == prefix and valid_path(filename) and node["name"] != root.name
                        and not node["name"].startswith("scicert.packages.")
                        and filename.casefold() != path.name.casefold(),
                        "Select a distinct library in the study namespace", node)
                require(filename.casefold() not in filenames, "Select one identity per adjacent filename", node)
                filenames.add(filename.casefold())
                raw = read(filename, node)
                require(0 < len(raw) <= MAX_SOURCE_BYTES, "Supply original SciCert module bytes", node)
                require(key not in available or available[key] == raw, "Supplied and adjacent libraries differ", node)
            total += len(raw)
            require(total <= MAX_TOTAL_BYTES, "Study dependency limit exceeded", node)
            original = _source(raw)
            require((original.name, original.version) == key, "Adjacent module name or version changed", node)
            selected[key] = raw
            pending.append(original)
    require(available.keys() <= selected.keys(), "Unselected adjacent study dependency", study)
    return tuple(raw for key, raw in selected.items() if key in available or not is_packaged(key[0]))
