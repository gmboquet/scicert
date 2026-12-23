"""Fixed source identities shared by the byte-only linker and the study loader."""
from importlib.resources import files

from .ast import LanguageError, export
from .modules import MAX_MODULES, MAX_SOURCE_BYTES, MAX_TOTAL_BYTES, source_digest
from .parser import parse


STANDARD_SUPPORT = "scicert.standard.support"
SUPPORT_PIN = "sha256:d4dfef4a0128f89d62461c3e31dcaf6bb534ff36002023a11f3f81c34eae28e4"


STANDARD_COMPARISON = "scicert.standard.comparison"
COMPARISON_PIN = "sha256:d2192dc8357f2370ed2dfdf6b614ad20fea5a7c9d9bd4fa6d11d5152bb0c9d98"
STANDARD_SCORES = "scicert.standard.scores"
SCORES_PIN = "sha256:7424def7cd7717a4d3e26ab4abe67804fec577f374a183c9e5f4dfdf6074e723"
STANDARD_SOURCES = {
    STANDARD_SCORES: ("scores.sci", SCORES_PIN),
    STANDARD_SUPPORT: ("support.sci", SUPPORT_PIN),
    STANDARD_COMPARISON: ("comparison.sci", COMPARISON_PIN),
}


# Pin the actual bytes under each logical name. Neither source identifiers
# nor an adjacent filename can supply a new package edition.
_TEMPLATES = {
    "science.rates": ("rates-v1.sci", "sha256:891e61d53987b0844b604834e52279f432d517b7914308cb0d72e023e1cb70f5"),
    "science.scores": ("scores-v1.sci", "sha256:9c374598e602ed4b25c9dda50c9b620582117465a3093d611bd9d6bfcc81a9a4"),
    "science.comparison": ("comparison-v1.sci", "sha256:8e9d02713600c8364dbe680e161607d492697cf7bd7c759773c31d3983c415fe"),
}

# Byte identities published before the authoring contract amendments.
# They can be used only when the caller supplies the exact original bytes.
_RETIRED_BY_IDENTITY = {
    ("science.rates", "1"): frozenset({
        "sha256:4e220e97caec22833c5ac40c87e09da1f7173d329c124e7b78bae340ed97d015",
    }),
    ("science.scores", "1"): frozenset({
        "sha256:26bbb330cb1eb5191084469ea774b83ad78beae4b4a0595ca2374ca569d6703d",
    }),
}


def is_packaged(name):
    return name in _TEMPLATES or name.startswith("scicert.standard.")


def recognized(name, version, raw):
    edition = _TEMPLATES.get(name) or STANDARD_SOURCES.get(name)
    if edition is None or version != "1":
        return False
    pin = source_digest(raw)
    return pin == edition[1] or pin in _RETIRED_BY_IDENTITY.get((name, version), ())


def known_installed_original(name, version, supplied, current):
    """A retired edition must be explicitly supplied under its original name."""
    return recognized(name, version, supplied) and recognized(name, version, current)


def installed(name, version):
    edition = _TEMPLATES.get(name) or STANDARD_SOURCES.get(name)
    if edition is None or version != "1":
        return None
    folder = "templates" if name in _TEMPLATES else "standard"
    filename, pin = edition
    try:
        body = files(__package__).joinpath(folder).joinpath(filename).read_bytes()
    except OSError as exc:
        raise LanguageError("STUDY_LIBRARY", f"Missing installed source {name}@{version}") from exc
    if source_digest(body) != pin:
        raise LanguageError("STUDY_LIBRARY", f"Installed source differs from the reviewed {name}@{version}")
    module = parse(body)
    if (module.name, module.version) != (name, version):
        raise LanguageError("STUDY_LIBRARY", f"Wrong installed module identity for {name}@{version}")
    if name in STANDARD_SOURCES and any(n.kind != "function" or n["effects"] != ("pure",)
                                        for n in module.declarations):
        raise LanguageError("STUDY_LIBRARY", "Standard sources must contain only pure functions")
    return body


def check_standard_imports(module):
    """A standard selection must have one exact meaning at the importing site."""
    seen = set()
    local = {node.get("name") for node in module.declarations if node.kind != "import"}
    for node in module.declarations:
        if node.kind != "import" or not node["name"].startswith("scicert.standard."):
            continue
        name = node["name"]
        selected = node.get("only")
        if (name not in STANDARD_SOURCES or name in seen or node["version"] != "1"
                or not selected or len(set(selected)) != len(selected)):
            raise LanguageError("STUDY_LIBRARY", f"Select one explicit list from {name} version 1", node.span)
        if local.intersection(selected) or (node["alias"] and node["alias"] in local):
            raise LanguageError("STUDY_LIBRARY", "Remove local declarations shadowing a standard selection", node.span)
        seen.add(name)


def resolve_packaged(root, originals):
    """Complete only the reviewed package part of a bounded, offline closure.

    All user modules still come from explicit originals or opt-in adjacent
    discovery. The ordinary resolver owns reachability, ambiguity and cycles.
    """
    from .studies.balance import require

    total = len(root.source)
    rows, queue, by_name = [], [root], {}
    require(not isinstance(originals, (str, bytes)), "Supply a sequence of source modules")

    def include(raw):
        nonlocal total
        require(type(raw) is bytes and 0 < len(raw) <= MAX_SOURCE_BYTES, "Each library must be original source bytes")
        total += len(raw)
        require(len(rows) + 1 < MAX_MODULES and total <= MAX_TOTAL_BYTES, "Study library budget exceeded")
        item = parse(raw)
        if is_packaged(item.name):
            if item.name in by_name or not recognized(item.name, item.version, raw):
                raise LanguageError("STUDY_LIBRARY", "Cannot shadow an installed study module")
            by_name[item.name] = item
        rows.append(raw)
        queue.append(item)

    for raw in originals:
        include(raw)
    if is_packaged(root.name) and not recognized(root.name, root.version, root.source):
        raise LanguageError("STUDY_LIBRARY", "Choose a study name outside the installed library identities")
    for module in queue:
        check_standard_imports(module)
        for node in module.declarations:
            if node.kind != "import":
                continue
            name, version = node["name"], node["version"]
            require(not name.startswith("scicert.packages."), "Evidence studies require source-backed modules", node)
            if not is_packaged(name):
                continue
            if version != "1":
                raise LanguageError("STUDY_LIBRARY", f"Unknown study library {name}@{version}", node.span)
            if name not in by_name:
                raw = installed(name, version)
                if raw is None:
                    raise LanguageError("STUDY_LIBRARY", f"Unknown study library {name}@{version}", node.span)
                include(raw)
            if name in STANDARD_SOURCES:
                available = {f["name"] for f in by_name[name].declarations}
                if not set(node["only"]) <= available:
                    raise LanguageError("STUDY_LIBRARY", f"Unknown selection from {name}@{version}", node.span)
    return tuple(rows)


def standard_selections(module, originals):
    """Retain all selected originals as UTF-8, including applicability comments."""
    check_standard_imports(module)
    from .studies.adjacent import module_sources
    originals = module_sources(originals)
    selected = []
    for node in module.declarations:
        if node.kind == "import" and node["name"] in STANDARD_SOURCES:
            name = node["name"]
            _, pin = STANDARD_SOURCES[name]
            matches = [body for body in originals if source_digest(body) == pin]
            if len(matches) != 1:
                raise LanguageError("STUDY_LIBRARY", f"Expected one reviewed source for {name}", node.span)
            original = matches[0]
            selected.append({"module": name, "version": node["version"], "selected": list(node["only"]),
                             "import_span": export(node.span), "source_sha256": pin,
                             "source": original.decode("utf-8")})
    return selected
