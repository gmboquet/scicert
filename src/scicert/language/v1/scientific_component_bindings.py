"""Pin the source behind a model member, including imports and local defaults."""

from .checker import Checker
from .compiler import digest
from .questions import semantic_tree


def bind_components(block, members, ordinary, links, origins, parameters):
    """Record substitution dependencies without equating a signature with a law.

    Model inputs are typed terminals here. Actual datasets and support maps
    stay in the experiment. For a cycle, record the entire reachable set once.
    This is not a solve, a purity check or an assertion of substitutability.
    """
    local = {item["name"]: item for item in block["members"] if item.kind == "model_variable"}
    symbols = {(s["module"], s["version"], s["original_name"]): name for name, s in origins.items()}
    cache = {}

    def describe(name):
        if name not in cache:
            src = origins[name]
            public = f"{src['module']}@{src['version']}.{src['original_name']}"
            cache[name] = ({"component": public, "definition": digest(semantic_tree(ordinary[name]))},
                           {"component": public, "source_sha256": src["source_sha256"], "span": src["span"]})
        return cache[name]

    def reads(node):
        return set().union(*(Checker.free_names(node[k]) for k in ("value", "left", "right")
                             if node.get(k) is not None))

    local_edges = {name: reads(item) for name, item in local.items()}
    for item, member in zip((n for n in block["members"] if n.kind != "property"), members, strict=True):
        ports, functions = set(), set()
        pending = list(reads(item))
        while pending:
            name = pending.pop()
            if name in local:
                if name not in ports:
                    ports.add(name)
                    pending.extend(local_edges[name])
            elif name in ordinary:
                functions.add(name)
        # A helper's free names are lexical globals, never identically named ports.
        pending, reached = list(functions), set()
        while pending:
            name = pending.pop()
            if name in reached or name not in ordinary:
                continue
            reached.add(name)
            pending.extend(links[name])
            if ordinary[name].kind == "function":
                s = origins[name]
                for suffix in ("_requires", "_ensures", "_replaces"):
                    companion = symbols.get((s["module"], s["version"], s["original_name"] + suffix))
                    if companion is not None:
                        pending.append(companion)
        if not ports and not reached:
            continue
        selected = sorted(reached, key=lambda name: describe(name)[0]["component"])
        port_uses = []
        for name in sorted(ports):
            port_use = {"name": name, "definition": digest(semantic_tree(local[name]))}
            setting = parameters.get(name, {}).get("configuration")
            if setting is not None:
                port_use["configuration_sha256"] = setting["identity"]
            port_uses.append(port_use)
        body = {"format": "scicert-physical-component-use/1", "ports": port_uses,
                "definitions": [describe(n)[0] for n in selected]}
        member["component_use"] = {**body, "identity": digest(body), "origins": [describe(n)[1] for n in selected],
                                   "status": "OPEN_COMPONENT_APPLICATION"}
