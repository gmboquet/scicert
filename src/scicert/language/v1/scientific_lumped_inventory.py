"""Declare a finite, spatially integrated inventory balance with exact exterior ports."""

from collections import defaultdict

from scicert.campaign.scientific_provenance import is_pin

from .compiler import digest
from .modules import _expression_path
from .scientific_boundary import _opening
from .scientific_support import elements, fields, label, need

FORMAT = "lumped_inventory/1"


def _rates(node, ports):
    result = {}
    for item in elements(node):
        path = _expression_path(item)
        name = path[0] if path and len(path) == 1 else None
        port = ports.get(name)
        need(port is not None and port["role"] in {"input", "output", "parameter"}
             and port["unit"] is not None and name not in result,
             "LUMPED_INVENTORY_PORT", "select each typed local inventory rate exactly once", item)
        result[name] = port["contract_identity"]
    return result


def lower(node, scope, ports, props):
    """Check named integrated support and typed openings without declaring face traces."""
    spec = fields(node, {"format", "support", "supplies", "losses"})
    support = label(spec["support"])
    space, clock = scope["space"], scope["time"]
    need(label(spec["format"]) == FORMAT and is_pin(support)
         and space.keys() == {"id", "kind"} and space["kind"] in {"nominal", "area", "volume"}
         and clock["kind"] == "interval" and clock["endpoints"] == "closed"
         and not elements(props["boundary"]), "LUMPED_INVENTORY_SUPPORT",
         "use a named nominal support, integrated area or integrated volume with no spatial coordinates or face schedule, "
         "an exact closed clock and a pinned support original", node)
    supplies, losses = (_rates(spec[key], ports) for key in ("supplies", "losses"))
    need(supplies.keys().isdisjoint(losses), "LUMPED_INVENTORY_PORT",
         "declare each exterior port with exactly one direction", node)
    body = {"format": FORMAT, "scope": scope, "support_original": support,
            "supplies": supplies, "losses": losses,
            "opening": {name: row for name, (_, row) in _opening(props["initial"], ports).items()},
            "spatial_fluxes": "UNRESOLVED_BEYOND_DECLARED_INTEGRATED_EXCHANGES"}
    return {**body, "identity": digest(body)}


def check_exterior(domain, balances, node):
    """Require each authored port to be external or cancel with its same-quantity counterpart."""
    seen = defaultdict(list)
    for law in balances:
        for term in law["terms"]:
            seen[term["port"]].append((term["coefficient"], law["quantity"]))
    exterior = {port: sign for key, sign in (("supplies", 1), ("losses", -1)) for port in domain[key].values()}
    need(exterior.keys() <= seen.keys(), "LUMPED_INVENTORY_UNUSED_PORT",
         "book every declared exterior port in its matching extensive balance", node)
    for port, rows in seen.items():
        if port in exterior:
            need(len(rows) == 1 and rows[0][0] == exterior[port], "LUMPED_INVENTORY_EXTERIOR_SIGN",
                 "book each exterior rate once with its declared direction", node)
        else:
            need(len(rows) == 2 and rows[0][0] + rows[1][0] == 0 and rows[0][1] == rows[1][1],
                 "LUMPED_INVENTORY_TRANSFER", "internal rates must cancel once in matching extensive quantities", node)
