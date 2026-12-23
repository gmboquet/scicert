"""Conditional joint probabilities of reporting masks on a partition of analog sensor space.

Each axis refers to a named attempted output. The registered chart converts
its thresholds to that output's reference coordinates. Interior bins include
their lower edge and exclude their upper edge. Every Cartesian cell has one
normalized distribution over complete masks. Unlisted masks have zero mass.
No assumption of independent channel dropout is needed.
"""
from bisect import bisect_right
from dataclasses import dataclass
from fractions import Fraction
from math import prod

from scicert.core.errors import require
from scicert.core.measures import unit
from . import vector_observations as vec


FORMAT = "scicert-joint-signal-dependent-reporting/1"
SIGNAL = "post-transfer-and-measurement-error-before-reporting"
TV_SCOPE = "joint-mask-and-reported-values-at-fixed-shared-discrepancy"


@dataclass(frozen=True)
class ReportingKernel:
    # Axis indices refer to the operator output vector. Mask positions refer
    # to the attempted channels, in their registered acquisition order.
    axes: tuple
    cells: dict
    estimation_inputs: tuple

    def outcomes(self, analog):
        region = tuple(bisect_right(edges, analog[j]) for j,edges in self.axes)
        return self.cells[region]


def parse(doc, plan, channels, active):
    vec._fields(doc, ("format","case","acquisition","operator","signal","attempted_channels","signal_axes","cells",
                      "estimation_inputs"), "REPORTING_KERNEL_FIELDS")
    require(doc["format"] == FORMAT and doc["signal"] == SIGNAL and all(doc[k] == plan[k] for k in
            ("case","acquisition","operator")), "REPORTING_KERNEL_BINDING")
    attempted = [channels[j]["id"] for j in active]
    require(doc["attempted_channels"] == attempted, "REPORTING_KERNEL_ATTEMPT_INVENTORY")
    indexes = {channels[j]["id"]:j for j in active}
    axes = []
    seen = set()
    require(type(doc["signal_axes"]) is list and len(doc["signal_axes"]) <= len(active), "REPORTING_KERNEL_AXES")
    for axis in doc["signal_axes"]:
        vec._fields(axis, ("id","unit","edges"), "REPORTING_KERNEL_AXIS")
        name = axis["id"]
        require(type(name) is str and name in indexes and name not in seen, "REPORTING_KERNEL_AXIS_CHANNEL")
        seen.add(name)
        j = indexes[name]
        chart, scale, offset = unit(axis["unit"])
        require(chart == unit(channels[j]["unit"])[0], "REPORTING_KERNEL_AXIS_CHART")
        edges = axis["edges"]
        require(type(edges) is list and 1 <= len(edges) <= 32, "REPORTING_KERNEL_THRESHOLDS")
        cut = tuple(scale * vec._number(e) + offset for e in edges)
        require(all(a < b for a,b in zip(cut,cut[1:])), "REPORTING_KERNEL_THRESHOLDS")
        axes.append((j,cut))

    cells = {}
    size = prod(len(edges)+1 for _,edges in axes)
    require(type(doc["cells"]) is list and len(doc["cells"]) == size, "REPORTING_KERNEL_REGION_COVERAGE")
    for cell in doc["cells"]:
        vec._fields(cell, ("region","outcomes"), "REPORTING_KERNEL_REGION")
        region = cell["region"]
        require(type(region) is list and len(region) == len(axes) and
                all(type(i) is int and 0 <= i <= len(edges) for i,(_,edges) in zip(region,axes)),
                "REPORTING_KERNEL_REGION")
        key = tuple(region)
        require(key not in cells, "REPORTING_KERNEL_REGION_COVERAGE")
        masses = {}
        rows = cell["outcomes"]
        require(type(rows) is list and 1 <= len(rows) <= 2**len(active), "REPORTING_KERNEL_MASKS")
        for row in rows:
            vec._fields(row, ("reported","probability"), "REPORTING_KERNEL_OUTCOME")
            mask = row["reported"]
            require(type(mask) is list and len(mask) == len(active) and
                    all(type(v) is bool for v in mask), "REPORTING_KERNEL_MASK")
            pattern = tuple(mask)
            weight = vec._number(row["probability"])
            require(0 < weight <= 1 and pattern not in masses, "REPORTING_KERNEL_MASK_MASS")
            masses[pattern] = weight
        require(sum(masses.values(),Fraction()) == 1, "REPORTING_KERNEL_NORMALIZATION")
        cells[key] = tuple(masses.items())
    return ReportingKernel(tuple(axes), cells, tuple(vec._fit_inputs(doc["estimation_inputs"])))
