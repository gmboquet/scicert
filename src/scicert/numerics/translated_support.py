"""Observation on time supports with one bounded clock translation."""

from __future__ import annotations

from bisect import bisect_left, bisect_right
from dataclasses import dataclass
from fractions import Fraction

from ..core.budget import Budget
from ..core.errors import require

Interval = tuple[Fraction, Fraction]


@dataclass(frozen=True)
class SupportImage:
    nominal: Fraction
    bounds: Interval


class ConstantSupportSeries:
    """Represent a constant nominal and uniform bounds on each time support."""

    def __init__(self, edges: tuple[Fraction, ...], points: tuple[Fraction, ...], images: tuple[Interval, ...],
                 *, complete_means: tuple[Interval | None, ...] | None = None, budget: Budget | None = None):
        """Optionally bound the exact mean on each complete support separately."""
        self.budget = budget or Budget()
        require(bool(points) and len(edges) == len(points) + 1 and len(images) == len(points)
                and all(type(t) is Fraction for t in edges), "TRANSLATED_SUPPORT_SHAPE")
        self.edges, self.points, self.images = tuple(edges), tuple(points), tuple(images)
        if complete_means is not None:
            require(type(complete_means) is tuple and len(complete_means) == len(points),
                    "TRANSLATED_SUPPORT_COMPLETE_MEANS_SHAPE")
        self.prefix = [(Fraction(0),) * 3]
        for start, end, point, image in zip(self.edges[:-1], self.edges[1:], self.points, self.images, strict=True):
            require(start < end and type(point) is Fraction and type(image) is tuple and len(image) == 2
                    and all(type(val) is Fraction for val in image) and image[0] <= point <= image[1],
                    "TRANSLATED_SUPPORT_ROW")
            dt = self.budget.fraction(end - start)
            self.prefix.append(tuple(self.budget.fraction(total + self.budget.fraction(dt * val))
                for total, val in zip(self.prefix[-1], (point, *image), strict=True)))
        complete = (None, None) if complete_means is None else self._complete_supports(complete_means)
        self.complete_corrections, self.complete_intervals = complete

    def minus_piecewise_constant(self, reference: tuple[Fraction, ...]) -> ConstantSupportSeries:
        """Subtract a fixed rate per original support before any clock translation."""
        require(type(reference) is tuple and len(reference) == len(self.points)
                and all(type(value) is Fraction for value in reference), "TRANSLATED_SUPPORT_REFERENCE_SHAPE")
        exact = self.budget.fraction
        points = tuple(exact(point - known) for point, known in zip(self.points, reference, strict=True))
        images = tuple(tuple(exact(value - known) for value in image)
                       for image, known in zip(self.images, reference, strict=True))
        complete_means = None
        if self.complete_intervals is not None:
            complete_means = tuple(
                None if total is None else tuple(exact(exact(value / self.budget.fraction(end - start)) - known)
                                                  for value in total)
                for start, end, total, known in zip(
                    self.edges[:-1], self.edges[1:], self.complete_intervals, reference, strict=True
                )
            )
        return ConstantSupportSeries(self.edges, points, images, complete_means=complete_means, budget=self.budget)

    def _complete_supports(self, means):
        prefix = [(Fraction(0), Fraction(0))]
        intervals = []
        for i, (image, mean) in enumerate(zip(self.images, means, strict=True)):
            self.budget.tick()
            if mean is None:
                prefix.append(prefix[-1])
                intervals.append(None)
                continue
            require(type(mean) is tuple and len(mean) == 2 and all(type(val) is Fraction for val in mean),
                    "TRANSLATED_SUPPORT_COMPLETE_MEAN")
            lo, hi = max(image[0], mean[0]), min(image[1], mean[1])
            require(lo <= hi, "TRANSLATED_SUPPORT_INCONSISTENT_COMPLETE_MEAN")
            dt = self.edges[i + 1] - self.edges[i]
            total = self.budget.fraction(dt * lo), self.budget.fraction(dt * hi)
            intervals.append(total)
            lower, upper = prefix[-1]
            prefix.append((self.budget.fraction(lower + total[0] - dt * image[0]),
                           self.budget.fraction(upper + total[1] - dt * image[1])))
        return tuple(prefix), tuple(intervals)

    def _primitive(self, at: Fraction):
        if at == self.edges[-1]:
            return self.prefix[-1]
        i = bisect_right(self.edges, at) - 1
        dt = at - self.edges[i]
        return tuple(self.budget.fraction(total + self.budget.fraction(dt * value))
                     for total, value in zip(self.prefix[i], (self.points[i], *self.images[i]), strict=True))

    def _integral(self, start, end):
        return tuple(self.budget.fraction(b - a) for a, b in zip(self._primitive(start), self._primitive(end), strict=True))

    def _overlap(self, i, start, end):
        return max(Fraction(0), min(self.edges[i + 1], end) - max(self.edges[i], start))

    def _window_ends(self, start, end):
        return {bisect_right(self.edges, start) - 1, bisect_left(self.edges, end) - 1}

    def _conserved_bounds(self, start, end, *, direct=None):
        lower, upper = self._integral(start, end)[1:] if direct is None else direct
        first = bisect_left(self.edges, start)
        stop = bisect_right(self.edges, end) - 1
        if first < stop:
            lower += self.complete_corrections[stop][0] - self.complete_corrections[first][0]
            upper += self.complete_corrections[stop][1] - self.complete_corrections[first][1]
        for index in self._window_ends(start, end):
            self.budget.tick()
            total = self.complete_intervals[index]
            if first <= index < stop or total is None:
                continue
            length = self._overlap(index, start, end)
            remaining = self.edges[index + 1] - self.edges[index] - length
            lo, hi = self.images[index]
            # Subtract the possible integral on the excluded part from the
            # complete integral. Both this and the direct local bound apply.
            lower += max(Fraction(0), total[0] - remaining * hi - length * lo)
            upper += min(Fraction(0), total[1] - remaining * lo - length * hi)
        return self.budget.fraction(lower), self.budget.fraction(upper)

    def _complete_breakpoints(self, start, end, offsets):
        if self.complete_intervals is None:
            return offsets
        candidates = set(offsets)
        for a, b in zip(offsets, offsets[1:]):
            midpoint = (a + b) / 2
            for index in self._window_ends(start + midpoint, end + midpoint):
                self.budget.tick()
                total = self.complete_intervals[index]
                lo, hi = self.images[index]
                if total is None or hi == lo:
                    continue
                length_a = self._overlap(index, start + a, end + a)
                length_b = self._overlap(index, start + b, end + b)
                duration = self.edges[index + 1] - self.edges[index]
                # Overlap is affine inside this clock partition. Add the two
                # breakpoints where the complement overtakes the rate bound.
                for threshold in ((duration * hi - total[0]) / (hi - lo),
                                  (total[1] - duration * lo) / (hi - lo)):
                    if min(length_a, length_b) < threshold < max(length_a, length_b):
                        candidates.add(self.budget.fraction(
                            a + (b - a) * (threshold - length_a) / (length_b - length_a)
                        ))
        return tuple(sorted(candidates))

    def _integral_bounds(self, start, end, offsets):
        if self.complete_intervals is None:
            rows = [self._integral(start + dt, end + dt) for dt in offsets]
            return min(row[1] for row in rows), max(row[2] for row in rows)
        bounds = [self._conserved_bounds(start + dt, end + dt)
                  for dt in self._complete_breakpoints(start, end, offsets)]
        return min(row[0] for row in bounds), max(row[1] for row in bounds)

    @staticmethod
    def _clock(offset, nominal):
        require(type(offset) is tuple and len(offset) == 2 and all(type(x) is Fraction for x in (*offset, nominal))
                and offset[0] <= nominal <= offset[1], "TRANSLATED_SUPPORT_CLOCK")
        return offset

    def _window_offsets(self, start, end, offset, nominal):
        require(type(start) is Fraction and type(end) is Fraction and start < end, "TRANSLATED_SUPPORT_WINDOW")
        lo, hi = self._clock(offset, nominal)
        if start + lo < self.edges[0] or end + hi > self.edges[-1]:
            return None
        offsets = {lo, hi}
        for time in (start, end):
            begin = bisect_left(self.edges, time + lo)
            stop = bisect_right(self.edges, time + hi)
            for edge in self.edges[begin:stop]:
                offsets.add(self.budget.fraction(edge - time))
        return tuple(sorted(offsets))

    def clock_breakpoints(
        self, start: Fraction, end: Fraction, offset: Interval, nominal: Fraction = Fraction(0),
    ) -> tuple[Fraction, ...] | None:
        """Return offsets between which both moving-window integral bounds are affine."""
        base = self._window_offsets(start, end, offset, nominal)
        return None if base is None else self._complete_breakpoints(start, end, base)

    def integral(self, start: Fraction, end: Fraction) -> SupportImage | None:
        """Return the signed amount on a fixed window and the matching nominal amount."""
        require(type(start) is Fraction and type(end) is Fraction and start < end, "TRANSLATED_SUPPORT_WINDOW")
        if start < self.edges[0] or end > self.edges[-1]:
            return None
        nominal, lower, upper = self._integral(start, end)
        bounds = (lower, upper) if self.complete_intervals is None else self._conserved_bounds(
            start, end, direct=(lower, upper),
        )
        return SupportImage(nominal, bounds)

    def mean(self, start: Fraction, end: Fraction, offset: Interval, nominal: Fraction = Fraction(0)) -> SupportImage | None:
        """Enclose a shared-clock mean. Complete means can exclude the nominal."""
        offsets = self._window_offsets(start, end, offset, nominal)
        if offsets is None:
            return None
        # Local rate integrals are affine between support edges. An admitted
        # total can add breakpoints where a clipped part uses its complement.
        lower, upper = self._integral_bounds(start, end, offsets)
        duration = end - start
        point = self._integral(start + nominal, end + nominal)[0]
        return SupportImage(self.budget.fraction(point / duration),
                            (self.budget.fraction(lower / duration), self.budget.fraction(upper / duration)))

    def point(self, time: Fraction, offset: Interval, side: str, nominal: Fraction = Fraction(0)) -> SupportImage | None:
        """Use a declared nominal side, enclosing both limits at interior jumps."""
        require(type(time) is Fraction and side in {"left", "right"}, "TRANSLATED_SUPPORT_POINT")
        lo, hi = self._clock(offset, nominal)
        if time + lo <= self.edges[0] or time + hi >= self.edges[-1]:
            return None
        first = bisect_left(self.edges, time + lo) - 1
        stop = bisect_right(self.edges, time + hi)
        i = (bisect_left if side == "left" else bisect_right)(self.edges, time + nominal) - 1
        bands = self.images[first:stop]
        for _ in bands:
            self.budget.tick()
        return SupportImage(self.points[i], (min(a for a, _ in bands), max(b for _, b in bands)))
