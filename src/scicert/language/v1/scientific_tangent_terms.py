"""Exact SI expression DAG and its formal first variation on an open smooth cell."""

from fractions import Fraction

from .exact_wire import format_rational


SCALAR = (0,) * 7
MAX_TERMS = 4096
MAX_WORK = 32768


class OpenRule(Exception):
    def __init__(self, reason, at):
        self.reason = reason
        self.at = at
        super().__init__(reason)


def dimension(left, right, sign):
    return tuple(a + sign*b for a, b in zip(left, right, strict=True))


class Terms:
    """Node indices are local to one request. All constants and variables are in SI."""

    def __init__(self):
        self.nodes = []
        self.index = {}
        self.constants = {}
        self.variables = {}
        self.guards = {}
        self.work = 0
        self.rewrites = []

    def tick(self, at):
        self.work += 1
        if self.work > MAX_WORK:
            raise OpenRule("SYMBOLIC_WORK_LIMIT", at)

    def _intern(self, op, args, dim, at, **fields):
        self.tick(at)
        dim = tuple(dim)
        if len(dim) != 7 or any(abs(k) > 127 for k in dim):
            raise OpenRule("DIMENSION_RANGE", at)
        key = (op, args, dim, tuple(fields.items()))
        if key in self.index:
            return self.index[key]
        i = len(self.nodes)
        if i >= MAX_TERMS:
            raise OpenRule("SYMBOLIC_TERM_LIMIT", at)
        self.index[key] = i
        self.nodes.append({"op": op, "operands": list(args), "dimension": list(dim), "at": at, **fields})
        return i

    def dim(self, i):
        return tuple(self.nodes[i]["dimension"])

    def literal(self, value, dim, at):
        q = Fraction(value)
        if max(q.numerator.bit_length(), q.denominator.bit_length()) > 8192:
            raise OpenRule("COEFFICIENT_RANGE", at)
        i = self._intern("literal", (), dim, at, value_si=format_rational(q))
        self.constants[i] = q
        return i

    def variable(self, role, name, pin, dim, at):
        i = self._intern("variable", (), dim, at, role=role, name=name, contract=pin)
        self.variables[i] = role
        return i

    def combine(self, op, a, b, at):
        left, right = self.dim(a), self.dim(b)
        if op in {"+", "-"}:
            if left != right:
                raise OpenRule("INCOMMENSURATE_SUM", at)
            dim = left
        elif op in {"*", "/"}:
            dim = dimension(left, right, 1 if op == "*" else -1)
        else:
            raise OpenRule("UNSUPPORTED_OPERATION", at)
        x, y = self.constants.get(a), self.constants.get(b)
        if op == "/":
            if y == 0:
                raise OpenRule("ZERO_DIVISOR", at)
            if y is None:
                self.guards.setdefault(b, {"predicate": "nonzero_on_entire_cell", "term": b, "at": at})
        # All children have already been lowered. Rewrites never remove their domain guards.
        if x is not None and y is not None:
            value = x + y if op == "+" else x - y if op == "-" else x*y if op == "*" else x/y
            result, rule = self.literal(value, dim, at), "exact_constants"
        elif op == "-" and a == b:
            result, rule = self.literal(0, dim, at), "identical_difference"
        elif op == "*" and (x == 0 or y == 0):
            result, rule = self.literal(0, dim, at), "zero_product"
        elif (op in {"+", "-"} and y == 0) or (op in {"*", "/"} and y == 1 and right == SCALAR):
            result, rule = a, "right_identity"
        elif (op == "+" and x == 0) or (op == "*" and x == 1 and left == SCALAR):
            result, rule = b, "left_identity"
        else:
            return self._intern(op, (a, b), dim, at)
        self.tick(at)
        self.rewrites.append({"rule": rule, "op": op, "operands": [a, b], "result": result, "at": at})
        return result

    def power(self, base, exponent, at):
        if type(exponent) is not int or abs(exponent) > 32:
            raise OpenRule("FIXED_INTEGER_POWER_REQUIRED", at)
        result = self.literal(1, SCALAR, at)
        if exponent == 0:
            if self.constants.get(base) == 0:
                raise OpenRule("ZERO_POWER_CONVENTION", at)
            if base not in self.constants:
                self.guards.setdefault(base, {"predicate": "nonzero_on_entire_cell", "term": base, "at": at})
        for _ in range(abs(exponent)):
            result = self.combine("*", result, base, at)
        if exponent < 0:
            result = self.combine("/", self.literal(1, SCALAR, at), result, at)
        return result

    def jacobian(self, roots):
        """Compute partials from the value nodes, never by a second author expression."""
        variables = list(self.variables)
        count = len(self.nodes)
        if count * len(variables) > MAX_WORK:
            raise OpenRule("JACOBIAN_WORK_LIMIT", self.nodes[roots[0]]["at"])
        columns = []
        for var in variables:
            tangent = []
            for i in range(count):
                item = self.nodes[i]
                op, at = item["op"], item["at"]
                dim = dimension(self.dim(i), self.dim(var), -1)
                if op in {"variable", "literal"}:
                    value = self.literal(int(i == var), dim, at)
                else:
                    a, b = item["operands"]
                    da, db = tangent[a], tangent[b]
                    if op in {"+", "-"}:
                        value = self.combine(op, da, db, at)
                    elif op == "*":
                        value = self.combine("+", self.combine("*", da, b, at),
                                             self.combine("*", a, db, at), at)
                    elif op == "/":
                        # d(a/b) = (da - (a/b) db)/b on the same nonzero domain.
                        value = self.combine("/", self.combine("-", da, self.combine("*", i, db, at), at), b, at)
                    else:
                        raise OpenRule("UNKNOWN_TANGENT_RULE", at)
                if self.dim(value) != dim:
                    raise OpenRule("TANGENT_DIMENSION", at)
                tangent.append(value)
            columns.append({"variable": var, "role": self.variables[var],
                            "partials": [tangent[root] for root in roots]})
        return columns
