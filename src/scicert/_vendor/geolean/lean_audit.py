"""Shared named-declaration axiom policy for owned kernel replay drivers."""
import re

ALLOWED = frozenset({'propext', 'Classical.choice', 'Quot.sound'})


def axiom_reports(diagnostic, *names):
    """Read each complete compiler diagnostic for the given declaration names."""
    alternatives = '|'.join(map(re.escape, names))
    pattern = (
        r"^(?:[^\r\n]+:\d+:\d+:[ \t]*(?:info:[ \t]*)?)?[ \t]*"
        rf"'(?:{alternatives})' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
        r"[ \t]*\r?$"
    )
    return [
        frozenset(item.strip() for item in match.group(1).split(',') if item.strip())
        if match.group(1) is not None else frozenset()
        for match in re.finditer(pattern, diagnostic, re.MULTILINE)
    ]


def audit_declaration(diagnostic, *names, additional_diagnostics=()):
    """Read every compiler observation of a declaration, including its aliases."""
    reports = set(axiom_reports(diagnostic, *names))
    for stream in additional_diagnostics:
        reports.update(axiom_reports(stream, *names))
    axioms = frozenset().union(*reports)
    return {'printed': bool(reports), 'axioms': sorted(axioms),
            'passed': len(reports) == 1 and axioms <= ALLOWED}


def audit(diagnostic, names):
    return {name: audit_declaration(diagnostic, name) for name in names}
