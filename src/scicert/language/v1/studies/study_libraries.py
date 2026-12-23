"""Installed pure source modules selected by exact, versioned study imports."""

from ..library_sources import installed, is_packaged, known_installed_original


def study_dependencies(source):
    """Supply an imported study and its exact installed closure to a launcher.

    Snapshot once before authenticating a campaign. Keep using those bytes
    even if package files subsequently change. Each signer pins the study
    and, for importing studies, the sorted library digests separately.
    """
    from ..parser import parse
    from .evidence_program import libraries

    return (source, *libraries(parse(source), ()))


def inspection(source, dependencies):
    """Select an installed closure only for an explicitly staged root.

    Lowering checks ordinary prefixes without a study declaration. Never
    recurse through the enclosing declaration or open observations.
    """
    if type(source) is not bytes or b"study" not in source:
        return dependencies, None
    from ..parser import parse
    from .stage_inspection import inspect_stages

    return inspect_stages(parse(source), dependencies)
