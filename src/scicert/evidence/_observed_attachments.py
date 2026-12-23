"""Track the original bytes requested by a scoped semantic evaluator."""

from collections import UserDict


class ObservedAttachments(UserDict[str, bytes]):
    def __init__(self, attachments: dict[str, bytes], opened: set[str]):
        super().__init__(attachments)
        self.opened = opened

    def __getitem__(self, digest: str) -> bytes:
        raw = super().__getitem__(digest)
        self.opened.add(digest)
        return raw
