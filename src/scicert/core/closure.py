from dataclasses import dataclass,field

@dataclass
class Checked:
    statement: dict | None
    assumptions: set = field(default_factory=set)
    trust: set = field(default_factory=set)
    metadata: dict = field(default_factory=dict)
    kernel_checked: bool = False
    # Principal indices of the conclusion, not a union of every proof dependency.
    # Trust and assumptions above remain transitive dependency closures.
    experiment_scopes: set = field(default_factory=set)
    def inherited(self,*others):
        for other in others:self.assumptions.update(other.assumptions);self.trust.update(other.trust)
        return self

def cut(source_assumptions,assumption,replacement_assumptions):
    return (set(source_assumptions)-{assumption})|set(replacement_assumptions)
