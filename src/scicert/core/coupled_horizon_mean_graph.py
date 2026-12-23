"""Portable native graphs for an original coupled state's registered time mean."""
from .errors import require

PROFILE = "coupled-horizon-mean/v1"
CLAIM = "scicert-native-coupled-horizon-mean-claim/1"


def replay(node, source, claim, attachments, installation, budget):
    from ..language.v1.answer_reference_profiles import HORIZON_MEAN
    from . import coupled_fitted_graph

    require(node["profile"] == PROFILE, "NATIVE_GRAPH_COUPLED_MEAN_PROFILE")
    return coupled_fitted_graph.replay(node, source, claim, attachments, installation, budget,
                                       operator=HORIZON_MEAN, claim_format=CLAIM, prefix="NATIVE_GRAPH_COUPLED_MEAN")
