"""A constructed inventory and a placeholder file. No original paper is needed."""
import gzip
import hashlib
import json
import sys

import pytest

from scicert.evidence import earth_challenge_math_claim_intake as intake


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def encoded(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":")).encode()


def rows(*records):
    return b"".join(encoded(item) + b"\n" for item in records)


def build(tmp_path, *, reviewed=False, fault=None):
    root, corpus = tmp_path / "geo", tmp_path / "corpus"
    (root / intake.INDEX_NAME).parent.mkdir(parents=True)
    corpus.mkdir()
    paper = b"constructed"
    (corpus / "paper.pdf").write_bytes(paper)
    source = {"source_id": "p1", "paper_pdf_sha256": sha(paper)}
    receipt = {**source, "paper_fulltext_verified": True, "paper_pdf_path": "paper.pdf"}
    if fault == "outside":
        receipt["paper_pdf_path"] = "../outside.pdf"
    missing = dict(receipt, source_id="p2", paper_pdf_path="absent.pdf")
    audit = {"source_id": "p1", "rights_status": "NO_REUSE"}
    lead = {"physical_pdf_page": 2, "physical_page_line": 7, "lead_kind": "formula"}
    originals = {
        "recovery": rows(receipt, missing),
        "provenance": rows(audit, audit) if fault == "duplicate" else rows(audit),
        "leads": rows({**source, "equation_text_leads": [lead]}),
    }
    for label, raw in originals.items():
        name = "equation_leads" if label == "leads" else "pdf_" + label
        (corpus / f"openalex_geoscience_{name}.jsonl").write_bytes(raw)
    key = {"source_id": "p1", "doi_family": "example"}
    route = {**key, "original_pdf_sha256": sha(paper)}
    entry = {
        **key, "format": "geolean-earth-challenge-math-claim-intake/1",
        "original_pdf_sha256": sha(paper),
        "original_pdf_path_in_external_corpus": receipt["paper_pdf_path"],
        "rights_audit_status_for_asset_reuse": "NO_REUSE",
        "mathematical_claim_intake_status": "NOT_GATED_BY_PDF_ASSET_REUSE_RIGHTS",
        "candidate_equation_anchors": [{
            **lead, "equation_label_candidate": None,
            "status": "UNVERIFIED_TEXT_LEAD_REQUIRES_ORIGINAL_PAGE_REVIEW",
        }],
        "paper_claim_source_checked": reviewed,
        "complete_paper_theory_proof_verified": reviewed,
        "full_scicert_certificate_issued": fault == "certificate",
    }
    if reviewed:
        route.update(complete_mathematical_theory_proof_verified=True,
                     complete_theory_evidence={"review_sha256": "a" * 64})
        entry["complete_theory_review_sha256"] = ("b" if fault == "review" else "a") * 64
    if fault == "anchor":
        entry["candidate_equation_anchors"][0]["physical_page_line"] += 1
    if fault == "route":
        route["doi_family"] = "changed"
    if fault == "version":
        route["original_pdf_sha256"] = "b" * 64
    index = gzip.compress(rows(entry))
    (root / intake.ROUTES_NAME).write_bytes(gzip.compress(rows(route)))
    (root / intake.INDEX_NAME).write_bytes(index)
    summary = {
        "format": "geolean-earth-challenge-math-claim-intake-summary/1",
        "verified_fulltext_receipts": 2,
        "intact_original_pdf_sources_indexed": 1,
        "missing_original_pdf_payload_source_ids": ["p2"],
        "candidate_equation_anchors_unverified": 1,
        "rights_audit_status_for_asset_reuse_counts": {"NO_REUSE": 1},
        "source_route_math_projection_sha256": sha(encoded([key])),
        "source_recovery_sha256": sha(originals["recovery"]),
        "source_rights_audit_sha256": sha(originals["provenance"]),
        "source_equation_leads_sha256": sha(originals["leads"]),
        "index_gzip_sha256": sha(index),
        "source_prose_or_figure_bytes_reproduced": False,
        "complete_paper_theory_proofs_verified": int(reviewed),
        "full_scicert_certificates_issued": 0,
    }
    if fault == "boolean_count":
        summary["intact_original_pdf_sources_indexed"] = True
    if fault == "float_count":
        summary["rights_audit_status_for_asset_reuse_counts"]["NO_REUSE"] = 1.0
    (root / intake.SUMMARY_NAME).write_bytes(encoded(summary))
    return root, corpus


@pytest.mark.parametrize("reviewed", [False, True])
def test_metadata_never_confers_approval(tmp_path, reviewed, monkeypatch, capsys):
    root, corpus = build(tmp_path, reviewed=reviewed)
    result = intake.inspect(root, corpus)
    assert result["candidate_source_records"] == result["candidate_equation_anchors"] == 1
    assert result["missing_original_pdf_payload_source_ids"] == ["p2"]
    assert result["asset_reuse_rights_status_counts"] == {"NO_REUSE": 1}
    assert result["admission_status"] == "UNVERIFIED_MATH_CANDIDATES_ONLY"
    assert result["complete_paper_theory_proofs_verified"] == 0
    assert result["full_scicert_certificates_issued"] == 0
    assert result.get("external_theory_reviews_reported", 0) == int(reviewed)
    monkeypatch.setattr(sys, "argv", ["intake", "--geolean-root", str(root), "--corpus-root", str(corpus)])
    intake.main()
    assert json.loads(capsys.readouterr().out) == result


@pytest.mark.parametrize("fault", [
    "duplicate", "outside", "certificate", "anchor", "review", "route", "version",
    "boolean_count", "float_count",
])
def test_inconsistent_records_fail_even_with_recomputed_file_hashes(tmp_path, fault):
    roots = build(tmp_path, reviewed=fault == "review", fault=fault)
    with pytest.raises(ValueError):
        intake.inspect(*roots)


def test_duplicate_fields_are_not_silently_overwritten():
    with pytest.raises(ValueError, match="Duplicate math-intake field"):
        intake.jsonlines_gzip(gzip.compress(b'{"source_id":"a","source_id":"b"}'))


def test_missing_inventory_changed_and_tampered_index(tmp_path):
    root, corpus = build(tmp_path)
    (corpus / "absent.pdf").touch()
    with pytest.raises(ValueError, match="availability"):
        intake.inspect(root, corpus)
    (root / intake.INDEX_NAME).write_bytes(b"changed")
    with pytest.raises(ValueError, match="inventory changed"):
        intake.inspect(root, corpus)
