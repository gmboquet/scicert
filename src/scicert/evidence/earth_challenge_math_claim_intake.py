"""Read GeoLean's math-only Earth Challenge queue without certifying claims.

The paper's mathematical method can be triaged independently of permission to
redistribute its prose, figures, data, or author code. GeoLean review
identifiers are cross-checked as metadata only. This reader
never admits a proof, opens a PDF or issues a certificate.
"""

import argparse
import collections
import gzip
import hashlib
import json
import re
from pathlib import Path

INDEX_NAME = 'provenance/earth-challenge/math_claim_intake.jsonl.gz'
SUMMARY_NAME = 'provenance/earth-challenge/math_claim_intake_summary.json'
ROUTES_NAME = 'provenance/earth-challenge/paper_routes.jsonl.gz'
INDEX_FORMAT = 'geolean-earth-challenge-math-claim-intake/1'
_FIELDS = {
    'format', 'source_id', 'doi_family', 'original_pdf_sha256',
    'original_pdf_path_in_external_corpus', 'rights_audit_status_for_asset_reuse',
    'mathematical_claim_intake_status', 'candidate_equation_anchors',
    'paper_claim_source_checked',
    'complete_paper_theory_proof_verified', 'full_scicert_certificate_issued',
}
_ANCHOR_FIELDS = {
    'physical_pdf_page', 'physical_page_line', 'equation_label_candidate',
    'lead_kind', 'status',
}
_ROUTE_KEYS = ('source_id', 'doi_family')


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def _unique(pairs):
    result = dict(pairs)
    if len(result) != len(pairs):
        raise ValueError('Duplicate math-intake field')
    return result


def _rows(raw):
    return [json.loads(line, object_pairs_hook=_unique) for line in raw.splitlines()]


def jsonlines_gzip(raw):
    return _rows(gzip.decompress(raw))


def _by_id(rows, name):
    result = {}
    for row in rows:
        source_id = row.get('source_id') if isinstance(row, dict) else None
        if type(source_id) not in (str, int) or source_id == '':
            raise ValueError(f'Invalid {name} source ID')
        if source_id in result:
            raise ValueError(f'Duplicate {name} source ID')
        result[source_id] = row
    return result


def _present(root, path):
    if not isinstance(path, str) or not path:
        raise ValueError('Invalid PDF path')
    target = (root / path).resolve()
    if not target.is_relative_to(root):
        raise ValueError('PDF path outside corpus')
    return target.is_file()


def _review_recorded(item, route):
    # Older route records omit both completion fields. A newer record must
    # bind the same review identifier on the route and the candidate.
    recorded = route.get('complete_mathematical_theory_proof_verified', False)
    evidence = route.get('complete_theory_evidence')
    if (type(recorded) is not bool or recorded != bool(evidence)
            or item.get('paper_claim_source_checked') is not recorded
            or item.get('complete_paper_theory_proof_verified') is not recorded):
        raise ValueError('Inconsistent external theory review')
    if recorded:
        review = evidence.get('review_sha256') if isinstance(evidence, dict) else None
        if (not isinstance(review, str) or not re.fullmatch(r'(?:sha256:)?[a-f0-9]{64}', review)
                or item.get('complete_theory_review_sha256') != review):
            raise ValueError('Mismatched external theory review identity')
    return recorded


def inspect(geolean_root, corpus_root):
    """Reconcile the GeoLean queue and corpus inventories without reading paper content."""
    try:
        return _inspect(Path(geolean_root), Path(corpus_root).resolve())
    except (KeyError, TypeError, AttributeError) as exc:
        raise ValueError('Malformed math intake or source inventory') from exc


def _inspect(geolean_root, corpus_root):
    index_raw = (geolean_root / INDEX_NAME).read_bytes()
    summary = json.loads((geolean_root / SUMMARY_NAME).read_bytes(), object_pairs_hook=_unique)
    route_raw = (geolean_root / ROUTES_NAME).read_bytes()
    recovery_raw = (corpus_root / 'openalex_geoscience_pdf_recovery.jsonl').read_bytes()
    rights_raw = (corpus_root / 'openalex_geoscience_pdf_provenance.jsonl').read_bytes()
    equation_raw = (corpus_root / 'openalex_geoscience_equation_leads.jsonl').read_bytes()
    expected = {
        'index_gzip_sha256': digest(index_raw),
        'source_recovery_sha256': digest(recovery_raw),
        'source_rights_audit_sha256': digest(rights_raw),
        'source_equation_leads_sha256': digest(equation_raw),
    }
    if any(summary.get(key) != value for key, value in expected.items()):
        raise ValueError('GeoLean math intake or source inventory changed')
    if (summary.get('format') != 'geolean-earth-challenge-math-claim-intake-summary/1' or
            summary.get('source_prose_or_figure_bytes_reproduced') is not False or
            type(summary.get('complete_paper_theory_proofs_verified')) is not int or
            type(summary.get('full_scicert_certificates_issued')) is not int or
            summary.get('full_scicert_certificates_issued') != 0):
        raise ValueError('Math-only intake has invalid authority scope')
    # Reject booleans and rounded floats even where Python compares them
    # equal to a count, including counts per rights category.
    counts = summary['rights_audit_status_for_asset_reuse_counts']
    if (not isinstance(counts, dict)
            or any(type(n) is not int or n < 0 for n in counts.values())
            or any(type(summary[key]) is not int for key in (
                'verified_fulltext_receipts', 'intact_original_pdf_sources_indexed',
                'candidate_equation_anchors_unverified'))):
        raise ValueError('Invalid math-intake counts')
    routes = _by_id(jsonlines_gzip(route_raw), 'route')
    recovery = _by_id(_rows(recovery_raw), 'recovery')
    rights = _by_id(_rows(rights_raw), 'rights')
    equation_leads = _by_id(_rows(equation_raw), 'equation')
    records = _by_id(jsonlines_gzip(index_raw), 'math-intake')
    verified_receipts = {source_id for source_id, item in recovery.items()
                         if item.get('paper_fulltext_verified') is True}
    missing = sorted(source_id for source_id in verified_receipts
                     if not _present(corpus_root, recovery[source_id]['paper_pdf_path']))
    if (summary.get('verified_fulltext_receipts') != len(verified_receipts) or
            summary.get('missing_original_pdf_payload_source_ids') != missing):
        raise ValueError('Original-PDF payload availability changed')
    if set(records) != verified_receipts - set(missing):
        raise ValueError('Math intake omitted a verified source PDF')
    projection = [{key: routes[identifier][key] for key in _ROUTE_KEYS}
                  for identifier in sorted(records)]
    projection_hash = digest(json.dumps(projection, ensure_ascii=False,
                                        sort_keys=True, separators=(',', ':')).encode())
    if summary.get('source_route_math_projection_sha256') != projection_hash:
        raise ValueError('GeoLean source route mathematical projection changed')
    count = collections.Counter()
    anchors = 0
    reported = 0
    for source_id, item in records.items():
        source = recovery.get(source_id)
        audit = rights.get(source_id)
        route = routes.get(source_id)
        equation = equation_leads.get(source_id)
        reviewed = _review_recorded(item, route)
        reported += reviewed
        fields = _FIELDS | {'complete_theory_review_sha256'} if reviewed else _FIELDS
        if (set(item) != fields or item['format'] != INDEX_FORMAT or
                item['mathematical_claim_intake_status'] !=
                    'NOT_GATED_BY_PDF_ASSET_REUSE_RIGHTS' or
                item['full_scicert_certificate_issued'] is not False or
                not source or source.get('paper_fulltext_verified') is not True or
                not audit or not route or not equation or
                not re.fullmatch(r'(?:sha256:)?[a-f0-9]{64}', source['paper_pdf_sha256']) or
                item['original_pdf_sha256'] != source['paper_pdf_sha256'] or
                equation['paper_pdf_sha256'] != source['paper_pdf_sha256'] or
                item['original_pdf_path_in_external_corpus'] != source['paper_pdf_path'] or
                item['rights_audit_status_for_asset_reuse'] != audit['rights_status'] or
                item['doi_family'] != route['doi_family']):
            raise ValueError(f'{source_id}: source, version, or authority scope mismatch')
        if route['original_pdf_sha256'] not in (None, source['paper_pdf_sha256']):
            raise ValueError(f'{source_id}: route points to a different paper PDF')
        for anchor in item['candidate_equation_anchors']:
            if (set(anchor) != _ANCHOR_FIELDS or
                    type(anchor['physical_pdf_page']) is not int or
                    anchor['physical_pdf_page'] < 1 or
                    type(anchor['physical_page_line']) is not int or
                    anchor['physical_page_line'] < 1 or
                    anchor['status'] !=
                        'UNVERIFIED_TEXT_LEAD_REQUIRES_ORIGINAL_PAGE_REVIEW'):
                raise ValueError(f'{source_id}: malformed candidate equation anchor')
        expected_anchors = [{
            'physical_pdf_page': lead['physical_pdf_page'],
            'physical_page_line': lead['physical_page_line'],
            'equation_label_candidate': lead.get('extracted_equation_label'),
            'lead_kind': lead['lead_kind'],
            'status': 'UNVERIFIED_TEXT_LEAD_REQUIRES_ORIGINAL_PAGE_REVIEW',
        } for lead in equation['equation_text_leads']]
        if (any(type(lead[key]) is not int for lead in expected_anchors
                for key in ('physical_pdf_page', 'physical_page_line'))
                or item['candidate_equation_anchors'] != expected_anchors):
            raise ValueError(f'{source_id}: candidate equation anchors differ from source index')
        anchors += len(item['candidate_equation_anchors'])
        count[item['rights_audit_status_for_asset_reuse']] += 1
    if (reported != summary['complete_paper_theory_proofs_verified'] or
            len(records) != summary['intact_original_pdf_sources_indexed'] or
            anchors != summary['candidate_equation_anchors_unverified'] or
            dict(sorted(count.items())) !=
                summary['rights_audit_status_for_asset_reuse_counts']):
        raise ValueError('Math-intake summary does not match its rows')
    return {
        'format': 'scicert-earth-challenge-math-claim-triage/1',
        'index_gzip_sha256': digest(index_raw),
        'candidate_source_records': len(records),
        'candidate_equation_anchors': anchors,
        'missing_original_pdf_payload_source_ids': missing,
        'asset_reuse_rights_status_counts': dict(sorted(count.items())),
        **({'external_theory_reviews_reported': reported} if reported else {}),
        'admission_status': 'UNVERIFIED_MATH_CANDIDATES_ONLY',
        'complete_paper_theory_proofs_verified': 0,
        'full_scicert_certificates_issued': 0,
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--geolean-root', type=Path, required=True)
    parser.add_argument('--corpus-root', type=Path, required=True)
    args = parser.parse_args()
    print(json.dumps(inspect(args.geolean_root, args.corpus_root), sort_keys=True))


if __name__ == '__main__':
    main()
