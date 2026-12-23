"""Native horizontal Cartesian change of support with a shared affine motion on each axis."""
from collections.abc import Mapping
from fractions import Fraction
from pathlib import Path
import re

from scicert.core.budget import Budget, Limits
from scicert.core.codec import decode, raw_digest
from scicert.core.errors import require
from scicert.core.owned_kernel import check_owned_source
from scicert.evidence.vector_observations import LIMITS as GRID_LIMITS
from scicert.numerics import moving_grid_transfer as transfer
from scicert.numerics.rational import format_q
from .parser import DEFAULT_LIMITS, parse
from .physical_field_native import WIRE
from .scientific import bind_source


GEOMETRY = "SciCert.Geometry.MovingGrid"
MODULE = GEOMETRY + "Source"
METHODS = ["SciCert.Wire.Grammar.decoder_sound","SciCert.Wire.Fields.decodeBytes_sound",
           *[GEOMETRY+"."+n for n in ("width_affine","meanJac_integral","swept_overlap",
                                      "intensive_conservation","extensive_conservation","Geometry.integrals_eq_areas")],
           GEOMETRY+".Source.original_integrals"]
INPUTS = ["SciCertGrid.originals_determine_transfer","SciCertGrid.overlap_from_original_edges","SciCertGrid.integrated_overlaps"]
ROLES = ("source_grid","destination_grid","field","candidate")


def _text(s):
    if re.fullmatch(r"[A-Za-z0-9_:./-]+", s):
        return '"' + s + '"'
    # Preserve unrestricted scientific cell labels without interpolating their
    # spelling as Lean code. The wire and language parsers bound their lengths.
    chars = ",".join(f"Char.ofNat {ord(char)}" for char in s)
    return f"(String.ofList [{chars}])"


def _rat(text):
    q = Fraction(text)
    return f"(({q.numerator}:ℚ)/{q.denominator})"


def _raw(data):
    return "[" + ",".join(map(str,data)) + "]"


def _arguments(raw, name):
    ast = parse(raw)
    declarations = ast.declarations
    require(1 <= len(declarations) <= 2 and declarations[-1].kind == "scientific" and
            declarations[-1]["name"] == name, "NATIVE_GRID_SOURCE")
    members = declarations[-1]["members"]
    require(len(members) == 1 and members[0]["name"] == "definition", "NATIVE_GRID_SOURCE")
    args = members[0]["value"]["arguments"]
    # Span slices retain the exact argument bytes, including signed exponents
    # and quoted rationals. Lean decodes their meaning from each slice again.
    values = [(a["name"],raw[a["value"].span.start:a["value"].span.end]) for a in args]
    prefix = f'language "1.0"; module {ast.name} version "{ast.version}";\n'
    has_result = len(declarations)==2
    if has_result:
        prefix += "let result = 0;\n"
    prefix += "inference "+name+" { definition = moving_grid_transfer("
    require(raw == prefix.encode() + b", ".join(k.encode()+b"="+v for k,v in values) + b"); }",
            "NATIVE_GRID_CANONICAL_SOURCE")
    return ast.name, ast.version, has_result, values


def _axis(rows):
    require(len(rows)==2, "NATIVE_GRID_TWO_SNAPSHOTS")
    a,b = [list(map(Fraction,r)) for r in rows]
    scale = (b[-1]-b[0])/(a[-1]-a[0])
    shift = b[0]-scale*a[0]
    require(scale>0 and b == [scale*x+shift for x in a], "NATIVE_GRID_COMMON_AFFINE_MOTION")
    return scale,shift


def render_moving_grid_proof(source,request,*,adopted_digest,attachments,binding):
    """Build the per-input theorem. All six original byte strings are kernel inputs."""
    require(type(source) is bytes and 0<len(source)<=DEFAULT_LIMITS.max_source_bytes and type(request) is bytes and
            0<len(request)<=GRID_LIMITS.bytes and raw_digest(request)==adopted_digest,"NATIVE_GRID_REQUEST_PIN")
    admitted=bind_source(source).binding(binding)
    require(admitted.category=="inference" and admitted.profile=="moving_grid_transfer","NATIVE_GRID_SOURCE")
    q=decode(request, GRID_LIMITS)
    require(type(q) is dict and q.get("format")==transfer.REQUEST, "NATIVE_GRID_REQUEST")
    require(isinstance(attachments,Mapping),"NATIVE_GRID_ORIGINAL")
    material={}
    for role in ROLES:
        key=q.get(role)
        require(type(key) is str and key in attachments,"NATIVE_GRID_ORIGINAL")
        data=attachments[key]
        require(type(data) is bytes and 0<len(data)<=GRID_LIMITS.bytes and raw_digest(data)==key,"NATIVE_GRID_ORIGINAL")
        material[role]=data
    host=admitted.verify(attachments={raw_digest(b):b for b in material.values()},request=request)["moving_grid_transfer"]
    require(host["reconstruction"]=="piecewise-constant-on-moving-cells","NATIVE_GRID_RECONSTRUCTION")
    name,version,has_result,args=_arguments(source,binding)
    s,d = (decode(material[k], GRID_LIMITS) for k in ("source_grid","destination_grid"))
    for axis in ("x_edges","y_edges"):
        require(_axis(s[axis]) == _axis(d[axis]), "NATIVE_GRID_COMMON_AFFINE_MOTION")
    duration=Fraction(q["window"][1])-Fraction(q["window"][0])
    donor=[n for row in s["cells"] for n in row]
    dest=[n for row in d["cells"] for n in row]
    weights={(r["source"],r["destination"]):Fraction(r["area_time"])/duration for r in host["overlap_weights"]}
    mapped="["+",".join(f"({_text(n)},{_rat(host['destination'][n]['mapped_value'])})" for n in dest)+"]"
    named_weights=[{"source":a,"destination":b,"mean_area_m2":format_q(weights.get((a,b),Fraction(0)))}
                   for a in donor for b in dest]
    overlaps="["+",".join(_rat(row["mean_area_m2"]) for row in named_weights)+"]"
    orig=",".join(_raw(b) for b in (source,request,*material.values()))
    arguments="["+",".join(f"({_text(k)},{_raw(v)})" for k,v in args)+"]"
    value=f"⟨{mapped},{_rat(host['mapped_time_mean_inventory'])},{overlaps}⟩"
    proof=f"""import {MODULE}
set_option maxRecDepth 40000
set_option maxHeartbeats 6000000
namespace SciCertGrid
open SciCert.Geometry.MovingGrid SciCert.Geometry.MovingGrid.Source
def originals : Originals := ⟨{orig}⟩
def result : Results := {value}
def interpreted : Option Results :=
    evaluate {_text(name)} {_text(version)} {_text(binding)} {str(has_result).lower()} {arguments} originals
theorem originals_determine_transfer : interpreted = some result := by
  apply of_decide_eq_true
  first
  | decide +kernel
  | have mismatch : decide (interpreted = some result) = false := by decide +kernel
    fail "kernel proved the declaration, submitted transfer, or inventory disagrees with the originals"
theorem overlap_from_original_edges : (originalGeometry originals).map Geometry.areas = some result.overlaps := by
  apply of_decide_eq_true
  first
  | decide +kernel
  | have mismatch : decide ((originalGeometry originals).map Geometry.areas = some result.overlaps) = false := by decide +kernel
    fail "kernel proved the proposed overlaps disagree with the original edges"
theorem integrated_overlaps : (originalGeometry originals).map Geometry.integrals =
    some (result.overlaps.map (fun (q : ℚ) => (q:ℝ))) := original_integrals overlap_from_original_edges
#print axioms originals_determine_transfer
#print axioms overlap_from_original_edges
#print axioms integrated_overlaps
end SciCertGrid
"""
    return proof,{**host,"mean_overlap_areas":named_weights,"window":q["window"]}


def certify_moving_grid_transfer(source: bytes, request: bytes, *, adopted_digest, attachments, binding,
                                 installation, proof_path, budget=None):
    """Prove all receiving values and total time-mean inventory for the original registered inputs."""
    proof,host=render_moving_grid_proof(source,request,adopted_digest=adopted_digest,
                                       attachments=attachments,binding=binding)
    from scicert.packages import catalog, scientific_methods
    native=check_owned_source(installation,[*WIRE,GEOMETRY,MODULE],METHODS,INPUTS,proof,proof_path,
                              budget or Budget(Limits(seconds=installation.timeout)),
                              helpers=[Path(__file__),Path(transfer.__file__),Path(scientific_methods.__file__),Path(catalog.__file__)])
    return {"format":"scicert-native-moving-grid-transfer/1","kernel_checked":True,
            "scope":"exact piecewise-constant field on rectangular cells under one common time-affine axis map per direction",
            "source_sha256":raw_digest(source),"adopted_request_sha256":adopted_digest,"binding":binding,
            "originals":host["originals"],"representation":host["representation"],"quantity":host["quantity"],
            "target":host["target"],"window_s":host["window"],"value_unit":host["unit"],
            "mean_overlap_areas":host["mean_overlap_areas"],"mapped_values":{n:r["mapped_value"] for n,r in host["destination"].items()},
            "time_mean_inventory":host["mapped_time_mean_inventory"],"inventory_unit":host["inventory_unit"],
            "all_destination_values_exact":True,"time_mean_inventory_conserved":True,
            "digest_computation":"host SHA-256","empirical_qualification_established":False,
            "physical_evolution_established":False,"native":native}
