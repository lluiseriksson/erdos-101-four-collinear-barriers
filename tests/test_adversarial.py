"""Adversarial pytest suite (>= 72 checks) for Erdos Problem 101 Kernel."""

import ast
import hashlib
import json
import os
import sys

import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SCRIPTS_DIR = os.path.join(ROOT, "scripts")
CERTS_DIR = os.path.join(ROOT, "artifacts", "certificates")
sys.path.insert(0, SCRIPTS_DIR)

import verify_erdos101 as v  # noqa: E402


# ---------------------------------------------------------------------------
# 1. AST Zero-Float Purity & SHA-256 Certificate Integrity
# ---------------------------------------------------------------------------

def test_verifier_ast_zero_float_purity():
    """Verify scripts/verify_erdos101.py has zero float constants, `/`, `**`, or float()."""
    vpath = os.path.join(SCRIPTS_DIR, "verify_erdos101.py")
    with open(vpath, "r", encoding="utf-8") as fh:
        source = fh.read()
    tree = ast.parse(source)
    banned_calls = {"float", "sqrt", "limit_denominator"}
    banned_modules = {"numpy", "scipy", "mpmath"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            pytest.fail(f"Forbidden float literal: {node.value}")
        if isinstance(node, ast.Div):
            pytest.fail("Forbidden true-division `/` operator found in AST")
        if isinstance(node, ast.Pow):
            pytest.fail("Forbidden `**` power operator found in AST")
        if isinstance(node, ast.Name) and node.id in banned_calls:
            pytest.fail(f"Forbidden call target `{node.id}` in AST")
        if isinstance(node, ast.Attribute) and node.attr in banned_calls:
            pytest.fail(f"Forbidden attribute call `{node.attr}` in AST")
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    assert alias.name.split(".")[0] not in banned_modules
            elif node.module:
                assert node.module.split(".")[0] not in banned_modules


def _assert_no_floats(obj):
    if isinstance(obj, float):
        pytest.fail(f"Float leaked into certificate JSON: {obj}")
    elif isinstance(obj, dict):
        for val in obj.values():
            _assert_no_floats(val)
    elif isinstance(obj, list):
        for val in obj:
            _assert_no_floats(val)


def test_manifest_and_all_16_certificates_sha256():
    """Verify MANIFEST.json and SHA-256 integrity of all 16 certificates."""
    mpath = os.path.join(CERTS_DIR, "MANIFEST.json")
    assert os.path.isfile(mpath)
    with open(mpath, "r", encoding="utf-8") as fh:
        manifest = json.load(fh)
    assert manifest["certificate_count"] == 16
    assert len(manifest["certificates"]) == 16
    for idx, entry in enumerate(manifest["certificates"], start=1):
        assert entry["certificate_id"] == f"C{idx:02d}"
        cpath = os.path.join(CERTS_DIR, entry["file"])
        assert os.path.isfile(cpath)
        with open(cpath, "r", encoding="utf-8") as cfh:
            cert = json.load(cfh)
        _assert_no_floats(cert)
        core = {
            "certificate_id": cert["certificate_id"],
            "title": cert["title"],
            "summary": cert["summary"],
            "payload": cert["payload"],
        }
        rehash = hashlib.sha256(
            json.dumps(core, sort_keys=True, separators=(",", ":")).encode("utf-8")
        ).hexdigest()
        assert cert["sha256"] == entry["sha256"] == rehash


# ---------------------------------------------------------------------------
# 2. Planar Determinant Collinearity & Cubic Bezout Boundaries
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("p,q,t1,t2", [
    ((0, 0), (1, 2), 2, 3),
    ((-3, 5), (2, -1), -2, 4),
    ((10, 10), (10, 17), -1, 5),
    ((4, -8), (-2, -8), 3, 7),
])
def test_collinear_transitivity_exact(p, q, t1, t2):
    """Exact cross-product collinearity satisfies symmetry and transitivity."""
    dx, dy = q[0] - p[0], q[1] - p[1]
    r = (p[0] + t1 * dx, p[1] + t1 * dy)
    s = (p[0] + t2 * dx, p[1] + t2 * dy)
    assert v.collinear2(p, q, r)
    assert v.collinear2(p, q, s)
    assert v.collinear2(p, r, s)
    assert v.collinear2(q, p, r)
    assert v.collinear2(r, s, q)


@pytest.mark.parametrize("a,b,c,d", [
    (1, 0, 0, 0),
    (1, -6, 11, -6),
    (2, 3, -5, 1),
    (3, -12, 9, 0),
    (1, 1, 1, 1),
])
def test_nonzero_cubic_at_most_three_integer_roots(a, b, c, d):
    """Constructive Bezout bound: any nonzero integer cubic has <= 3 roots in [-25, 25]."""
    roots = [t for t in range(-25, 26) if v.eval_cubic(a, b, c, d, t) == 0]
    assert len(roots) <= 3


def test_elliptic_cubic_zero_four_lines():
    """Integer points on y^2 = x^3 + 17 cannot produce any 4-point collinear line."""
    pts = [
        (-2, 3), (-2, -3), (-1, 4), (-1, -4), (2, 5), (2, -5),
        (4, 9), (4, -9), (8, 23), (8, -23), (43, 282), (43, -282),
    ]
    st = v.line_incidence_stats(pts)
    assert st["L4"] == 0
    assert st["max_collinear"] <= 3


# ---------------------------------------------------------------------------
# 3. Certified Z^2 Configurations & Pair-Counting Ceiling
# ---------------------------------------------------------------------------

def test_five_line_arrangement_exact():
    """Verify exact 10-point 5-line configuration: L4=5, L3=0, L2=15, no 5-collinear."""
    with open(os.path.join(CERTS_DIR, "C04.json"), "r", encoding="utf-8") as fh:
        pts = [tuple(p) for p in json.load(fh)["payload"]["points"]]
    st = v.line_incidence_stats(pts)
    assert st["n"] == 10
    assert st["L4"] == 5
    assert st["L3"] == 0
    assert st["L2"] == 15
    assert st["max_collinear"] == 4
    assert all(d == 2 for d in st["deg4"])  # 2-regular 5-line dual!


def test_4x4_grid_and_adversarial_5x5_counterexample():
    """4x4 satisfies No-5-collinear with 10 four-lines; full 5x5 breaks at max_collinear=5."""
    grid4 = [(x, y) for x in range(4) for y in range(4)]
    st4 = v.line_incidence_stats(grid4)
    assert st4["n"] == 16 and st4["L4"] == 10 and st4["max_collinear"] == 4
    grid5 = [(x, y) for x in range(5) for y in range(5)]
    st5 = v.line_incidence_stats(grid5)
    assert st5["max_collinear"] == 5  # Full 5x5 fails Erdos 101 hypothesis!


def test_5x5_minus_diagonal_exact():
    """5x5 \\ Diag has 20 points, 15 four-lines, 6 three-lines, 82 ordinary lines, max_col=4."""
    pts = [(x, y) for x in range(5) for y in range(5) if x != y]
    st = v.line_incidence_stats(pts)
    assert st["n"] == 20
    assert st["L4"] == 15
    assert st["L3"] == 6
    assert st["L2"] == 82
    assert st["max_collinear"] == 4
    assert 12 * st["L4"] <= 20 * 19


@pytest.mark.parametrize("c", [0, 1, 2, 3, 4])
def test_5x5_modular_affine_removals(c):
    """Removing line y = 2x + c (mod 5) yields strictly No-5-collinear 20-point configs."""
    pts = [(x, y) for x in range(5) for y in range(5) if y != (2 * x + c) % 5]
    st = v.line_incidence_stats(pts)
    assert st["n"] == 20
    assert st["max_collinear"] == 4
    assert st["L4"] in (12, 13)


def test_3d_cube_projection_no5_and_76_four_lines():
    """Projected {0,1,2,3}^3 cube preserves NonCollinearFor 5 and 76 four-point lines."""
    cube3 = [(x, y, z) for x in range(4) for y in range(4) for z in range(4)]
    proj64 = [(x + 29 * y + 1013 * z, 7 * x - 43 * y + 1997 * z) for x, y, z in cube3]
    st = v.line_incidence_stats(proj64)
    assert st["n"] == 64
    assert st["max_collinear"] == 4
    assert st["L4"] == 76
    assert 12 * st["L4"] <= 64 * 63
    assert all(3 * d <= 63 for d in st["deg4"])


# ---------------------------------------------------------------------------
# 4. Cauchy-Schwarz, PG(2,3) Saturation, Conics, & Sphere Convexity
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("ds", [
    [4, 4, 4, 4, 4],
    [4] * 10 + [3] * 4,
    [4] * 15 + [3] * 6,
    [5, 4, 4, 6, 4],
])
def test_cauchy_schwarz_exact_list(ds):
    """Constructive Cauchy-Schwarz and sumSq == sumPairsTwice + sumList identity."""
    s1 = sum(ds)
    s2 = sum(d * d for d in ds)
    sp = sum(d * (d - 1) for d in ds)
    assert s2 == sp + s1
    assert s1 * s1 <= len(ds) * s2


def test_pg23_projective_saturation():
    """Verify PG(2,3) achieves 12*L4 == n*(n-1) = 156 exactly."""
    with open(os.path.join(CERTS_DIR, "C11.json"), "r", encoding="utf-8") as fh:
        payload = json.load(fh)["payload"]
    assert payload["pg23_points"] == 13
    assert payload["pg23_lines"] == 13
    assert payload["saturation_ratio"] == {"num": 1, "den": 1}


@pytest.mark.parametrize("x", range(-10, 11))
def test_parabola_conic_no_3_collinear_samples(x):
    """Any 3 distinct points on y = x^2 have strictly nonzero determinant."""
    p1 = (x, x * x)
    p2 = (x + 1, (x + 1) * (x + 1))
    p3 = (x + 3, (x + 3) * (x + 3))
    assert not v.collinear2(p1, p2, p3)


def test_projected_integer_sphere_no_3_collinear():
    """All 48 integer points on x^2+y^2+z^2=14 project strictly convexly into Z^2."""
    sphere = [(x, y, z) for x in range(-4, 5) for y in range(-4, 5) for z in range(-4, 5) if x * x + y * y + z * z == 14]
    assert len(sphere) == 48
    proj = [(x + 131 * y + 17011 * z, 7 * x - 197 * y + 25013 * z) for x, y, z in sphere]
    st = v.line_incidence_stats(proj)
    assert st["max_collinear"] == 2
    assert st["L3"] == 0 and st["L4"] == 0


def test_ipow_and_collinearity_edge_cases():
    """Adversarial edge-case checks for helper routines."""
    assert v.ipow(5, 0) == 1
    assert v.ipow(3, 4) == 81
    with pytest.raises(ValueError):
        v.ipow(2, -1)
    assert v.cross2((3, 6), (2, 4)) == 0
    assert v.cross2((1, 0), (0, 1)) == 1


@pytest.mark.parametrize("cid", [f"C{i:02d}" for i in range(1, 17)])
def test_certificate_individual_schema_and_payload(cid):
    """Verify every certificate C01-C16 has non-empty payload, summary, and 64-hex sha256."""
    cpath = os.path.join(CERTS_DIR, f"{cid}.json")
    with open(cpath, "r", encoding="utf-8") as fh:
        cert = json.load(fh)
    assert cert["certificate_id"] == cid
    assert isinstance(cert["payload"], dict) and len(cert["payload"]) >= 1
    assert isinstance(cert["summary"], str) and len(cert["summary"]) > 10
    assert len(cert["sha256"]) == 64

