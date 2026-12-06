"""ZERO-TRUST Standalone Verifier for Purely Homogeneous Degree-2 Exact Certificates
proving the universal scale-invariant Petersen CAT(0) inequality:

  For EVERY 10-point pseudometric P on V(Petersen) = C(5,2) with E_0 = min_{m in [5]} E_m
  satisfying the 12 induced-2K2 Ptolemy (or Berg-Nikolaev) inequalities in E_1..E_4:

      sum_{e in E} P_e  <=  24 * (x^(1))^T P x^(1)

  where x^(1) = (1/8) 1_{S_0} + (1/12) 1_{S_0_bar} in Delta_10!

Corollary (conditional on Anand arXiv:2611.36285v1 §2.2 Lemma 2.1 & Eq. (7),
Zhou arXiv:2610.34273 Lemma 5.1 [Anand Thm 2.2], OpenAI Nov 24, 2026 curvature theorem
`build/curvature.tex` commit 3344da5 [Anand Thm 2.3], and the (4, 6) flattening lower bound 12):
  log_n R~(GT_n(Petersen)) = 12  (closing the [12, 49/4] gap of arXiv:2611.36285v1 §6.3).
Run with standard Python (do NOT pass -O, as verification uses assertions).
"""
import itertools
import json
from fractions import Fraction
from pathlib import Path

VERTS = list(itertools.combinations(range(5), 2))
V2I = {v: i for i, v in enumerate(VERTS)}
N = 10
PAIRS = [(i, j) for i in range(N) for j in range(i + 1, N)]
P2I = {}
for idx, (i, j) in enumerate(PAIRS):
    P2I[(i, j)] = idx
    P2I[(j, i)] = idx
EDGES = [idx for idx, (i, j) in enumerate(PAIRS) if set(VERTS[i]).isdisjoint(VERTS[j])]
E_GROUPS = [[] for _ in range(5)]
for idx in EDGES:
    i, j = PAIRS[idx]
    m = next(iter(set(range(5)) - set(VERTS[i]) - set(VERTS[j])))
    E_GROUPS[m].append(idx)

# Independently construct exact allowed homogeneous degree-1 linear forms in Z^45
ALLOWED_LIN = {}
for m in range(1, 5):
    v = [0] * 45
    for idx in E_GROUPS[m]: v[idx] = 1
    for idx in E_GROUPS[0]: v[idx] = -1
    ALLOWED_LIN[tuple(v)] = f"sbE_{m}"
for idx in range(45):
    v = [0] * 45
    v[idx] = 1
    ALLOWED_LIN[tuple(v)] = f"nonneg_{idx}"
for i, j, k in itertools.combinations(range(N), 3):
    for (u1, u2, u3) in [(i, j, k), (i, k, j), (j, i, k)]:
        v = [0] * 45
        v[P2I[(u1, u2)]] = 1
        v[P2I[(u2, u3)]] = 1
        v[P2I[(u1, u3)]] = -1
        ALLOWED_LIN[tuple(v)] = f"tri({u1},{u2},{u3})"

# S_4 perms fixing 0
S4_PERMS = []
for p4 in itertools.permutations([1, 2, 3, 4]):
    perm = (0,) + p4
    v_map = [V2I[tuple(sorted((perm[v[0]], perm[v[1]])))] for v in VERTS]
    S4_PERMS.append([P2I[(v_map[i], v_map[j])] for (i, j) in PAIRS])

# Independently verify gap vector G(p) = 288 * x1^T P x1 - 12 * sum_{e in E} p_e
x1 = [Fraction(1, 8) if 0 in v else Fraction(1, 12) for v in VERTS]
assert sum(x1) == Fraction(1)
EXPECTED_Q1 = [int(288 * 2 * x1[i] * x1[j]) for (i, j) in PAIRS]
EXPECTED_GAP = [EXPECTED_Q1[idx] - (12 if idx in set(EDGES) else 0) for idx in range(45)]
EXPECTED_SUMALL = [1] * 45


def check_quad4(indices, coeffs):
    p1a, p1b, p2a, p2b, p3a, p3b = indices
    e1a, e1b = set(PAIRS[p1a]), set(PAIRS[p1b])
    e2a, e2b = set(PAIRS[p2a]), set(PAIRS[p2b])
    e3a, e3b = set(PAIRS[p3a]), set(PAIRS[p3b])
    assert e1a.isdisjoint(e1b)
    V4 = e1a | e1b
    assert len(V4) == 4
    assert e2a.isdisjoint(e2b) and (e2a | e2b) == V4
    assert e3a.isdisjoint(e3b) and (e3a | e3b) == V4
    assert len({frozenset(e1a), frozenset(e1b), frozenset(e2a), frozenset(e2b), frozenset(e3a), frozenset(e3b)}) == 6
    cs = tuple(coeffs)
    if cs in ((0, 0, 0, -1, 1, 1), (0, 0, 0, 1, -1, 1), (0, 0, 0, 1, 1, -1)):
        return "Ptolemy"
    valid_bn = {
        (0, -1, 1, 1, 0, 0), (0, 1, -1, 1, 0, 0),
        (-1, 0, 1, 0, 1, 0), (1, 0, -1, 0, 1, 0),
        (-1, 1, 0, 0, 0, 1), (1, -1, 0, 0, 0, 1),
    }
    if cs in valid_bn:
        return "Berg-Nikolaev"
    raise ValueError(f"Invalid quad4 coeffs: {cs}")


def verify_homog(path):
    with open(path, "r") as f:
        data = json.load(f)

    mvec = data["multiplier_vec"]
    gvec = data["gap_vec"]
    assert gvec == EXPECTED_GAP, "gap_vec mismatch!"
    assert mvec in (EXPECTED_Q1, EXPECTED_SUMALL), "Unexpected multiplier_vec!"
    assert all(x > 0 for x in mvec), "Multiplier must be strictly positive on every nonzero pseudometric!"

    H_lhs = [[Fraction(mvec[i] * gvec[j] + gvec[i] * mvec[j], 2) for j in range(45)] for i in range(45)]
    H_rhs = [[Fraction(0) for _ in range(45)] for _ in range(45)]
    inv24 = Fraction(1, 24)
    counts = {}

    for t in data["terms"]:
        w = Fraction(t["weight"][0], t["weight"][1])
        assert w > 0
        Q = [[Fraction(0) for _ in range(45)] for _ in range(45)]
        if t["kind"] == "prod":
            va = tuple(t["payload"]["a"])
            vb = tuple(t["payload"]["b"])
            assert va in ALLOWED_LIN and vb in ALLOWED_LIN
            ta = ALLOWED_LIN[va].split("_")[0].split("(")[0]
            tb = ALLOWED_LIN[vb].split("_")[0].split("(")[0]
            k = "*".join(sorted([ta, tb]))
            counts[k] = counts.get(k, 0) + 1
            for i, xi in enumerate(va):
                if xi == 0: continue
                for j, yj in enumerate(vb):
                    if yj == 0: continue
                    val = Fraction(xi * yj, 2)
                    Q[i][j] += val; Q[j][i] += val
        elif t["kind"] == "quad4":
            qtype = check_quad4(t["payload"]["indices"], t["payload"]["coeffs"])
            counts[qtype] = counts.get(qtype, 0) + 1
            p1a, p1b, p2a, p2b, p3a, p3b = t["payload"]["indices"]
            cS1, cS2, cS3, cP1, cP2, cP3 = [Fraction(c) for c in t["payload"]["coeffs"]]
            Q[p1a][p1a] += cS1; Q[p1b][p1b] += cS1
            Q[p2a][p2a] += cS2; Q[p2b][p2b] += cS2
            Q[p3a][p3a] += cS3; Q[p3b][p3b] += cS3
            Q[p1a][p1b] += cP1; Q[p1b][p1a] += cP1
            Q[p2a][p2b] += cP2; Q[p2b][p2a] += cP2
            Q[p3a][p3b] += cP3; Q[p3b][p3a] += cP3
        else:
            raise ValueError(t["kind"])

        nz = [(i, j, Q[i][j]) for i in range(45) for j in range(45) if Q[i][j] != 0]
        for pm in S4_PERMS:
            for i, j, val in nz:
                H_rhs[pm[i]][pm[j]] += w * val * inv24

    for i in range(45):
        for j in range(45):
            assert H_rhs[i][j] == H_lhs[i][j], f"Mismatch at ({i},{j}): {H_rhs[i][j]} != {H_lhs[i][j]}"

    print(f"[PASS 2025/2025 EXACT] {path.split('/')[-1]:45s} | terms={len(data['terms']):2d} | lcm_den={data['lcm_denominator']:5d} | {counts}")


if __name__ == "__main__":
    base_dir = Path(__file__).resolve().parent
    for fname in [
        "exact_homog_sum_All_ptolemy_m14only.json",
        "exact_homog_288_x1Px1_ptolemy_m14only.json",
        "exact_homog_288_x1Px1_bn_m14only.json",
        "exact_homog_sum_All_bn_all15.json",
    ]:
        verify_homog(str(base_dir / fname))
    print("\nALL 4 HOMOGENEOUS CERTIFICATES PASSED ZERO-TRUST 2025/2025 EXACT SYMBOLIC VERIFICATION!")
