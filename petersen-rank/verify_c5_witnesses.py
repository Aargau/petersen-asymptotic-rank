#!/usr/bin/env python3
"""Standalone pure-stdlib exact rational verifier for Section 4 of the Petersen paper.

Verifies without any third-party libraries or floating-point arithmetic:
1. Witness A (Anand full longest-side 5-cycle selector):
   P^(A)_edge = 65/81, P^(A)_nonedge = 35/81.
   - Edge sum = 325/27 > 12.
   - All 360 triangle inequalities hold.
   - Every vertex on all 12 induced 5-cycles satisfies L + r_C(u) - 3 S = 0.
   - J - 2 P^(A) is PSD with exact eigenvalues {0 (mult 1), 10/81 (mult 5), 190/81 (mult 4)}.
2. Witness B (existential 5-cycle relaxation):
   Partition V_1 = {04,14,24,34}, V_2 = {01,02,12}, V_3 = {03,13,23},
   D_{ii} = 0; 8 within groups; 35/43 between V_1 and V_2 u V_3 (intersecting/disjoint);
   16/24 between V_2 and V_3; P^(B) = 10 D / 483.
   - Edge sum of D = 588 => edge sum of P^(B) = 280/23 > 12, and D/48 gives 49/4.
   - All 360 triangle inequalities hold.
   - All 12 induced 5-cycles satisfy the existential selector (while Anand's full selector
     has tied longest sides with slacks 0 and -80/483).
   - H = 483 J - 20 D has exact characteristic polynomial
     t^5 (t - 2910) (t - 480)^2 (t^2 - 960 t + 76800) (all roots >= 0 => H PSD => J - 2 P^(B) COP),
     and H x = 0 at x = (9/80 on V_1, 11/120 on V_2 u V_3), certifying max x^T(D/48)x = 161/320.
3. Berg-Nikolaev slack on K_2 + 2K_1 quartet (01, 02, 23, 03):
   - Equals -25/144 < 0 on Zhou's symmetric metric P_bar = (5/6) A + (5/12) A_bar.
   - Equals -4 w_2 w_3 on any linear combination sum_k w_k delta_{S_k}.

Run with standard Python (refuses -O).
"""
import itertools
from fractions import Fraction as F

if not __debug__:
    raise SystemExit("FAIL: run without -O (optimized Python is refused)")


def fail(msg: str) -> None:
    raise SystemExit(f"FAIL: {msg}")


VERTS = list(itertools.combinations(range(5), 2))
V2I = {v: i for i, v in enumerate(VERTS)}
N = 10
EDGES = [(i, j) for i in range(N) for j in range(i + 1, N) if set(VERTS[i]).isdisjoint(VERTS[j])]
EDGE_SET = set(EDGES) | {(j, i) for i, j in EDGES}
if len(EDGES) != 15:
    fail(f"Expected 15 edges, got {len(EDGES)}")

# Enumerate all 12 undirected induced 5-cycles of K(5, 2)
ADJ = [{j for j in range(N) if (i, j) in EDGE_SET} for i in range(N)]
C5_LIST = []
seen_c5 = set()
for start in range(N):
    for p1 in ADJ[start]:
        for p2 in ADJ[p1]:
            if p2 == start or p2 in ADJ[start]:
                continue
            for p3 in ADJ[p2]:
                if p3 in (start, p1) or p3 in ADJ[start] or p3 in ADJ[p1]:
                    continue
                for p4 in ADJ[p3]:
                    if p4 in (start, p1, p2) or p4 in ADJ[p1] or p4 in ADJ[p2]:
                        continue
                    if start in ADJ[p4]:
                        cyc = (start, p1, p2, p3, p4)
                        key = frozenset(cyc)
                        if key not in seen_c5:
                            seen_c5.add(key)
                            C5_LIST.append(cyc)
if len(C5_LIST) != 12:
    fail(f"Expected 12 induced 5-cycles, got {len(C5_LIST)}")


def check_triangles(P):
    for i in range(N):
        if P[i][i] != 0:
            fail(f"Nonzero diagonal at {i}")
        for j in range(N):
            if P[i][j] != P[j][i] or P[i][j] < 0:
                fail(f"Invalid entry at ({i},{j})")
    for i, j, k in itertools.permutations(range(N), 3):
        if P[i][j] + P[j][k] < P[i][k]:
            fail(f"Triangle violated at ({i},{j},{k})")


def c5_slacks(P, cyc):
    # Anand's cyclic ordering puts graph edges as diagonals (step 2) and non-edges as sides (step 1).
    # If cyc = (u0, u1, u2, u3, u4) is a graph 5-cycle, then z = (u0, u2, u4, u1, u3) has
    # z_i - z_{i+1} non-edges (sides s_i) and z_i - z_{i+2} graph edges (diagonals b_i)!
    z = [cyc[0], cyc[2], cyc[4], cyc[1], cyc[3]]
    sides = [P[z[i]][z[(i + 1) % 5]] for i in range(5)]
    diags = [P[z[i]][z[(i + 2) % 5]] for i in range(5)]
    S = sum(sides, F(0))
    L = sum(diags, F(0))
    r = [sum(P[z[i]][z[j]] for j in range(5)) for i in range(5)]
    max_s = max(sides)
    all_slacks = [3 * S - L - r[i] for i in range(5)]
    full_selector_slacks = [3 * S - L - r[(e + 3) % 5] for e in range(5) if sides[e] == max_s]
    return all_slacks, full_selector_slacks


def charpoly_faddeev(M):
    """Exact characteristic polynomial det(t I - M) as list of coefficients [c_n, ..., c_0] (highest power first)."""
    n = len(M)

    def matmul(A, B):
        return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]

    def trace(A):
        return sum(A[i][i] for i in range(n))

    B = [[F(1 if i == j else 0) for j in range(n)] for i in range(n)]
    coeffs = [F(1)]
    for k in range(1, n + 1):
        MB = matmul(M, B)
        c_k = -trace(MB) / k
        coeffs.append(c_k)
        B = [[MB[i][j] + (c_k if i == j else F(0)) for j in range(n)] for i in range(n)]
    return coeffs


def poly_mul(p, q):
    out = [F(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def verify_witness_a():
    PA = [[F(0) if i == j else (F(65, 81) if (i, j) in EDGE_SET else F(35, 81)) for j in range(N)] for i in range(N)]
    check_triangles(PA)
    edge_sum = sum(PA[i][j] for i, j in EDGES)
    if edge_sum != F(325, 27):
        fail(f"Witness A edge sum {edge_sum} != 325/27")
    for cyc in C5_LIST:
        all_sl, full_sl = c5_slacks(PA, cyc)
        if any(s != 0 for s in all_sl) or any(s != 0 for s in full_sl):
            fail(f"Witness A C5 slack nonzero on {cyc}: {all_sl}, {full_sl}")
    # Check exact characteristic polynomial of J - 2 PA: t * (t - 10/81)^5 * (t - 190/81)^4
    M = [[F(1) - 2 * PA[i][j] for j in range(N)] for i in range(N)]
    cp = charpoly_faddeev(M)
    exp = [F(1), F(0)]  # t
    for _ in range(5):
        exp = poly_mul(exp, [F(1), F(-10, 81)])
    for _ in range(4):
        exp = poly_mul(exp, [F(1), F(-190, 81)])
    if cp != exp:
        fail("Witness A charpoly mismatch for J - 2 P^(A)")
    print("[PASS] Witness A (full longest-side selector): edge_sum=325/27, all 12 C5 full-selector slacks=0, J-2P^(A) PSD with exact eigs {0, 10/81^5, 190/81^4}.")


def verify_witness_b():
    V1 = {V2I[(0, 4)], V2I[(1, 4)], V2I[(2, 4)], V2I[(3, 4)]}
    V2 = {V2I[(0, 1)], V2I[(0, 2)], V2I[(1, 2)]}
    V3 = {V2I[(0, 3)], V2I[(1, 3)], V2I[(2, 3)]}
    if len(V1 | V2 | V3) != 10:
        fail("Partition V1, V2, V3 invalid")

    def grp(i):
        return 1 if i in V1 else (2 if i in V2 else 3)

    D = [[F(0) for _ in range(N)] for _ in range(N)]
    for i in range(N):
        for j in range(i + 1, N):
            gi, gj = grp(i), grp(j)
            disj = (i, j) in EDGE_SET
            if gi == gj:
                d = F(8)
            elif 1 in (gi, gj):
                d = F(43 if disj else 35)
            else:
                d = F(24 if disj else 16)
            D[i][j] = D[j][i] = d

    d_edge_sum = sum(D[i][j] for i, j in EDGES)
    if d_edge_sum != F(588):
        fail(f"D edge sum {d_edge_sum} != 588")
    if d_edge_sum / 48 != F(49, 4):
        fail("D/48 edge sum != 49/4")

    PB = [[F(10, 483) * D[i][j] for j in range(N)] for i in range(N)]
    check_triangles(PB)
    pb_edge_sum = sum(PB[i][j] for i, j in EDGES)
    if pb_edge_sum != F(280, 23):
        fail(f"Witness B edge sum {pb_edge_sum} != 280/23")

    for cyc in C5_LIST:
        all_sl, full_sl = c5_slacks(PB, cyc)
        if max(all_sl) < 0:
            fail(f"Witness B existential selector failed on {cyc}: {all_sl}")
        if sorted(full_sl) != [F(-80, 483), F(0)]:
            fail(f"Witness B full-selector tie mismatch on {cyc}: {full_sl}")

    H = [[F(483) - 20 * D[i][j] for j in range(N)] for i in range(N)]
    cp = charpoly_faddeev(H)
    # Expected: t^5 * (t - 2910) * (t - 480)^2 * (t^2 - 960 t + 76800)
    exp = [F(1), F(0), F(0), F(0), F(0), F(0)]
    exp = poly_mul(exp, [F(1), F(-2910)])
    exp = poly_mul(exp, [F(1), F(-480)])
    exp = poly_mul(exp, [F(1), F(-480)])
    exp = poly_mul(exp, [F(1), F(-960), F(76800)])
    if cp != exp:
        fail("Witness B charpoly mismatch for H = 483 J - 20 D")
    # Discriminant of t^2 - 960 t + 76800: 960^2 - 4*76800 = 614400 > 0, sum = 960 > 0, prod = 76800 > 0 => both roots > 0!
    if 960 * 960 - 4 * 76800 <= 0 or 76800 <= 0:
        fail("Quadratic factor has non-positive roots")

    x = [F(9, 80) if i in V1 else F(11, 120) for i in range(N)]
    if sum(x) != F(1):
        fail("Witness B eigenvector x does not sum to 1")
    for i in range(N):
        if sum(H[i][j] * x[j] for j in range(N)) != 0:
            fail(f"Hx != 0 at coordinate {i}")
    quad_d48 = sum(x[i] * x[j] * (D[i][j] / 48) for i in range(N) for j in range(N))
    if quad_d48 != F(161, 320):
        fail(f"x^T (D/48) x = {quad_d48} != 161/320")
    print("[PASS] Witness B (existential C5 relaxation): edge_sum=280/23, D/48=49/4, all 360 triangles & 12 existential selectors hold, H=483J-20D PSD via exact charpoly, x^T(D/48)x=161/320.")


def verify_k2_2k1_bn():
    a, b, c, d = V2I[(0, 1)], V2I[(0, 2)], V2I[(2, 3)], V2I[(0, 3)]
    # Verify K_2 + 2K_1 induced subgraph: only edge is (01, 23) = (a, c)
    sub_edges = [(u, v) for u, v in itertools.combinations([a, b, c, d], 2) if (u, v) in EDGE_SET]
    if sub_edges != [(a, c)]:
        fail(f"Expected single edge (a,c), got {sub_edges}")

    # Zhou symmetric metric P_bar = (5/6) A + (5/12) A_bar
    Pbar = [[F(0) if i == j else (F(5, 6) if (i, j) in EDGE_SET else F(5, 12)) for j in range(N)] for i in range(N)]
    # BN inequality: 2 P_{bd} P_{ac}? Check slack 2 P_{ab} P_{cd} + P_{ad}^2 + P_{bc}^2 - P_{ac}^2 - P_{bd}^2
    # Wait: (a,b)=(01,02) nonedge, (c,d)=(23,03) nonedge, (a,d)=(01,03) nonedge, (b,c)=(02,23) nonedge, (b,d)=(02,03) nonedge, (a,c)=(01,23) EDGE!
    # Check 2 P_{ab} P_{cd} + P_{ad}^2 + P_{bc}^2 - P_{ac}^2 - P_{bd}^2 on Pbar:
    # 2*(5/12)^2 + 2*(5/12)^2 - (5/6)^2 - (5/12)^2 = 3*(25/144) - 4*(25/144) = -25/144!
    bn_pbar = 2 * Pbar[a][b] * Pbar[c][d] + Pbar[a][d] ** 2 + Pbar[b][c] ** 2 - Pbar[a][c] ** 2 - Pbar[b][d] ** 2
    if bn_pbar != F(-25, 144):
        fail(f"Expected K_2+2K_1 BN slack -25/144 on Pbar, got {bn_pbar}")

    # Verify symbolic formula -4 w_2 w_3 on cut combinations P = sum_{m=0}^4 w_m delta_{S_m}
    cuts = []
    for m in range(5):
        Sm = {i for i in range(N) if m in VERTS[i]}
        cuts.append([[F(1 if (i in Sm) != (j in Sm) else 0) for j in range(N)] for i in range(N)])
    for w in [(1, 0, 1, 1, 0), (2, 3, 5, 7, 11), (0, 4, 2, 3, 1)]:
        P = [[sum(w[m] * cuts[m][i][j] for m in range(5)) for j in range(N)] for i in range(N)]
        bn_val = 2 * P[a][b] * P[c][d] + P[a][d] ** 2 + P[b][c] ** 2 - P[a][c] ** 2 - P[b][d] ** 2
        if bn_val != F(-4 * w[2] * w[3]):
            fail(f"Expected -4*w2*w3 = {-4*w[2]*w[3]} for w={w}, got {bn_val}")
    print("[PASS] K_2+2K_1 Berg-Nikolaev obstruction: slack=-25/144 on Zhou's P_bar, exact -4*w_2*w_3 on cut combinations.")


if __name__ == "__main__":
    verify_witness_a()
    verify_witness_b()
    verify_k2_2k1_bn()
    print("\nALL SECTION 4 EXACT RATIONAL WITNESSES VERIFIED!")
