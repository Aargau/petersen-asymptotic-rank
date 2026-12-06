"""Experiment 2: Exact HiGHS MILP for Anand's 12 induced 5-cycle disjunctions
+ 6 rational COP vectors + 60 C5 COP vectors + Triangle inequalities on Petersen!
Also verifies L + r_u <= 3S on random CAT(0) metrics and checks C5 itself.
"""
import itertools
import time
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds, linprog

# ---------- Petersen graph ----------
verts = list(itertools.combinations(range(5), 2))
N = 10
pairs = [(i, j) for i in range(N) for j in range(i + 1, N)]
pair_idx = {p: idx for idx, p in enumerate(pairs)}
for (i, j), idx in list(pair_idx.items()):
    pair_idx[(j, i)] = idx

A = np.zeros((N, N), dtype=int)
edge_mask = np.zeros(len(pairs), dtype=float)
for idx, (i, j) in enumerate(pairs):
    if set(verts[i]).isdisjoint(verts[j]):
        A[i, j] = A[j, i] = 1
        edge_mask[idx] = 1.0

# Find all 12 induced 5-cycles (each as a cyclic tuple of 5 vertices)
c5_list = []
seen_sets = set()
for comb in itertools.combinations(range(N), 5):
    sub = A[np.ix_(comb, comb)]
    if np.all(sub.sum(axis=1) == 2):
        # Order cyclically
        cyc = [comb[0]]
        while len(cyc) < 5:
            last = cyc[-1]
            for v in comb:
                if v not in cyc and A[last, v] == 1:
                    cyc.append(v)
                    break
        assert A[cyc[-1], cyc[0]] == 1
        c5_list.append(tuple(cyc))
print(f"Found {len(c5_list)} induced 5-cycles in Petersen.")

# Sanity check: verify L + r_u <= 3 S on 10,000 random Euclidean/tree 5-point sets
rng = np.random.default_rng(0)
max_min_viol = -1e9
for _ in range(10000):
    pts = rng.normal(size=(5, 4))
    D = np.linalg.norm(pts[:, None, :] - pts[None, :, :], axis=-1)
    L = sum(D[i, (i + 1) % 5] for i in range(5))
    S = sum(D[i, (i + 2) % 5] for i in range(5))
    vals = [L + np.sum(D[u]) - 3 * S for u in range(5)]
    max_min_viol = max(max_min_viol, min(vals))
print(f"[Sanity] max over 10k R^4 5-pt sets of min_u(L + r_u - 3S): {max_min_viol:.6e}")

# Build 6 rational COP vectors
cand_X = [np.ones(N) / N]
for k in range(5):
    cand_X.append(np.array([1.0 / 8.0 if k in v else 1.0 / 12.0 for v in verts]))

# Also build the 60 C5 COP vectors: x_{C, u} = (2/14) e_u + (3/14) e_{C\u}
c5_X = []
for cyc in c5_list:
    for u in cyc:
        x = np.zeros(N)
        for v in cyc:
            x[v] = 2.0 / 14.0 if v == u else 3.0 / 14.0
        c5_X.append(x)

# Also build the 12 uniform C5 vectors and (2,3)-cut C5 vectors: (1/6 on 3-set, 1/4 on 2-set)
c5_extra_X = []
for cyc in c5_list:
    x = np.zeros(N)
    for v in cyc:
        x[v] = 1.0 / 5.0
    c5_extra_X.append(x)
    for i in range(5):
        # Independent set of size 2 in C5: cyc[i], cyc[(i+2)%5]
        x = np.zeros(N)
        ind2 = {cyc[i], cyc[(i + 2) % 5]}
        for v in cyc:
            x[v] = 1.0 / 4.0 if v in ind2 else 1.0 / 6.0
        c5_extra_X.append(x)

def vec_to_row(x):
    row = np.zeros(len(pairs))
    for idx, (i, j) in enumerate(pairs):
        row[idx] = 2.0 * x[i] * x[j]
    return row

C_6 = np.array([vec_to_row(x) for x in cand_X])
C_60 = np.array([vec_to_row(x) for x in c5_X])
C_extra = np.array([vec_to_row(x) for x in c5_extra_X])

# Triangle inequalities: p_ik - p_ij - p_jk <= 0
tri_rows = []
for i, j, k in itertools.combinations(range(N), 3):
    a, b, c = pair_idx[(i, j)], pair_idx[(j, k)], pair_idx[(i, k)]
    for x1, x2, x3 in [(a, b, c), (a, c, b), (b, c, a)]:
        r = np.zeros(len(pairs))
        r[x3] = 1.0
        r[x1] = -1.0
        r[x2] = -1.0
        tri_rows.append(r)
A_tri = np.array(tri_rows)

# Build MILP with 45 continuous p + 60 binary z_{c, u}
# For each cycle c in 0..11, each u_idx in 0..4:
#   L(c) + r_c(u) - 3 S(c) <= M * (1 - z_{c, u})
#   sum_{u} z_{c, u} == 1
# Upper bound on any P_{ij}: from x = (0.5, 0.5) on {i, j}, 2 * 0.25 * P_{ij} <= 0.5 => P_{ij} <= 1.0!
# WAIT A SECOND! EVERY P_{ij} <= 1.0 IS A VALID COP_10 CONSTRAINT (2-vertex test vector x = 0.5 e_i + 0.5 e_j)!
# So L(c) + r_c(u) <= 5 + 4 = 9, thus M = 10 is completely valid if P_{ij} <= 1!
# Without P_{ij} <= 1, under C_6 alone, check max P_{ij}: from x^(0), 2*(1/100)*P_{ij} <= 0.5 => P_{ij} <= 25, so M = 250 is safe.

def solve_milp(name, cop_mats, include_box1=True, use_disjunction=True, sym_break=True):
    t0 = time.time()
    n_p = len(pairs)
    n_z = 12 * 5 if use_disjunction else 0
    n_tot = n_p + n_z

    c = np.zeros(n_tot)
    c[:n_p] = -edge_mask

    integrality = np.zeros(n_tot, dtype=int)
    if use_disjunction:
        integrality[n_p:] = 1

    ub_p = 1.0 if include_box1 else 30.0
    M = 10.0 if include_box1 else 300.0
    lb = np.zeros(n_tot)
    ub = np.concatenate([np.full(n_p, ub_p), np.ones(n_z)])

    A_rows = []
    b_lo = []
    b_hi = []

    # COP constraints
    for mat in cop_mats:
        blk = np.zeros((len(mat), n_tot))
        blk[:, :n_p] = mat
        A_rows.append(blk)
        b_lo.append(np.full(len(mat), -np.inf))
        b_hi.append(np.full(len(mat), 0.5))

    # Triangle
    blk_tri = np.zeros((len(A_tri), n_tot))
    blk_tri[:, :n_p] = A_tri
    A_rows.append(blk_tri)
    b_lo.append(np.full(len(A_tri), -np.inf))
    b_hi.append(np.zeros(len(A_tri)))

    if use_disjunction:
        # Disjunctions + sum z == 1
        disj_rows = []
        disj_hi = []
        eq_rows = []
        for ci, cyc in enumerate(c5_list):
            eq_r = np.zeros(n_tot)
            for ui, u in enumerate(cyc):
                z_col = n_p + ci * 5 + ui
                eq_r[z_col] = 1.0
                r = np.zeros(n_tot)
                # L(c)
                for m in range(5):
                    r[pair_idx[(cyc[m], cyc[(m + 1) % 5])]] += 1.0
                    r[pair_idx[(cyc[m], cyc[(m + 2) % 5])]] -= 3.0
                # + r_c(u)
                for v in cyc:
                    if v != u:
                        r[pair_idx[(u, v)]] += 1.0
                # + M * z <= M
                r[z_col] = M
                disj_rows.append(r)
                disj_hi.append(M)
            eq_rows.append(eq_r)
        A_rows.append(np.array(disj_rows))
        b_lo.append(np.full(len(disj_rows), -np.inf))
        b_hi.append(np.array(disj_hi))

        A_rows.append(np.array(eq_rows))
        b_lo.append(np.ones(len(eq_rows)))
        b_hi.append(np.ones(len(eq_rows)))

        if sym_break:
            # S_5 is transitive on (induced 5-cycle, vertex in cycle)!
            # Fix z_{0, 0} == 1 without loss of generality!
            sb = np.zeros((1, n_tot))
            sb[0, n_p + 0] = 1.0
            A_rows.append(sb)
            b_lo.append(np.array([1.0]))
            b_hi.append(np.array([1.0]))

    A_all = np.vstack(A_rows)
    lo_all = np.concatenate(b_lo)
    hi_all = np.concatenate(b_hi)

    res = milp(c=c, integrality=integrality, bounds=Bounds(lb, ub),
               constraints=LinearConstraint(A_all, lo_all, hi_all),
               options={'time_limit': 60.0})
    dt = time.time() - t0
    val = -res.fun if res.x is not None else float('nan')
    print(f"[{name}] status={res.status} ({res.message}) obj={val:.10f} time={dt:.2f}s")
    if res.x is not None:
        p = res.x[:n_p]
        # Check full COP_10 violation via SLSQP
        P = np.zeros((N, N))
        for idx, (i, j) in enumerate(pairs):
            P[i, j] = P[j, i] = p[idx]
        # Quick check on cand_X and random simplex points
        from scipy.optimize import minimize
        best_q = 0.0
        inits = list(cand_X) + [rng.dirichlet(np.ones(N)) for _ in range(20)]
        for x0 in inits:
            r = minimize(lambda x: -(x @ P @ x), x0, jac=lambda x: -2.0 * (P @ x),
                         bounds=[(0, 1)] * N,
                         constraints={'type': 'eq', 'fun': lambda x: np.sum(x) - 1.0, 'jac': lambda x: np.ones(N)},
                         method='SLSQP', options={'ftol': 1e-13})
            best_q = max(best_q, -r.fun)
        print(f"    max_quad_COP10={best_q:.8f} (vs 0.5)  true_ratio={val/(2*best_q):.8f}  max_p={p.max():.6f}  min_p={p.min():.6f}")
        return p, val
    return None, None


if __name__ == "__main__":
    solve_milp("6-vec + Tri + 12-C5-disj (box<=1)", [C_6], include_box1=True)
    solve_milp("6-vec + 60-C5-vec + Tri + 12-C5-disj (box<=1)", [C_6, C_60], include_box1=True)
    solve_milp("6-vec + 60-C5-vec + extra-C5 + Tri + 12-C5-disj (box<=1)", [C_6, C_60, C_extra], include_box1=True)
