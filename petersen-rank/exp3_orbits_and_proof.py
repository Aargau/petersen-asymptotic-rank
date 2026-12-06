"""Experiment 3: S_5-orbit decomposition of 4-subsets of Petersen!
Test EACH individual S_5-orbit of 4-subsets for Ptolemy, Berg-Nikolaev, and Quad,
and run aggressive adversarial restarts to check if the global maximum is EXACTLY 12.0!
"""
import itertools
import time
from collections import defaultdict
import numpy as np
from scipy.optimize import minimize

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

cand_X = [np.ones(N) / N]
for k in range(5):
    cand_X.append(np.array([1.0 / 8.0 if k in v else 1.0 / 12.0 for v in verts]))
cand_X = np.array(cand_X)
C_6 = np.array([[2.0 * x[i] * x[j] for (i, j) in pairs] for x in cand_X])

tri_rows = []
for i, j, k in itertools.combinations(range(N), 3):
    e_ij, e_jk, e_ik = pair_idx[(i, j)], pair_idx[(j, k)], pair_idx[(i, k)]
    tri_rows += [(e_ij, e_jk, e_ik), (e_ij, e_ik, e_jk), (e_jk, e_ik, e_ij)]
tri_idx = np.array(tri_rows, dtype=np.int64)
T_mat = np.zeros((len(tri_idx), len(pairs)), dtype=float)
ar_t = np.arange(len(tri_idx))
T_mat[ar_t, tri_idx[:, 2]] = 1.0
T_mat[ar_t, tri_idx[:, 0]] = -1.0
T_mat[ar_t, tri_idx[:, 1]] = -1.0

# Classify all 210 4-subsets by induced subgraph (exact S_5 orbits)
orbits = defaultdict(list)
for a, b, c, d in itertools.combinations(range(N), 4):
    sub = A[np.ix_([a, b, c, d], [a, b, c, d])]
    degs = tuple(sorted(sub.sum(axis=1).tolist()))
    # Check isomorphism type from sorted degree sequence (unique for 4-vertex forests!)
    name_map = {
        (0, 0, 0, 0): "I4 (0 edges, max-cut)",
        (0, 0, 1, 1): "K2+2K1 (1 edge)",
        (0, 1, 1, 2): "P3+K1 (2 edges adj)",
        (1, 1, 1, 1): "2K2 (2 disjoint edges)",
        (1, 1, 2, 2): "P4 (3 edges path)",
        (1, 1, 1, 3): "K1,3 (3 edges claw)",
    }
    label = name_map[degs]
    orbits[label].append((
        pair_idx[(a, b)], pair_idx[(c, d)],
        pair_idx[(a, c)], pair_idx[(b, d)],
        pair_idx[(a, d)], pair_idx[(b, c)],
    ))

print("=== S_5 orbits of 4-subsets in Petersen (total 210) ===")
for k, v in sorted(orbits.items(), key=lambda kv: len(kv[1])):
    print(f"  {k:25s}: {len(v):3d} subsets")

# Also check if 2K2 splits into orbits under S_5 (just to be 100% sure!)
# Let's check exact S_5 action on all 210 4-subsets
v_to_idx = {v: i for i, v in enumerate(verts)}
s5_orbits = []
visited = set()
all_4 = list(itertools.combinations(range(N), 4))
for q in all_4:
    if q in visited:
        continue
    orb = set()
    for perm in itertools.permutations(range(5)):
        mapped = tuple(sorted(v_to_idx[tuple(sorted((perm[verts[u][0]], perm[verts[u][1]])))] for u in q))
        orb.add(mapped)
    visited |= orb
    sub = A[np.ix_(list(q), list(q))]
    degs = tuple(sorted(sub.sum(axis=1).tolist()))
    s5_orbits.append((degs, len(orb), sorted(orb)))

print("\n=== Exact S_5 orbits of 4-subsets ===")
for degs, sz, orb in sorted(s5_orbits, key=lambda t: (t[0], t[1])):
    print(f"  degs={degs} size={sz}")


def test_subset(name, q_list, mode, use_tri=True, n_restarts=16, seed=0):
    q_arr = np.array(q_list, dtype=np.int64)
    i1a, i1b, i2a, i2b, i3a, i3b = [q_arr[:, c] for c in range(6)]
    use_quad = (mode == "quad")
    use_bn = mode in ("bn", "bn+ptolemy")
    use_pt = mode in ("ptolemy", "bn+ptolemy")
    use_pt_2k2_only = (mode == "ptolemy_edges_only")

    # For ptolemy_edges_only on 2K2, find which pairing is the two Petersen edges!
    if use_pt_2k2_only:
        e_pairs = []
        for row in q_arr:
            if edge_mask[row[0]] > 0.5 and edge_mask[row[1]] > 0.5:
                e_pairs.append((row[0], row[1], row[2], row[3], row[4], row[5]))
            elif edge_mask[row[2]] > 0.5 and edge_mask[row[3]] > 0.5:
                e_pairs.append((row[2], row[3], row[0], row[1], row[4], row[5]))
            else:
                assert edge_mask[row[4]] > 0.5 and edge_mask[row[5]] > 0.5
                e_pairs.append((row[4], row[5], row[0], row[1], row[2], row[3]))
        q_arr = np.array(e_pairs, dtype=np.int64)
        i1a, i1b, i2a, i2b, i3a, i3b = [q_arr[:, c] for c in range(6)]

    def loss_and_grad(p, rho):
        val = -float(edge_mask @ p)
        g = -edge_mask.copy()
        rc = C_6 @ p - 0.5
        mc = rc > 0.0
        if np.any(mc):
            val += rho * float(np.dot(rc[mc], rc[mc]))
            g += (2.0 * rho) * (rc[mc] @ C_6[mc])
        if use_tri:
            rt = T_mat @ p
            mt = rt > 0.0
            if np.any(mt):
                val += rho * float(np.dot(rt[mt], rt[mt]))
                g += (2.0 * rho) * (rt[mt] @ T_mat[mt])

        p1a, p1b = p[i1a], p[i1b]
        p2a, p2b = p[i2a], p[i2b]
        p3a, p3b = p[i3a], p[i3b]
        S1, S2, S3 = p1a*p1a + p1b*p1b, p2a*p2a + p2b*p2b, p3a*p3a + p3b*p3b
        P1, P2, P3 = 2*p1a*p1b, 2*p2a*p2b, 2*p3a*p3b

        def add_p(r, cS1, cS2, cS3, cP1, cP2, cP3):
            nonlocal val
            m = r > 0.0
            if not np.any(m):
                return
            w = (2.0 * rho) * r[m]
            val += rho * float(np.dot(r[m], r[m]))
            if cS1: np.add.at(g, i1a[m], (2*cS1)*w*p1a[m]); np.add.at(g, i1b[m], (2*cS1)*w*p1b[m])
            if cS2: np.add.at(g, i2a[m], (2*cS2)*w*p2a[m]); np.add.at(g, i2b[m], (2*cS2)*w*p2b[m])
            if cS3: np.add.at(g, i3a[m], (2*cS3)*w*p3a[m]); np.add.at(g, i3b[m], (2*cS3)*w*p3b[m])
            if cP1: np.add.at(g, i1a[m], (2*cP1)*w*p1b[m]); np.add.at(g, i1b[m], (2*cP1)*w*p1a[m])
            if cP2: np.add.at(g, i2a[m], (2*cP2)*w*p2b[m]); np.add.at(g, i2b[m], (2*cP2)*w*p2a[m])
            if cP3: np.add.at(g, i3a[m], (2*cP3)*w*p3b[m]); np.add.at(g, i3b[m], (2*cP3)*w*p3a[m])

        if use_quad:
            add_p(S1 - S2 - S3, 1, -1, -1, 0, 0, 0)
            add_p(S2 - S1 - S3, -1, 1, -1, 0, 0, 0)
            add_p(S3 - S1 - S2, -1, -1, 1, 0, 0, 0)
        if use_bn:
            add_p(S2 - S3 - P1, 0, 1, -1, -1, 0, 0)
            add_p(S3 - S2 - P1, 0, -1, 1, -1, 0, 0)
            add_p(S1 - S3 - P2, 1, 0, -1, 0, -1, 0)
            add_p(S3 - S1 - P2, -1, 0, 1, 0, -1, 0)
            add_p(S1 - S2 - P3, 1, -1, 0, 0, 0, -1)
            add_p(S2 - S1 - P3, -1, 1, 0, 0, 0, -1)
        if use_pt:
            add_p(P1 - P2 - P3, 0, 0, 0, 1, -1, -1)
            add_p(P2 - P1 - P3, 0, 0, 0, -1, 1, -1)
            add_p(P3 - P1 - P2, 0, 0, 0, -1, -1, 1)
        if use_pt_2k2_only:
            add_p(P1 - P2 - P3, 0, 0, 0, 1, -1, -1)
        return val, g

    def max_viol(p):
        v = max(0.0, float((C_6 @ p - 0.5).max()))
        if use_tri:
            v = max(v, float((T_mat @ p).max()))
        p1a, p1b, p2a, p2b, p3a, p3b = p[i1a], p[i1b], p[i2a], p[i2b], p[i3a], p[i3b]
        S1, S2, S3 = p1a*p1a + p1b*p1b, p2a*p2a + p2b*p2b, p3a*p3a + p3b*p3b
        P1, P2, P3 = 2*p1a*p1b, 2*p2a*p2b, 2*p3a*p3b
        if use_quad:
            v = max(v, float(max((S1-S2-S3).max(), (S2-S1-S3).max(), (S3-S1-S2).max())))
        if use_bn:
            v = max(v, float(max((np.abs(S2-S3)-P1).max(), (np.abs(S1-S3)-P2).max(), (np.abs(S1-S2)-P3).max())))
        if use_pt:
            v = max(v, float(max((P1-P2-P3).max(), (P2-P1-P3).max(), (P3-P1-P2).max())))
        if use_pt_2k2_only:
            v = max(v, float((P1-P2-P3).max()))
        return v

    rng = np.random.default_rng(seed)
    p_zhou = np.array([5/6 if edge_mask[k] > 0.5 else 5/12 for k in range(45)])
    best_obj = -1.0
    best_v = 1e9
    best_p = None
    for r in range(n_restarts):
        if r == 0:
            p = p_zhou + rng.normal(0, 0.05, size=45)
        elif r < 6:
            Sk = {i for i, v in enumerate(verts) if (r - 1) in v}
            p_cut = np.array([1.0 if ((i in Sk) != (j in Sk)) else 0.0 for (i, j) in pairs])
            p = 0.5 * p_cut + 0.5 * p_zhou + rng.normal(0, 0.05, size=45)
        else:
            p = rng.uniform(0.1, 1.2, size=45)
        p = np.maximum(p, 0.0)
        for rho in (1e1, 1e2, 1e3, 1e4, 1e5, 1e6, 1e7):
            res = minimize(loss_and_grad, p, args=(rho,), jac=True, method="L-BFGS-B",
                           bounds=[(0.0, None)] * 45, options={"maxiter": 300, "ftol": 1e-14, "gtol": 1e-10})
            p = np.maximum(res.x, 0.0)
        mcop = float((C_6 @ p).max())
        if mcop > 1e-12:
            p = p * (0.5 / mcop)
        mv = max_viol(p)
        obj = float(edge_mask @ p)
        if mv < 1e-5 and obj > best_obj:
            best_obj, best_v, best_p = obj, mv, p
    print(f"  [{name:45s}] obj={best_obj:.10f}  viol={best_v:.2e}", flush=True)
    return best_obj, best_p


if __name__ == "__main__":
    print("\n=== Testing individual S_5-orbits (6-vec + Tri + 1 orbit) ===", flush=True)
    for orb_name, q_list in sorted(orbits.items(), key=lambda kv: len(kv[1])):
        test_subset(f"Ptolemy on {orb_name} (n={len(q_list)})", q_list, "ptolemy", use_tri=True, n_restarts=12)

    print("\n=== Testing 2K2 ONLY (WITHOUT triangle inequalities!) ===", flush=True)
    q_2k2 = orbits["2K2 (2 disjoint edges)"]
    test_subset("Ptolemy (edges-only, 15 ineqs!) NO TRI", q_2k2, "ptolemy_edges_only", use_tri=False, n_restarts=20)
    test_subset("Ptolemy (edges-only, 15 ineqs!) + TRI", q_2k2, "ptolemy_edges_only", use_tri=True, n_restarts=20)
    test_subset("Ptolemy (all 3) on 2K2 (15) NO TRI", q_2k2, "ptolemy", use_tri=False, n_restarts=20)
    test_subset("BN on 2K2 (15) NO TRI", q_2k2, "bn", use_tri=False, n_restarts=20)
    test_subset("BN on 2K2 (15) + TRI", q_2k2, "bn", use_tri=True, n_restarts=20)
    test_subset("Quad on 2K2 (15) + TRI", q_2k2, "quad", use_tri=True, n_restarts=20)

    print("\n=== Testing 2K2 + P4 (75 quads) ===", flush=True)
    q_2k2_p4 = orbits["2K2 (2 disjoint edges)"] + orbits["P4 (3 edges path)"]
    test_subset("Ptolemy on 2K2+P4 NO TRI", q_2k2_p4, "ptolemy", use_tri=False, n_restarts=16)
    test_subset("Ptolemy on 2K2+P4 + TRI", q_2k2_p4, "ptolemy", use_tri=True, n_restarts=16)
    test_subset("BN on 2K2+P4 + TRI", q_2k2_p4, "bn", use_tri=True, n_restarts=16)
