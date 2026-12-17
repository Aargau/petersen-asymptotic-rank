# A Sharp Four-Point CAT(0)–Copositive Bound on the Petersen Graph

[![Paperlane Lean: builds](https://pragyaangaur.dev/paperlane/lean/Aargau/petersen-asymptotic-rank.svg)](https://pragyaangaur.dev/paperlane/lean/Aargau/petersen-asymptotic-rank.html)

Companion artifact repository for **Justin Bronder**, *A Sharp Four-Point $\mathrm{CAT}(0)$–Copositive Bound on the Petersen Graph and Its Conditional Consequence for Graph Tensor Rank* (December 6, 2026).

**Paper:** [arXiv:2612.10117](https://arxiv.org/abs/2612.10117) (cs.DM, cross-listed in math.CO).

## Main Results & Epistemic Scope

- **Theorem 1 (Unconditional metric inequality — Lean 4 & exact rational verified):** For every 10-point pseudometric $P$ on the Petersen graph $K(5,2)$ obeying the Berg–Nikolaev four-point $\mathrm{CAT}(0)$ inequality and Zhou's copositive mass bound $J - 2P \in \mathcal{COP}_{10}$,
  $$\sum_{e \in E} P_e \le 24\,(x^{(m^*)})^\top P\,x^{(m^*)} \le 12,$$
  where $m^* \in \arg\min_{m \in \{0,\dots,4\}} \sum_{e \in E_m} P_e$ selects a lightest complementary 3-edge matching. Equality is attained by the five cut metrics $\delta_{S_k}$, giving $U_{\mathrm{CAT}}(\mathrm{Petersen}) = \mathrm{MaxCut}(\mathrm{Petersen}) = 12$.
  - **Part (a) (universal Berg–Nikolaev form):** Formally verified in Lean 4 (`v4.36.0`, Mathlib `fc4f59e5`) in [`lean/Dec2026Bounds/PetersenCAT0.lean`](lean/Dec2026Bounds/PetersenCAT0.lean) with `0 sorry`, `0 native_decide`, and standard axioms `[propext, Classical.choice, Quot.sound]` checked by [`lean/Verify.lean`](lean/Verify.lean).
  - **Part (b) (local 12-pair Berg–Nikolaev & Ptolemy strengthenings):** Verified across all $45 \times 45 = 2{,}025$ symmetric matrix entries in zero-float Python (`fractions.Fraction`) by [`petersen-rank/verify_homog_standalone.py`](petersen-rank/verify_homog_standalone.py).
- **Proposition 6 (Exact rational induced five-cycle obstructions):** Explicit rational PSD witnesses $P^{(A)}$ (attaining $325/27 \approx 12.0370$ under Anand's full longest-side selector) and $P^{(B)}$ (attaining $280/23 \approx 12.1739$ under its existential relaxation) verified in exact rational arithmetic by [`petersen-rank/verify_c5_witnesses.py`](petersen-rank/verify_c5_witnesses.py).
- **Corollary 3 (Conditional graph tensor rank):** Conditional on the unrefereed preprints of Zhou (`arXiv:2610.34273v3`, Lemma 5.1) and OpenAI (Nov 24, 2026, `build/curvature.tex` commit `3344da59`) as combined in Anand (`arXiv:2611.36285v1`, §2.2), $\widetilde{\mathrm{R}}_{\mathbb{F}}(\mathsf{GT}_n(\mathrm{Petersen})) = n^{12}$ for every field $\mathbb{F}$ and integer $n \ge 2$, closing the $[12, 49/4]$ gap in Anand (§6.3).

## Reproducing All Checks

### Pure-stdlib exact rational verifiers (Python 3.9+, no third-party packages; run without `-O`)

```bash
python petersen-rank/verify_homog_standalone.py
python petersen-rank/verify_c5_witnesses.py
```

Expected output: `[PASS 2025/2025 EXACT]` for all four homogeneous JSON certificates, and `[PASS] All Section 4 exact rational witnesses and K_2+2K_1 calculations verified.`

### Lean 4 formal verification (`v4.36.0`, Mathlib `fc4f59e5`)

```bash
lake -d lean exe cache get
lake -d lean build Dec2026Bounds Verify
```

Expected output: exits with code `0`, verifying `petersenEdges_card`, `petersen_cat0_of_min`, `petersen_cat0_scale_invariant`, `petersen_cat0_five_vectors_le_twelve`, and `petersen_cat0_copositive_le_twelve` under `[propext, Classical.choice, Quot.sound]`.

## Repository Layout

| Path | Contents |
| :--- | :--- |
| [`paper/petersen_asymptotic_rank.pdf`](paper/petersen_asymptotic_rank.pdf) | Typeset manuscript (13 pages) |
| [`paper/petersen_asymptotic_rank.tex`](paper/petersen_asymptotic_rank.tex) | Self-contained arXiv LaTeX source (including Appendix A with all 57 terms) |
| [`paper/petersen_asymptotic_rank.md`](paper/petersen_asymptotic_rank.md) | Markdown manuscript |
| [`lean/Dec2026Bounds/PetersenCAT0.lean`](lean/Dec2026Bounds/PetersenCAT0.lean) | Lean 4 formal proof of Theorem 1(a) via `IntTree`/`NatTree` $S_4$ coset factorization |
| [`lean/Verify.lean`](lean/Verify.lean) | `#guard_msgs` axiom verification harness |
| [`petersen-rank/verify_homog_standalone.py`](petersen-rank/verify_homog_standalone.py) | Zero-float exact rational verifier for all 4 homogeneous degree-2 certificates |
| [`petersen-rank/verify_c5_witnesses.py`](petersen-rank/verify_c5_witnesses.py) | Zero-float exact rational verifier for Section 4 witnesses & $K_2+2K_1$ calculation |
| [`petersen-rank/exact_homog_*.json`](petersen-rank/) | Exact rational homogeneous degree-2 certificates (Berg–Nikolaev & Ptolemy) |
| [`petersen-rank/exp2_c5_disjunction.py`](petersen-rank/exp2_c5_disjunction.py), [`exp3_orbits_and_proof.py`](petersen-rank/exp3_orbits_and_proof.py) | Exploratory MILP and 4-vertex orbit discovery scripts (not used in proofs) |

## License

Apache-2.0 (see [`LICENSE`](LICENSE)).
