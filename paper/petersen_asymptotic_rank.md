# A Sharp Four-Point $\mathrm{CAT}(0)$ Copositive Bound on the Petersen Graph and Its Conditional Consequence for Graph Tensor Rank

**Justin Bronder**  
Corabo Inc., San Jose, CA, USA · ORCID: [0009-0006-0452-8314](https://orcid.org/0009-0006-0452-8314)  
December 6, 2026

---

## Abstract

The Petersen graph has fifteen edges and a maximum cut of twelve. We prove an unconditional metric inequality showing that for every 10-point $\mathrm{CAT}(0)$ pseudometric obeying Zhou's copositive mass inequality, the sum of distances along the fifteen Petersen edges is at most twelve, with equality attained by the five one-dimensional cut metrics on maximum independent sets. More strongly, the edge sum of any 10-point pseudometric satisfying the Berg–Nikolaev (or Ptolemy) four-point $\mathrm{CAT}(0)$ inequality on twelve induced $2K_2$ edge pairs is bounded above by $24$ times its quadratic form evaluated at one of five explicit rational probability distributions: specifically, the distribution placing equal mass $1/2$ on each side of the $(4,6)$ maximum cut whose complementary 3-edge matching has minimum total weight.

Unlike the five-cycle, whose sharp $\mathrm{CAT}(0)$ copositive bound $49/12$ lies strictly above its maximum cut $4$, the Petersen graph collapses to its integer maximum cut using purely four-point $\mathrm{CAT}(0)$ geometry, with no Reshetnyak majorization and no semidefinite programming. After reducing $S_5$ symmetry to $S_4$ via a lightest complementary matching, the proof becomes an explicit 57-term homogeneous degree-2 integer polynomial identity verified in Lean 4 and in exact rational arithmetic. We also exhibit two exact rational, positive-semidefinite witnesses showing that enforcing Anand's five-cycle inequalities on all twelve induced pentagons (in their graph orderings) cannot reach $12$: a two-distance metric attains $325/27 \approx 12.037$ under Anand's full longest-side selector, and a 3-block metric attains $280/23 \approx 12.174$ under its existential relaxation. Conditional on the unrefereed spectral-duality preprints of Zhou (`arXiv:2610.34273v3`) and OpenAI (November 24, 2026, `build/curvature.tex`) as combined in Anand (`arXiv:2611.36285v1`), our theorem implies the exact asymptotic rank $\widetilde{\mathrm{R}}_{\mathbb{F}}(\mathsf{GT}_n(\mathrm{Petersen})) = n^{12}$ over every field $\mathbb{F}$ and integer $n \ge 2$, closing the $[12, 49/4]$ gap posed in Anand (§6.3).

---

## 1. Introduction

Given a finite simple graph $G = (V, E)$ on $N = |V|$ vertices and an integer edge dimension $n \ge 2$, the *graph tensor* $\mathsf{GT}_n(G)$ over a field $\mathbb{F}$ is the tensor of order $N$ obtained by placing an $n \times n$ identity matrix (a "wire" of dimension $n$) along each edge $e \in E$ and grouping the endpoints incident to each vertex $v \in V$ into a single local tensor factor of dimension $n^{\deg(v)}$. For the triangle $G = K_3$, $\mathsf{GT}_n(K_3) = \langle n, n, n \rangle$ is the $n \times n$ matrix multiplication tensor, whose asymptotic rank is $n^\omega$ with the exponent $\omega \in [2, 2.371339]$ still open despite decades of progress from Coppersmith–Winograd [CW90] through modern asymmetric constructions [ADVW25]. Christandl, Vrana, and Zuiddam [CVZ19] initiated the systematic study of the *asymptotic rank*

$$\widetilde{\mathrm{R}}_{\mathbb{F}}(T) \;=\; \lim_{k \to \infty} \mathrm{R}_{\mathbb{F}}(T^{\otimes k})^{1/k}$$

for general graph tensors, motivated both by algebraic complexity and by quantum information theory, where $\log_2 \widetilde{\mathrm{R}}_{\mathbb{C}}(\mathsf{GT}_2(G))$ measures the optimal asymptotic rate of GHZ states needed to prepare a network of maximally entangled qubit pairs along $E$.

By Strassen's asymptotic spectrum duality [Str88, WZ26], $\widetilde{\mathrm{R}}_{\mathbb{F}}(T) = \max_{\phi \in \Phi_{N,\mathbb{F}}} \phi(T)$, where $\Phi_{N,\mathbb{F}}$ is the asymptotic spectrum of tensors of order $N$ over $\mathbb{F}$. Writing $E_{ij}(q)$ for the wire (EPR) tensor of dimension $q$ placed on vertices $i, j \in V$ and padded with 1-dimensional spaces at all other vertices, every spectral point $\phi \in \Phi_{N,\mathbb{F}}$ defines *wire prices* $P_{ij}^{(\phi)} := \log_2 \phi(E_{ij}(2)) \in [0,1]$ (with $P_{ii}^{(\phi)} = 0$). Local contraction gives the triangle inequality $P_{ik}^{(\phi)} \le P_{ij}^{(\phi)} + P_{jk}^{(\phi)}$, so $P^{(\phi)}$ is a pseudometric on $V$. Multiplicativity and monotonicity in dimension imply $\phi(E_{ij}(n)) = n^{P_{ij}^{(\phi)}}$ for every integer $n \ge 1$ ([Ana26], §2.2, Lemma 2.1), turning the asymptotic rank exponent into a linear maximization over spectral wire-price pseudometrics ([Ana26], Eq. (7)):

$$\log_n \widetilde{\mathrm{R}}_{\mathbb{F}}(\mathsf{GT}_n(G)) \;=\; \max_{\phi \in \Phi_{N,\mathbb{F}}} \sum_{e \in E} P_e^{(\phi)}.$$

A sequence of preprints in October–December 2026 (building on polynomial-packing and polynomial-multiplication methods for matrix multiplication [Pas26, AvdBZ26]) introduced quadratic and curvature constraints on $P^{(\phi)}$ that sharpen upper bounds on this maximization:

1. **Zhou's copositive and $\mathrm{CAT}(0)$ hierarchy [Zho26, Zho26b].** In [Zho26] (version 3, November 11, 2026, Lemma 5.1), Zhou proved that every spectral wire-price pseudometric satisfies $J - 2P^{(\phi)} \in \mathcal{COP}_N$, where $J$ is the $N \times N$ all-ones matrix and $\mathcal{COP}_N$ is the cone of $N \times N$ copositive matrices. In a subsequent preprint [Zho26b] (December 2, 2026), Zhou formulated the hierarchy of graph parameters

   $$\mathrm{MaxCut}(G) \;\le\; L_3(G) \;\le\; \gamma_{\mathbb{F}}(G) \;\le\; U_{\mathrm{CAT}}(G) \;\le\; U_{\mathrm{CP}}^{\Delta}(G) \;\le\; U_{\mathrm{CP}}(G),$$

   where $\gamma_{\mathbb{F}}(G) := \log_2 \widetilde{\mathrm{R}}_{\mathbb{F}}(\mathsf{GT}_2(G))$ (denoted $\Gamma_{\mathbb{F}}$ in [WCLG26, Zho26b]), $L_3(G)$ is the best lower bound obtained by grouping $V$ into at most three blocks and restricting to rectangular matrix multiplication, $U_{\mathrm{CP}}^{\Delta}(G)$ maximizes $\sum_{e \in E} P_e$ over pseudometrics with $J - 2P \in \mathcal{COP}_N$, and $U_{\mathrm{CAT}}(G)$ further requires $P$ to embed isometrically (modulo distance zero) into a $\mathrm{CAT}(0)$ space. On $C_5$, $U_{\mathrm{CP}}^{\Delta}(C_5) = 25/6$; on the 10-vertex Petersen graph $K(5,2)$, direct evaluation shows $U_{\mathrm{CP}}^{\Delta}(\mathrm{Petersen}) = 25/2 = 12.5$, attained by the two-distance metric $\bar{P} = \frac{5}{6}A + \frac{5}{12}\overline{A}$ (where $A$ and $\overline{A}$ are the adjacency matrices of $K(5,2)$ and its complement), which even satisfies $J - 2\bar{P} \succeq 0$.
2. **Spectral curvature and Anand's five-cycle theorem [OAI26, Ana26].** A November 24, 2026 preprint of OpenAI [OAI26] proves that "Every complete geodesic spectral space $X$ is $\mathrm{CAT}(0)$", implying that the zero-distance quotient of every spectral wire-price pseudometric embeds isometrically into a $\mathrm{CAT}(0)$ space ([Ana26], Theorem 2.3). Using Reshetnyak majorization [Res68] in $\mathrm{CAT}(0)$ spaces, Anand [Ana26] (November 26, 2026) proved a sharp five-point selection inequality and deduced $U_{\mathrm{CAT}}(C_5) = 49/12$, strictly above $\mathrm{MaxCut}(C_5) = 4$ (see also [Zho26b] for all odd cycles $C_k$, giving $k - 1 + \frac{1}{4(k-2)}$). Packing the 12 induced 5-cycles of the Petersen graph with uniform weight $1/4$ (covering each of the 15 edges once), Anand ([Ana26], §6.3) obtained

   $$12 \;\le\; \log_2 \widetilde{\mathrm{R}}_{\mathbb{F}}\bigl(\mathsf{GT}_2(\mathrm{Petersen})\bigr) \;\le\; \frac{49}{4} \;=\; 12.25$$

   (under the same conditional inputs [Zho26, OAI26]), leaving open whether $49/4$ is optimal.
3. **Three-block and small-graph classifications [WCLG26, Tom26, Jia26].** Wang, Cao, Li, and Gao [WCLG26] (November 27, 2026) proved exactness ($\gamma_{\mathbb{F}} = L_3$) for graphs with at most 5 active vertices and for all cycles, and near-exactness when the support becomes bipartite after deleting at most 2 edges; the Petersen graph needs 3 edge deletions (since $\mathrm{MaxCut} = 12$ of 15 edges), and direct enumeration over all $3^{10} = 59{,}049$ three-block partitions confirms $L_3(\mathrm{Petersen}) = 12$. Contemporary December 2026 preprints by Tomar [Tom26] and Jiang [Jia26] analyze six-vertex graphs and selected cycle complements, and Zhou [Zho26b] evaluates $U_{\mathrm{CAT}}$ on cycles and complete graphs; to our knowledge, no prior work determines $U_{\mathrm{CAT}}(\mathrm{Petersen})$ or improves Anand's $49/4$ bound.

### Why Petersen's collapse to $12$ is notable

The five-cycle has $U_{\mathrm{CAT}}(C_5) = 49/12 > 4 = \mathrm{MaxCut}(C_5)$, and as we prove in Section 4 using explicit rational, positive-semidefinite witnesses, imposing Anand's five-cycle inequalities simultaneously on all 12 induced pentagons of $K(5,2)$ (in their graph cyclic orderings) alongside full $\mathcal{COP}_{10}$ still permits edge sum $325/27 \approx 12.037$ under Anand's full longest-side selector and $280/23 \approx 12.174$ under its existential relaxation. By contrast, global four-point $\mathrm{CAT}(0)$ geometry on twelve induced $2K_2$ edge pairs forces $U_{\mathrm{CAT}}(\mathrm{Petersen}) = \mathrm{MaxCut}(\mathrm{Petersen}) = 12$, placing the Petersen graph among the small set of non-bipartite graphs where the flattening lower bound is (conditionally) tight. Moreover, after breaking $S_5$ symmetry to $S_4$ by selecting a lightest complementary matching, the proof needs neither Reshetnyak majorization nor semidefinite programming: it is a single 57-term homogeneous degree-2 integer polynomial identity tested against only one copositive vector.

### Scope and conditionality

We maintain a strict boundary between unconditional and conditional claims:

- **Theorem 1** is an unconditional metric-geometric inequality establishing $U_{\mathrm{CAT}}(\mathrm{Petersen}) = 12$. Its universal Berg–Nikolaev form (Part (a)) is formally verified in Lean 4, and its strengthened 12-pair Berg–Nikolaev and Ptolemy variants (Part (b)) are verified in exact rational arithmetic (and printed in full in Appendix A).
- **Corollary 3** deduces $\widetilde{\mathrm{R}}_{\mathbb{F}}(\mathsf{GT}_n(\mathrm{Petersen})) = n^{12}$ for every field $\mathbb{F}$ and integer $n \ge 2$. The lower bound $n^{12}$ is unconditional and holds in every characteristic. The upper bound is explicitly *conditional* on the unrefereed preprints of Zhou ([Zho26], Lemma 5.1) and OpenAI [OAI26], combined via Strassen's duality as in Anand ([Ana26], §2.2, Lemma 2.1, Eq. (7), Theorems 2.2–2.3): the exact same two conditional inputs on which Anand's $49/4$ bound rests.

---

## 2. Preliminaries, Notation, and Main Results

We fix all notation before stating our theorems.

### The Petersen graph $K(5,2)$

Let $[5] = \{0,1,2,3,4\}$ and let $V = \binom{[5]}{2}$ be the set of 10 unordered pairs from $[5]$. For brevity we write a vertex $\{r,s\} \in V$ as $rs$ (with $r < s$). The *Petersen graph* $G = K(5,2) = (V, E)$ has 15 edges $E = \{\{u, v\} \subset V : u \cap v = \emptyset\}$ and 30 non-edges $\overline{E} = \binom{V}{2} \setminus E$. Its automorphism group is $S_5$, acting naturally on 2-subsets of $[5]$. For any subset $S \subseteq V$, we write $\partial S := \{\{u,v\} \in E : |\{u,v\} \cap S| = 1\}$ for its edge cut and $\delta_S : V \times V \to \{0,1\}$ for its *cut metric*,

$$\delta_S(i, j) \;:=\; \bigl|\mathbf{1}_S(i) - \mathbf{1}_S(j)\bigr|,$$

which vanishes on the diagonal and embeds isometrically into $\{0,1\} \subset \mathbb{R}^1$.

Let $\Delta_{10} := \{x \in \mathbb{R}_{\ge 0}^{V} : \sum_{v \in V} x_v = 1\}$ denote the probability simplex on $V$. For each $m \in \{0,1,2,3,4\}$, define:

- the 4-element maximum independent set $S_m = \{v \in V : m \in v\}$ and its 6-element complement $\overline{S}_m = V \setminus S_m$;
- the 3-edge matching $E_m = \{\{u,v\} \in E : u, v \in \overline{S}_m\}$ of Petersen edges whose endpoints both avoid $m$;
- the rational probability distribution $x^{(m)} \in \Delta_{10}$, supported on all 10 vertices and placing total mass $1/2$ uniformly on $S_m$ and total mass $1/2$ uniformly on $\overline{S}_m$:

  $$x^{(m)}_v \;=\; \begin{cases} 1/8 & \text{if } v \in S_m, \\ 1/12 & \text{if } v \in \overline{S}_m. \end{cases}$$

Because every pair of disjoint 2-subsets of $[5]$ misses a unique element $m \in [5]$, the 15 edges partition disjointly as $E = E_0 \sqcup E_1 \sqcup E_2 \sqcup E_3 \sqcup E_4$ ($|E_m| = 3$). Each bipartition $(S_m, \overline{S}_m)$ has no edges inside $S_m$, exactly 3 edges inside $\overline{S}_m$ (namely $E_m$), and hence $|\partial S_m| = 12 = \mathrm{MaxCut}(K(5,2))$.

### Pseudometrics, copositivity, and four-point $\mathrm{CAT}(0)$ inequalities

A *10-point pseudometric* on $V$ is a function $P : V \times V \to \mathbb{R}$ satisfying $P_{ii} = 0$, $P_{ij} = P_{ji} \ge 0$, and $P_{ik} \le P_{ij} + P_{jk}$ for all $i,j,k \in V$. For an edge $e = \{i,j\} \in E$, we write $P_e := P_{ij}$. Viewing $P$ as a symmetric $10 \times 10$ matrix and letting $J$ denote the $10 \times 10$ all-ones matrix, we write $J - 2P \in \mathcal{COP}_{10}$ if $a^\top (J - 2P) a \ge 0$ for all $a \in \mathbb{R}_{\ge 0}^V$ [Dur10]. Since $P_{ii} = 0$ and $P$ is symmetric, $a^\top P a = 2 \sum_{\{i,j\}} a_i a_j P_{ij}$, so by homogeneity $J - 2P \in \mathcal{COP}_{10}$ is equivalent to

$$x^\top P x \;=\; \sum_{i \in V} \sum_{j \in V} x_i x_j P_{ij} \;\le\; \frac{1}{2} \qquad \forall\, x \in \Delta_{10},$$

and likewise equivalent to Zhou's homogeneous form $4 \sum_{\{i,j\}} a_i a_j P_{ij} \le (\sum_i a_i)^2$ for all $a \in \mathbb{R}_{\ge 0}^V$.

If the zero-distance quotient of $P$ embeds isometrically into a $\mathrm{CAT}(0)$ space, then every quadruple $(a,b,c,d) \in V^4$ obeys two classical four-point inequalities:

1. **Berg–Nikolaev quasilinearization inequality** ([BN08], Corollary 3):

   $$P_{ac}^2 + P_{bd}^2 - P_{ad}^2 - P_{bc}^2 \;\le\; 2\, P_{ab}\, P_{cd}. \tag{1}$$

   (Swapping $c$ and $d$ yields the opposite sign, so quantifying (1) over all quadruples is equivalent to $|P_{ac}^2 + P_{bd}^2 - P_{ad}^2 - P_{bc}^2| \le 2 P_{ab} P_{cd}$; if $P_{ab} = 0$ or $P_{cd} = 0$, both sides vanish.)

2. **Ptolemy inequality** [FLS07]:

   $$P_{ac}\, P_{bd} \;\le\; P_{ab}\, P_{cd} + P_{ad}\, P_{bc}. \tag{2}$$

### Lightest matching and twelve $2K_2$ edge-pair conditions

Given a 10-point pseudometric $P$, let

$$m^* \;\in\; \arg\min_{m \in \{0,1,2,3,4\}} \sum_{e \in E_m} P_e$$

be any index minimizing the weight of the complementary 3-edge matching $E_m$. For each $m \ne m^*$, every edge $\{u,v\} \in E_m$ consists of two disjoint 2-subsets of $[5] \setminus \{m\}$; they partition $[5] \setminus \{m\}$, so exactly one endpoint lies in $S_{m^*}$ and the other lies in $\overline{S}_{m^*}$. Furthermore, any unordered pair of distinct edges $\{\{a,c\}, \{b,d\}\} \subset E_m$ spans an induced $2K_2$ subgraph of $K(5,2)$ (all four remaining pairs $\{a,b\}, \{c,d\}, \{a,d\}, \{b,c\}$ are non-edges). Orienting the endpoints so that $a, b \in S_{m^*}$ and $c, d \in \overline{S}_{m^*}$ gives a well-defined inequality (1) (and (2)), invariant under swapping the two edges $(a,c) \leftrightarrow (b,d)$. Across the four matchings $m \ne m^*$, each contributing $\binom{3}{2} = 3$ pairs, this yields *twelve unordered edge-pair conditions*.

We can now state our main results.

---

### Theorem 1 (Sharp Four-Point $\mathrm{CAT}(0)$ Copositive Bound on the Petersen Graph)

Let $G = K(5,2) = (V, E)$ be the Petersen graph, let $P : V \times V \to \mathbb{R}$ be any 10-point pseudometric on $V$, and let $m^* \in \arg\min_{m \in \{0,1,2,3,4\}} \sum_{e \in E_m} P_e$.

- **(a) Universal Berg–Nikolaev form (Lean 4 verified).** If $P$ satisfies (1) for all $(a,b,c,d) \in V^4$, then

  $$\sum_{e \in E} P_e \;\le\; 24\,(x^{(m^*)})^\top P\, x^{(m^*)}. \tag{3}$$

  If, in addition, $(x^{(m^*)})^\top P\, x^{(m^*)} \le \frac{1}{2}$ (and in particular whenever $J - 2P \in \mathcal{COP}_{10}$), then

  $$\sum_{e \in E} P_e \;\le\; 12. \tag{4}$$

- **(b) Local 12-pair strengthenings (exact-rational verified).** Inequality (3) remains valid if $P$ satisfies *either* the Berg–Nikolaev inequality (1) *or* the Ptolemy inequality (2) solely on the 12 unordered induced $2K_2$ edge pairs $\{\{a,c\}, \{b,d\}\} \subset E_m$ ($m \ne m^*$) oriented with $a, b \in S_{m^*}$ and $c, d \in \overline{S}_{m^*}$. If, in addition, $(x^{(m^*)})^\top P\, x^{(m^*)} \le \frac{1}{2}$ (in particular, whenever $J - 2P \in \mathcal{COP}_{10}$), then (4) holds.

Equality in (3) and (4) is attained by each of the five $\mathbb{R}^1$ (hence $\mathrm{CAT}(0)$) cut metrics $P = \delta_{S_k}$ ($k \in \{0,1,2,3,4\}$). In particular, $U_{\mathrm{CAT}}(\mathrm{Petersen}) = \mathrm{MaxCut}(\mathrm{Petersen}) = 12$.

**Remark 2 (Formal vs. local hypothesis scope).**  
The single 57-term polynomial identity proved in Proposition 4 uses only the 12 local Berg–Nikolaev edge-pair conditions of Part (b). The Lean 4 formalization (`Dec2026Bounds/PetersenCAT0.lean`) exports the explicit minimizer theorem `petersen_cat0_of_min` (and its existential corollary `petersen_cat0_scale_invariant`) under the universal Berg–Nikolaev hypothesis (1), which is what the $\mathrm{CAT}(0)$ embedding supplies for Corollary 3; the local 12-pair Berg–Nikolaev and Ptolemy strengthenings are verified in exact rational arithmetic by `verify_homog_standalone.py`.

---

### Corollary 3 (Exact Asymptotic Rank of the Petersen Graph Tensor — Conditional)

Assume the spectral-duality inputs compiled in Anand ([Ana26], §2.2): namely, Zhou's copositive constraint ([Zho26], Lemma 5.1; [Ana26], Theorem 2.2) and the OpenAI curvature theorem ([OAI26]; [Ana26], Theorem 2.3). Then for every field $\mathbb{F}$ and every integer $n \ge 2$,

$$\widetilde{\mathrm{R}}_{\mathbb{F}}\bigl(\mathsf{GT}_n(\mathrm{Petersen})\bigr) \;=\; n^{12}, \qquad \text{equivalently} \qquad \log_n \widetilde{\mathrm{R}}_{\mathbb{F}}\bigl(\mathsf{GT}_n(\mathrm{Petersen})\bigr) \;=\; 12.$$

**Proof of Corollary 3 from Theorem 1.**  
For the upper bound, Strassen's duality theorem [Str88, WZ26] together with Anand ([Ana26], §2.2, Lemma 2.1 and Eq. (7)) with all edge dimensions equal to $n$ gives

$$\log_n \widetilde{\mathrm{R}}_{\mathbb{F}}\bigl(\mathsf{GT}_n(\mathrm{Petersen})\bigr) \;=\; \max_{\phi \in \Phi_{10,\mathbb{F}}} \sum_{e \in E} P_e^{(\phi)},$$

where each $P^{(\phi)}$ is a 10-point pseudometric on $V$. By [Zho26] (Lemma 5.1), $J - 2P^{(\phi)} \in \mathcal{COP}_{10}$. By [OAI26] ([Ana26], Theorem 2.3), the zero-distance quotient of $P^{(\phi)}$ embeds isometrically into a $\mathrm{CAT}(0)$ space; pulling back Berg–Nikolaev's inequality ([BN08], Corollary 3) along this isometry yields (1) for all $(a,b,c,d) \in V^4$ (including repeated vertices and pairs at distance zero). Applying Theorem 1(a) therefore gives $\sum_{e \in E} P_e^{(\phi)} \le 12$ for every $\phi \in \Phi_{10,\mathbb{F}}$, and hence $\log_n \widetilde{\mathrm{R}}_{\mathbb{F}}(\mathsf{GT}_n(\mathrm{Petersen})) \le 12$.

For the unconditional matching lower bound, flatten $\mathsf{GT}_n(\mathrm{Petersen})$ across the $(4,6)$ bipartition $(S_0, \overline{S}_0)$ into a matrix from $\bigotimes_{v \in S_0} \mathbb{F}^{n^3}$ to $\bigotimes_{v \in \overline{S}_0} \mathbb{F}^{n^3}$ (since $K(5,2)$ is 3-regular). The 12 edges crossing $(S_0, \overline{S}_0)$ contribute an $n^{12} \times n^{12}$ identity matrix $I_{n^{12}}$, while the 3 edges internal to $\overline{S}_0$ (namely $E_0$) contribute a nonzero tensor factor on the $\overline{S}_0$ side alone (the tensor product of three $n \times n$ identity matrices viewed as a vector $w \in (\mathbb{F}^{n^2})^{\otimes 3}$). The resulting flattening is $I_{n^{12}} \otimes w$, whose matrix rank over $\mathbb{F}$ is $n^{12}$ regardless of $\mathrm{char}(\mathbb{F})$ (including when $\mathrm{char}(\mathbb{F}) \mid n$). Taking $k$th Kronecker powers multiplies the flattening rank to $n^{12k}$, so $\mathrm{R}_{\mathbb{F}}(\mathsf{GT}_n(\mathrm{Petersen})^{\otimes k}) \ge n^{12k}$ for all $k \ge 1$, giving $\log_n \widetilde{\mathrm{R}}_{\mathbb{F}}(\mathsf{GT}_n(\mathrm{Petersen})) \ge 12$. $\square$

---

## 3. Proof of Theorem 1: The $S_5 \to S_4$ Reduction and 57-Term Identity

**Proof idea.** Pick any index $m^*$ minimizing the weight of the complementary 3-edge matching $E_m$; by $S_5$ symmetry we may assume $m^* = 0$, giving the four linear inequalities $\sum_{e \in E_m} P_e \ge \sum_{e \in E_0} P_e$ ($m \in \{1,2,3,4\}$). Clearing denominators in (3) defines a strictly positive linear form $M(P) = 288\,(x^{(0)})^\top P\, x^{(0)}$ and the target linear gap $\Gamma(P) = M(P) - 12\sum_{e \in E} P_e$. Multiplying $\Gamma(P)$ by $1104\,M(P)$ produces a homogeneous degree-2 polynomial that expands identically as an $S_4$ symmetrized positive integer combination of 57 manifestly nonnegative terms: 53 products of two triangle inequalities, 3 products of a matching-minimality inequality with a triangle inequality, and a *single* Berg–Nikolaev inequality on one $2K_2$ orbit. Canceling $M(P) > 0$ (and treating $M(P) = 0$ directly) yields $\Gamma(P) \ge 0$.

### 3.1 Symmetry reduction from $S_5$ to $S_4$

Fix a 10-point pseudometric $P$ on $V$ and let $m^* \in \arg\min_{m \in \{0,1,2,3,4\}} \sum_{e \in E_m} P_e$. Let $\sigma_{m^*} \in S_5$ be the transposition swapping $0$ and $m^*$ (with $\sigma_0 = \mathrm{id}$), and define the pulled-back pseudometric $P'(u,v) := P(\sigma_{m^*}(u), \sigma_{m^*}(v))$. Because $\sigma_{m^*}$ is a graph automorphism of $K(5,2)$ mapping $S_0 \mapsto S_{m^*}$ and $E_m \mapsto E_{\sigma_{m^*}(m)}$, we have

$$\sum_{e \in E} P'_e = \sum_{e \in E} P_e, \qquad (x^{(0)})^\top P'\, x^{(0)} = (x^{(m^*)})^\top P\, x^{(m^*)},$$

and $P'$ satisfies the same universal (or local 12-pair) $\mathrm{CAT}(0)$ hypothesis together with the four linear *symmetry-breaking inequalities*

$$\mathrm{sbE}_m(P') \;:=\; \sum_{e \in E_m} P'_e - \sum_{e \in E_0} P'_e \;\ge\; 0, \qquad m \in \{1,2,3,4\}. \tag{5}$$

Thus it suffices to prove $\sum_{e \in E} P_e \le 24\,(x^{(0)})^\top P\, x^{(0)}$ under (5).

The stabilizer $S_4 = \mathrm{Stab}_{S_5}(0)$ (order 24) fixes $S_0$, $\overline{S}_0$, $E_0$, and $x^{(0)}$, acts transitively on $\{\mathrm{sbE}_1, \mathrm{sbE}_2, \mathrm{sbE}_3, \mathrm{sbE}_4\}$, and acts transitively on the 12 unordered induced $2K_2$ edge pairs in $E_1 \cup E_2 \cup E_3 \cup E_4$ (the stabilizer of one unordered pair of edges in $E_1$ has order 2, swapping the two edges while keeping $S_0$ and $\overline{S}_0$ fixed).

### 3.2 The single active curvature term and the 57-term integer identity

Let $p = (P_{ij})_{0 \le i < j < 10} \in \mathbb{R}^{45}$ be the vector of all 45 unordered pair distances. Clearing the denominator of $(x^{(0)})^\top P\, x^{(0)}$ by $288$ defines two homogeneous linear forms in $\mathbb{Z}[p]$:

$$M(P) \;:=\; 288\,(x^{(0)})^\top P\, x^{(0)} \;=\; 9 \sum_{\{i,j\} \subset S_0} P_{ij} \;+\; 4 \sum_{\{i,j\} \subset \overline{S}_0} P_{ij} \;+\; 6 \sum_{i \in S_0,\, j \in \overline{S}_0} P_{ij}, \tag{6}$$

$$\Gamma(P) \;:=\; M(P) - 12 \sum_{e \in E} P_e. \tag{7}$$

Then $\Gamma(P) \ge 0$ is precisely (3), and every one of the 45 coefficients of $M(P)$ lies in $\{4, 6, 9\} \subset \mathbb{Z}_{>0}$.

For distinct vertices $u, v, w \in V$, denote the triangle-inequality slack by

$$\tau(u,v,w) \;:=\; P(u,v) + P(v,w) - P(u,w) \;\ge\; 0.$$

Our single curvature generator is the Berg–Nikolaev polynomial on the representative $2K_2$ pair $\{02,34\}, \{03,24\} \in E_1$ (with $a = 02, b = 03 \in S_0$ and $c = 34, d = 24 \in \overline{S}_0$):

$$T_{57}(P) \;:=\; P(02,24)^2 + P(03,34)^2 + 2\,P(02,03)\,P(24,34) - P(02,34)^2 - P(03,24)^2. \tag{8}$$

Before stating the full identity, evaluating $T_{57}$ on our two canonical benchmark metrics immediately reveals what four-point curvature detects that the copositive-plus-triangle relaxation misses:

- **Cut metric $\delta_{S_0}$:** $P(02,03) = P(24,34) = 0$ while all four crossing pairs have distance $1$, so

  $$T_{57}(\delta_{S_0}) \;=\; 1^2 + 1^2 + 2 \cdot 0 \cdot 0 - 1^2 - 1^2 \;=\; 0.$$

  (In fact, every term in the certificate vanishes on $\delta_{S_0}$, confirming tightness.)
- **Zhou's non-CAT(0) metric $\bar{P} = \frac{5}{6}A + \frac{5}{12}\overline{A}$:** here $\sum_{e\in E}\bar{P}_e = 25/2$ and $J - 2\bar{P} = \frac{5}{6}I + \frac{1}{6}J - \frac{5}{6}A \succeq 0$ (the adjacency eigenvalues $3, 1, -2$ give eigenvalues $0, 0, 5/2$ for $J - 2\bar{P}$). Every non-edge in $T_{57}$ has distance $5/12$ while the two edges have distance $5/6$, yielding

  $$T_{57}(\bar{P}) \;=\; \Bigl(\frac{5}{12}\Bigr)^2 + \Bigl(\frac{5}{12}\Bigr)^2 + 2\Bigl(\frac{5}{12}\Bigr)^2 - \Bigl(\frac{5}{6}\Bigr)^2 - \Bigl(\frac{5}{6}\Bigr)^2 \;=\; \frac{25}{36} - \frac{50}{36} \;=\; -\frac{25}{36} \;<\; 0.$$

  (On the same $2K_2$ pair, the Ptolemy slack $P_{ab}P_{cd} + P_{ad}P_{bc} - P_{ac}P_{bd}$ evaluates to $-25/72 < 0$.)

**Proposition 4 (57-Term Exact Integer Identity).**  
As a polynomial identity in $\mathbb{Z}[p_0, \dots, p_{44}]$,

$$1104\, M(P)\, \Gamma(P) \;=\; \sum_{g \in S_4} \sum_{r=1}^{57} \widetilde{c}_r \, T_r(P \circ g), \tag{9}$$

where $1104 = 46 \times 24$, every integer weight $\widetilde{c}_r = 46 c_r$ is strictly positive, and the 57 homogeneous degree-2 generator polynomials $T_1, \dots, T_{57}$ (summarized in Table 1 and listed completely in Appendix A) consist of 53 products $\tau(u,v,w)\,\tau(u',v',w')$, 3 products $\mathrm{sbE}_1(P)\,\tau(u,v,w)$, and the single Berg–Nikolaev term $T_{57}(P)$ from (8) with weight $c_{57} = 3969/2$ ($\widetilde{c}_{57} = 91{,}287$).

| Term family | Count | $\sum c_r$ (rational) | $\sum \widetilde{c}_r$ ($\times 46$) | Explicit representatives / range of $\widetilde{c}_r$ |
| :--- | ---: | ---: | ---: | :--- |
| $\tau \times \tau$ | 53 | $16{,}155$ | $743{,}130$ | $\widetilde{c}_r \in [207,\; 67{,}539]$ |
| $\mathrm{sbE}_1 \times \tau$ | 3 | $1{,}053$ | $48{,}438$ | $\widetilde{c}_{15} = 3{,}726$: $\mathrm{sbE}_1\,\tau(02,03,24)$; $\widetilde{c}_{22} = 7{,}452$: $\mathrm{sbE}_1\,\tau(03,02,12)$; $\widetilde{c}_{52} = 37{,}260$: $\mathrm{sbE}_1\,\tau(02,01,23)$ |
| Berg–Nikolaev ($2K_2$) | 1 | $3969/2$ | $91{,}287$ | $T_{57}(P)$ on $\{02,34\},\{03,24\} \in E_1$ (Eq. (8)) |
| **Total** | **57** | **$38{,}385/2$** | **$882{,}855$** | $2{,}025$ matrix entries ($1{,}035$ monomials) exact |

*Table 1: Summary of the 57-term $S_4$ symmetrized homogeneous certificate (`exact_homog_288_x1Px1_bn_m14only.json`, scale $1104 = 46 \times 24$) proving $1104\,M(P)\,\Gamma(P) \ge 0$. All 57 terms are printed in full in Appendix A.*

**Proof of Theorem 1 from Proposition 4.**  
Under the $S_4$ reduced hypotheses (triangle inequalities, $\mathrm{sbE}_m(P) \ge 0$ for $m \in \{1,2,3,4\}$, and (1) on the $S_4$ orbit of $\{02,34\},\{03,24\}$, which consists of the 12 unordered induced $2K_2$ edge pairs in $E_1 \cup E_2 \cup E_3 \cup E_4$), every term $T_r(P \circ g)$ on the right-hand side of (9) is nonnegative. Because every $\widetilde{c}_r > 0$, we obtain $1104\,M(P)\,\Gamma(P) \ge 0$. Since $P_{ij} \ge 0$ and every coefficient of $M(P)$ lies in $\{4,6,9\}$, we have $M(P) \ge 0$:

- If $M(P) = 0$, then every $P_{ij} = 0$, so $\Gamma(P) = 0$.
- If $M(P) > 0$, dividing $1104\,M(P)\,\Gamma(P) \ge 0$ by $1104\,M(P) > 0$ yields $\Gamma(P) \ge 0$.

In either case $\Gamma(P) \ge 0$, which is (3). If, in addition, $(x^{(m^*)})^\top P\, x^{(m^*)} \le 1/2$, then (4) follows immediately.

For the Ptolemy variant in Theorem 1(b), an analogous exact homogeneous identity holds with multiplier $\sum_{i<j} P_{ij}$ (common denominator $1388$, 56 $S_4$ orbit terms: 49 $\tau \times \tau$, 3 $P_{ij} \times \tau$, 3 $\mathrm{sbE}_1 \times \tau$, and 1 Ptolemy term on $\{02,34\},\{03,24\}$ with weight $1431/4$), or with multiplier $M(P)$ (common denominator $2302$, 57 terms, single Ptolemy weight $3969/2$).

Finally, for any $k \in \{0,1,2,3,4\}$, the cut metric $\delta_{S_k}$ embeds isometrically into $\{0,1\} \subset \mathbb{R}^1$ (which is $\mathrm{CAT}(0)$), has $\sum_{e \in E} \delta_{S_k}(e) = |\partial S_k| = 12$ (with unique minimizer $m^* = k$), and satisfies

$$x^\top \delta_{S_k} x \;=\; 2\, s(1-s) \;\le\; \frac{1}{2} \qquad \Bigl(s := \sum_{v \in S_k} x_v \in [0,1]\Bigr)$$

for every $x \in \Delta_{10}$, with equality at $x = x^{(k)}$ ($s = 1/2$). Hence $\delta_{S_k}$ satisfies all hypotheses and attains equality in both (3) and (4). $\square$

**Remark 5 (Necessity of the $\mathrm{CAT}(0)$ hypothesis and equality characterization).**  
Without the four-point $\mathrm{CAT}(0)$ term, the 360 triangle inequalities and the five test vectors $x^{(0)}, \dots, x^{(4)}$ alone admit an LP optimum of $240/19 \approx 12.6316$, and even full copositivity permits Zhou's $25/2 = 12.5$. Thus the $\mathrm{CAT}(0)$ hypothesis is strictly load-bearing. While every numerical optimization restart under Berg–Nikolaev or Ptolemy constraints saturated at the five cut metrics $\delta_{S_k}$, we do not claim a formal uniqueness proof ruling out hypothetical non-cut $\mathrm{CAT}(0)$ equality cases; neither Theorem 1 nor Corollary 3 requires uniqueness.

---

## 4. Why Induced Five-Cycle Bounds Stop Above $12$

A natural question is whether the gap $[12, 49/4]$ could instead be closed by applying Anand's five-point selection inequality ([Ana26], Theorem 1.1) simultaneously across all 12 induced 5-cycles of the Petersen graph, coupled with global copositivity in $\mathcal{COP}_{10}$. We prove via two explicit, exact rational witnesses that this route cannot reach $12$ when the pentagon inequalities are imposed in the graph cyclic orderings.

For an induced 5-cycle $C = (v_0, v_1, v_2, v_3, v_4)$ of $K(5,2)$ (ordered cyclically along its five Petersen edges), let

$$\Sigma_{\mathrm{edge}}(C) := \sum_{t=0}^{4} P(v_t, v_{t+1}), \qquad \Sigma_{\mathrm{chord}}(C) := \sum_{t=0}^{4} P(v_t, v_{t+2}), \qquad r_C(u) := \sum_{v \in C} P(u, v)$$

(indices modulo 5). In Anand's labeling ([Ana26], Theorem 1.1, with $z_k = v_{2k \bmod 5}$), the five chords $\{v_t, v_{t+2}\}$ are the sides and the five Petersen edges $\{v_t, v_{t+1}\}$ are the diagonals, and the vertex opposite the chord $\{v_t, v_{t+2}\}$ is $v_{t+1}$. Anand's *full longest-side selector* asserts that for *every* chord $\{v_t, v_{t+2}\}$ attaining $\max_j P(v_j, v_{j+2})$,

$$\Sigma_{\mathrm{edge}}(C) + r_C(v_{t+1}) \;\le\; 3\,\Sigma_{\mathrm{chord}}(C). \tag{10}$$

Weakening (10) to require that *some* vertex $u \in C$ satisfy

$$\Sigma_{\mathrm{edge}}(C) + r_C(u) \;\le\; 3\,\Sigma_{\mathrm{chord}}(C) \tag{11}$$

gives the *existential five-cycle relaxation*. (Anand's inequality holds for every cyclic ordering of five $\mathrm{CAT}(0)$ points; here we test the 12 induced pentagons in their graph orderings.)

**Proposition 6 (Exact Rational Obstructions to Induced Five-Cycle Bounds).**

- **(a) Full longest-side selector.** Define the two-distance matrix $P^{(A)}$ on $V$ by $P^{(A)}_{ij} = 65/81$ for $\{i,j\} \in E$ and $P^{(A)}_{ij} = 35/81$ for $\{i,j\} \in \overline{E}$ ($P^{(A)}_{ii} = 0$). Then $P^{(A)}$ is a 10-point metric, satisfies $J - 2P^{(A)} \succeq 0$ (hence $J - 2P^{(A)} \in \mathcal{COP}_{10}$), satisfies Anand's full longest-side selector (10) with equality on every one of the 12 induced 5-cycles, and achieves

  $$\sum_{e \in E} P^{(A)}_e \;=\; \frac{325}{27} \;\approx\; 12.0370 \;>\; 12.$$

- **(b) Existential five-cycle relaxation.** Partition $V$ into

  $$V_1 = \{04,14,24,34\}, \qquad V_2 = \{01,02,12\}, \qquad V_3 = \{03,13,23\},$$

  and define a symmetric integer distance matrix $D$ with zero diagonal by setting $D_{ij} = 8$ for distinct vertices in the same group; $D_{ij} = 35$ (intersecting) or $43$ (disjoint) between $V_1$ and $V_2 \cup V_3$; and $D_{ij} = 16$ (intersecting) or $24$ (disjoint) between $V_2$ and $V_3$. Set $P^{(B)} := \frac{10}{483} D$. Then $P^{(B)}$ is a 10-point metric, satisfies $J - 2P^{(B)} \succeq 0$ (hence $J - 2P^{(B)} \in \mathcal{COP}_{10}$), satisfies the existential relaxation (11) on all 12 induced 5-cycles, and achieves

  $$\sum_{e \in E} P^{(B)}_e \;=\; \frac{280}{23} \;\approx\; 12.1739 \;>\; 12.$$

**Proof.**  
For (a), all 360 triangle inequalities hold since $35/81 + 35/81 = 70/81 \ge 65/81$. On every induced 5-cycle $C$ and every $u \in C$, we have $\Sigma_{\mathrm{edge}}(C) = 325/81$, $\Sigma_{\mathrm{chord}}(C) = 175/81$, and $r_C(u) = 2(65/81) + 2(35/81) = 200/81$, so $\Sigma_{\mathrm{edge}}(C) + r_C(u) = 525/81 = 3\,\Sigma_{\mathrm{chord}}(C)$ with equality for all five vertices. Moreover, $J - 2P^{(A)} = \frac{70}{81}I + \frac{11}{81}J - \frac{60}{81}A$ has exact eigenvalues $0$ (multiplicity 1), $10/81$ (multiplicity 5), and $190/81$ (multiplicity 4), so $J - 2P^{(A)} \succeq 0$. The edge sum is $15 \cdot 65/81 = 325/27$.

For (b), direct inspection confirms all 360 triangle inequalities and that $\sum_{e \in E} D_e = 588$, giving $\sum_{e \in E} P^{(B)}_e = 5880/483 = 280/23$. On every induced 5-cycle $C$, at least one vertex satisfies (11) with equality (under the stronger selector (10), each pentagon has two tied longest chords whose opposite vertices have slacks $0$ and $-80/483$, so $P^{(B)}$ separates (11) from (10)). Finally, $H := 483J - 20D = 483(J - 2P^{(B)})$ has exact integer characteristic polynomial

$$\det(tI - H) \;=\; t^5\,(t - 2910)\,(t - 480)^2\,(t^2 - 960t + 76800),$$

whose roots $0, 480, 480 \pm 160\sqrt{6}, 2910$ are all nonnegative; hence $J - 2P^{(B)} \succeq 0$. (Moreover, the probability vector $x$ assigning $9/80$ to $V_1$ and $11/120$ to $V_2 \cup V_3$ satisfies $Hx = 0$, certifying that the unscaled matrix $D/48$ attains $\sum_{e \in E}(D/48)_e = 49/4$ with $\max_{x \in \Delta_{10}} x^\top(D/48)x = 161/320$.) $\square$

Numerically, solving the existential five-cycle MILP (`exp2_c5_disjunction.py`, HiGHS) with only the 6 copositive vectors ($\frac{1}{10}\mathbf{1}$ and $x^{(0)},\dots,x^{(4)}$) and $P_{ij} \le 1$ yields a feasible objective of $903/73 \approx 12.3699$ (reported numerically optimal by HiGHS); adding Anand's 60 five-cycle extremal test vectors $x_{C,u}$ lowers the exact optimum to $49/4$ (upper bound by Anand's per-cycle inequality, attained by $D/48$).

### Four-vertex orbit analysis and RLT/Shor hierarchy

To identify which four-point $\mathrm{CAT}(0)$ constraints break the 5-cycle barrier, we decomposed the $\binom{10}{4} = 210$ four-vertex subsets of $K(5,2)$ into their six $S_5$ orbits:

$$I_4\;(5), \qquad K_{1,3}\;(10), \qquad 2K_2\;(15), \qquad K_2+2K_1\;(60), \qquad P_3+K_1\;(60), \qquad P_4\;(60).$$

Sweeping each single orbit under the 6 copositive test vectors, all 360 triangle inequalities, and the **Ptolemy** inequality (2) (`exp3_orbits_and_proof.py`) revealed a sharp dichotomy: $I_4$, $K_{1,3}$, $K_2+2K_1$, and $P_3+K_1$ each left the numerical maximum at Zhou's $12.5$, whereas the 15-element orbit $2K_2$ alone (and likewise the 60-element orbit $P_4$) collapsed it to $12.0000000$. By contrast, under the **Berg–Nikolaev** inequality (1), the $K_2+2K_1$ orbit already strictly excludes $12.5$: on the one-edge quartet $(01,02,23,03)$, Zhou's $\bar{P}$ has Berg–Nikolaev slack $-25/144 < 0$, and on any linear combination $P = \sum_{k=0}^4 w_k \delta_{S_k}$ (forced whenever the uniform mass test and all 60 edge-triangles are tight at $12.5$), that quartet has Berg–Nikolaev slack $-4w_2 w_3$, forcing $P$ to be a multiple of a single cut metric and hence bounded by $12$.

Passing to the degree-2 Reformulation–Linearization Technique (RLT) and Shor SDP hierarchy clarifies why the $S_5 \to S_4$ reduction is decisive:

- In the *$S_5$ invariant* moment relaxation (22 parameters), pure RLT with $2K_2$ Ptolemy yields $12.0842$ (already strictly below $49/4$), Shor + RLT yields $12.0770$, and Shor + full RLT + all Ptolemy + all Berg–Nikolaev stops at $12.0655$.
- Breaking $S_5$ to $S_4$ via $E_0 \le E_m$ ($m \in \{1,2,3,4\}$) collapses the *pure RLT linear program* (with zero PSD cone and only the single copositive vector $x^{(0)}$) directly to $12.0000000000$, yielding the exact 57-term identity of Proposition 4.

---

## 5. Formal Verification in Lean 4 and Reproducibility

### Lean 4 kernel verification

Theorem 1(a) is formally verified in Lean 4 (`v4.36.0`, Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) in `Dec2026Bounds/PetersenCAT0.lean`, exporting four theorems:

- `petersen_cat0_of_min` (explicit minimizer $m^*$ form of (3) under universal (1));
- `petersen_cat0_scale_invariant` (existential $\exists m$ form of (3));
- `petersen_cat0_five_vectors_le_twelve` ((4) assuming only the five vectors $x^{(0)}, \dots, x^{(4)}$);
- `petersen_cat0_copositive_le_twelve` ((4) under full $J - 2P \in \mathcal{COP}_{10}$).

To discharge the $45 \times 45$ polynomial identity (9) inside the Lean kernel without `native_decide` or custom axioms, sparse degree-2 integer polynomials are represented as depth-11 binary radix trees (`IntTree`) with structurally recursive merges. The $S_4$ symmetrization is factored into four exact subgroup-coset steps,

$$S_4 \;=\; \langle (1\,2)\rangle \cdot \langle (3\,4)\rangle \cdot \langle (1\,3)(2\,4)\rangle \cdot \langle (1\,2\,3)\rangle,$$

implemented via depth-6 `NatTree` lookup tables for the five non-identity permutations $(1\,2)$, $(3\,4)$, $(1\,3)(2\,4)$, $(1\,2\,3)$, and $(1\,3\,2)$ (the last two acting in the order-3 coset factor). This expands the 57 certificate terms through $268 \to 389 \to 568 \to 937$ nonzero monomials until matching $1104\,M(P)\,\Gamma(P)$. Steps `step0_eq`–`step2_eq` run within default heartbeat limits, while the three largest `decide` checks (`step3_eq`, `step4a_eq`, `step4b_eq`) set `set_option maxHeartbeats 1000000`. The harness `Verify.lean` uses `#guard_msgs` on `#print axioms` to confirm that every exported theorem depends solely on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, zero `admit`, and zero `native_decide`.

### Exact rational verification and reproduction

Theorem 1(b) (covering both the 12-pair Berg–Nikolaev certificate with `lcm_den = 46`, 57 terms, and the 12-pair Ptolemy certificates with `lcm_den = 1388`, 56 terms, and `lcm_den = 2302`, 57 terms) is independently verified in pure Python standard-library exact rational arithmetic (`fractions.Fraction`) by `petersen-rank/verify_homog_standalone.py`, checking all $45 \times 45 = 2{,}025$ symmetric matrix entries ($1{,}035$ distinct degree-2 monomials) with zero floating-point operations. From the companion artifact root, the Lean 4 formalization, all four homogeneous rational certificates, and the exact rational witnesses of Section 4 are reproduced by:

```bash
lake -d lean build Dec2026Bounds Verify
python petersen-rank/verify_homog_standalone.py
python petersen-rank/verify_c5_witnesses.py
```

The Lean build exits with code 0 and zero warnings (passing all `#guard_msgs` axiom checks); `verify_homog_standalone.py` prints `[PASS 2025/2025 EXACT]` for all four JSON certificate files, and `verify_c5_witnesses.py` independently verifies Witnesses A and B (including exact characteristic polynomials, all 360 triangles, and all 12 pentagon selectors) together with the $K_2+2K_1$ Berg–Nikolaev calculation (run without `-O`). Companion code, Lean 4 sources, and JSON certificates are publicly archived at https://github.com/Aargau/petersen-asymptotic-rank.

---

## 6. AI Contributions and Workflow

To provide a transparent account of how this paper was developed, we document the roles of the human author and the AI systems used across exploration, verification, and writing:

- **Human direction and responsibility (Justin Bronder):** Selected the problem (closing Anand's $[12, 49/4]$ Petersen gap), set the research and verification standards (requiring exact rational/integer certificates, standalone Lean 4 kernel verification without `native_decide`, and an explicit separation between the unconditional metric theorem and the conditional tensor-rank corollary), directed the multi-model workflow, reviewed the mathematical statements and manuscript, and takes sole responsibility for all claims and any remaining errors.
- **Exploratory optimization, certificate extraction, formalization, and drafting (Google Gemini Carbon via Antigravity):** Executed the numerical MILP, SDP, and degree-2 RLT sweeps that diagnosed the induced five-cycle obstruction (Section 4), identified the active $2K_2$ four-point orbit and the decisive $S_5 \to S_4$ matching-minimality reduction, extracted the exact rational 57-term Berg–Nikolaev and 56/57-term Ptolemy certificates and exact PSD Witnesses A and B, implemented the `IntTree`/`NatTree` Lean 4 formalization (`PetersenCAT0.lean`) and standalone Python verifiers, and produced the initial manuscript drafts.
- **Independent blind adversarial auditing (OpenAI Astra 6.2 / `gpt-6.2-astra` via Codex and Anthropic Claude Mythos 5.2 via `Claude Code`):** Audited the Lean 4 specification and proof, the standalone exact-rational Python verifiers, the prior-art citations, and the manuscript in isolated read-only sessions without visibility into one another's reports. These audits flagged scope-boundary issues (explicitly marking Corollary 3 conditional on `[Zho26, OAI26]` and separating the universal Lean hypothesis from the local 12-pair rational certificates), citation precision issues, and witness-checker gaps, all of which were resolved prior to completion.

**Verification methodology.** Numerical solvers (LP, MILP, and SDP) were used strictly for discovery and never as part of any proof. Every mathematical claim rests either on a Lean 4 kernel proof checked under standard axioms (`[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`), on an exact zero-float rational identity in Python (`fractions.Fraction`) whose full 57-term expansion is printed in Appendix A, or on explicit closed-form algebra checked directly. Cross-model AI audits were used as an error-finding mechanism and are not a substitute for formal kernel verification or human peer review.

---

## Appendix A. Complete 57-Term Homogeneous Certificate

The table below prints all 57 generator terms $T_r(P)$ and positive integer weights $\widetilde{c}_r = 46 c_r$ of `exact_homog_288_x1Px1_bn_m14only.json` satisfying Proposition 4:

$$1104\,M(P)\,\Gamma(P) \;=\; \sum_{g \in S_4} \sum_{r=1}^{57} \widetilde{c}_r\, T_r(P \circ g),$$

where $\tau(u,v,w) := P(u,v) + P(v,w) - P(u,w)$, $\mathrm{sbE}_1 := P(02,34) + P(03,24) + P(04,23) - P(12,34) - P(13,24) - P(14,23)$, and $T_{57}(P)$ is given by (8). The total integer weight is $\sum_{r=1}^{57} \widetilde{c}_r = 882{,}855$.

For the Ptolemy variants of Theorem 1(b), the companion file `exact_homog_sum_All_ptolemy_m14only.json` (multiplier $\sum_{i<j} P_{ij}$, common denominator $1388$, 56 terms) replaces $T_{57}$ with the single Ptolemy polynomial $P(02,03)P(24,34) + P(02,24)P(03,34) - P(02,34)P(03,24)$ of rational weight $1431/4$, accompanied by 49 $\tau \times \tau$ terms, 3 $P_{ij}\times \tau$ terms (weights $8346/347$, $17613/347$, $35790/347$), and 3 $\mathrm{sbE}_1 \times \tau$ terms (weights $63/2$, $126$, $144$). A second Ptolemy certificate (`exact_homog_288_x1Px1_ptolemy_m14only.json`, multiplier $M(P)$, common denominator $2302$, 57 terms) uses the same Ptolemy term with weight $3969/2$.

| $r$ | $\widetilde{c}_r$ | $T_r(P)$ | $r$ | $\widetilde{c}_r$ | $T_r(P)$ |
| ---: | ---: | :--- | ---: | ---: | :--- |
| 1 | 207 | $\tau(01,02,13)\,\tau(04,02,23)$ | 30 | 9,081 | $\tau(01,12,34)\,\tau(13,34,24)$ |
| 2 | 249 | $\tau(13,12,24)\,\tau(14,12,23)$ | 31 | 9,315 | $\tau(01,13,02)\,\tau(13,23,24)$ |
| 3 | 255 | $\tau(02,01,13)\,\tau(02,01,34)$ | 32 | 9,828 | $\tau(01,12,13)\,\tau(12,23,34)$ |
| 4 | 408 | $\tau(01,23,24)\,\tau(13,12,24)$ | 33 | 11,001 | $\tau(02,01,13)\,\tau(13,12,23)$ |
| 5 | 642 | $\tau(01,12,23)\,\tau(12,14,34)$ | 34 | 12,714 | $\tau(01,02,12)\,\tau(03,01,14)$ |
| 6 | 657 | $\tau(02,01,13)\,\tau(02,23,34)$ | 35 | 13,041 | $\tau(02,01,13)\,\tau(02,12,34)$ |
| 7 | 996 | $\tau(01,23,24)\,\tau(13,23,24)$ | 36 | 13,089 | $\tau(01,12,13)\,\tau(12,14,34)$ |
| 8 | 1,740 | $\tau(01,02,13)\,\tau(03,02,24)$ | 37 | 15,345 | $\tau(02,01,13)\,\tau(14,01,23)$ |
| 9 | 1,740 | $\tau(02,01,13)\,\tau(03,01,24)$ | 38 | 15,864 | $\tau(01,02,03)\,\tau(01,02,23)$ |
| 10 | 2,634 | $\tau(01,02,12)\,\tau(04,03,13)$ | 39 | 15,891 | $\tau(02,01,13)\,\tau(04,01,23)$ |
| 11 | 2,691 | $\tau(01,02,03)\,\tau(01,04,34)$ | 40 | 16,863 | $\tau(02,01,13)\,\tau(14,01,24)$ |
| 12 | 3,201 | $\tau(01,02,13)\,\tau(14,13,24)$ | 41 | 17,031 | $\tau(02,01,13)\,\tau(03,04,12)$ |
| 13 | 3,669 | $\tau(01,23,24)\,\tau(12,23,34)$ | 42 | 17,346 | $\tau(01,02,03)\,\tau(12,23,14)$ |
| 14 | 3,669 | $\tau(01,23,24)\,\tau(13,34,24)$ | 43 | 18,459 | $\tau(02,01,13)\,\tau(13,03,23)$ |
| 15 | 3,726 | $\mathrm{sbE}_1\,\tau(02,03,24)$ | 44 | 19,374 | $\tau(01,13,02)\,\tau(14,13,23)$ |
| 16 | 3,918 | $\tau(02,01,13)\,\tau(14,12,24)$ | 45 | 25,377 | $\tau(02,01,13)\,\tau(02,24,13)$ |
| 17 | 4,167 | $\tau(01,23,24)\,\tau(12,13,34)$ | 46 | 28,239 | $\tau(01,13,02)\,\tau(01,02,23)$ |
| 18 | 4,416 | $\tau(01,12,34)\,\tau(12,13,34)$ | 47 | 29,187 | $\tau(02,01,13)\,\tau(01,14,13)$ |
| 19 | 4,752 | $\tau(02,01,13)\,\tau(23,01,24)$ | 48 | 31,029 | $\tau(02,01,13)\,\tau(01,34,13)$ |
| 20 | 6,426 | $\tau(02,01,13)\,\tau(12,04,23)$ | 49 | 33,534 | $\tau(01,02,13)\,\tau(01,13,34)$ |
| 21 | 7,017 | $\tau(01,12,02)\,\tau(13,34,24)$ | 50 | 34,476 | $\tau(01,02,12)\,\tau(02,01,12)$ |
| 22 | 7,452 | $\mathrm{sbE}_1\,\tau(03,02,12)$ | 51 | 35,667 | $\tau(01,12,02)\,\tau(14,13,23)$ |
| 23 | 7,602 | $\tau(02,01,13)\,\tau(13,34,24)$ | 52 | 37,260 | $\mathrm{sbE}_1\,\tau(02,01,23)$ |
| 24 | 7,686 | $\tau(02,01,13)\,\tau(14,02,24)$ | 53 | 37,908 | $\tau(02,01,13)\,\tau(02,12,13)$ |
| 25 | 7,836 | $\tau(01,12,13)\,\tau(12,13,34)$ | 54 | 38,559 | $\tau(02,01,13)\,\tau(02,34,13)$ |
| 26 | 8,115 | $\tau(01,12,02)\,\tau(12,13,34)$ | 55 | 57,132 | $\tau(02,01,13)\,\tau(02,04,13)$ |
| 27 | 8,190 | $\tau(01,12,23)\,\tau(14,34,23)$ | 56 | 67,539 | $\tau(01,02,13)\,\tau(03,13,14)$ |
| 28 | 8,421 | $\tau(02,01,13)\,\tau(23,02,24)$ | 57 | 91,287 | $T_{57}(P)\;(\mathrm{BN})$ |
| 29 | 8,937 | $\tau(02,01,13)\,\tau(01,24,12)$ | | | |

---

## References

- **[ADVW25]** J. Alman, R. Duan, V. Vassilevska Williams, Y. Xu, Z. Xu, and R. Zhou, *More asymmetry yields faster matrix multiplication*, in *Proc. 36th Annual ACM-SIAM Symposium on Discrete Algorithms (SODA)* (2025), `arXiv:2404.16349`.
- **[AvdBZ26]** A. Amanov, M. van den Berg, and J. Zuiddam, *Multiplying matrices via polynomials: exposition and barriers*, `arXiv:2610.30054` (October 21, 2026).
- **[Ana26]** E. Anand, *The Asymptotic Rank of the Five-Cycle Tensor*, `arXiv:2611.36285v1` (November 26, 2026).
- **[BN08]** I. D. Berg and I. G. Nikolaev, *Quasilinearization and curvature of Aleksandrov spaces*, Geometriae Dedicata **133** (2008), 195–218, doi:`10.1007/s10711-008-9243-3`.
- **[CVZ19]** M. Christandl, P. Vrana, and J. Zuiddam, *Asymptotic tensor rank of graph tensors: beyond matrix multiplication*, Computational Complexity **28**(1) (2019), 57–111.
- **[CW90]** D. Coppersmith and S. Winograd, *Matrix multiplication via arithmetic progressions*, Journal of Symbolic Computation **9**(3) (1990), 251–280.
- **[Dur10]** M. Dür, *Copositive programming – a survey*, in *Recent Advances in Optimization and its Applications in Engineering*, Springer (2010), 3–20.
- **[FLS07]** T. Foertsch, A. Lytchak, and V. Schroeder, *Nonpositive curvature and the Ptolemy inequality*, International Mathematics Research Notices **2007**, no. 22, rnm100; Erratum: ibid. **2007**, no. 24, rnm160.
- **[Jia26]** W. Jiang, *Graph tensor asymptotic rank manuscripts*, GitHub repository https://github.com/WenJ234/graph-tensor-asymptotic-rank (December 2026).
- **[OAI26]** OpenAI, *Euclidean geometry in the asymptotic spectrum of tensors*, Preprint, November 24, 2026, commit `3344da59991ed94f9ba711217b29c1d760badfa6`, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/curvature.tex.
- **[Pas26]** R. Pass, *Matrix multiplication from polynomial packings: a constructive and elementary proof of $\omega \le 9/4$*, `arXiv:2610.28627` (October 2026).
- **[Res68]** Yu. G. Reshetnyak, *Non-expansive maps in a space of curvature no greater than $K$*, Siberian Mathematical Journal **9** (1968), 683–689.
- **[Str88]** V. Strassen, *The asymptotic spectrum of tensors*, Journal für die reine und angewandte Mathematik **384** (1988), 102–152.
- **[Tom26]** T. S. Tomar, *Euclidean prices for tensors and graphs*, Hexagon preprint `hexagon:2612.00226v2`, https://hexagonmath.org/2612.00226v2 (December 2026).
- **[WCLG26]** Z. Wang, Y. Cao, H. Li, and X.-S. Gao, *Three-Block Bounds for the Asymptotic Rank of Weighted Graph Tensors*, `arXiv:2611.37796` (November 27, 2026).
- **[WZ26]** A. Wigderson and J. Zuiddam, *Asymptotic spectra: theory, applications, and extensions*, Bulletin of the American Mathematical Society **63** (2026), 199–331.
- **[Zho26]** H. Zhou, *Asymptotic rank of weighted graph tensors via completely positive bounds*, `arXiv:2610.34273v3` (November 11, 2026).
- **[Zho26b]** H. Zhou, *Asymptotic Spectral Geometry and the Complexity of Tensors*, `arXiv:2611.38525v2` (December 2, 2026).
