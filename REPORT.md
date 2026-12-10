# FORM-20408: Asymmetry of 2-Step Transit Probabilities in the Two-Coloured Torus

**Status:** `SOLVED_PART` (Completely resolves Section 6 of arXiv:2310.18163 for $k = 3$ by proving $\mathcal{P}(T^3) = C_3$, and proves the universal upper bound $\mathcal{P}(T^k) \subseteq C_k$ for all dimensions $k \ge 1$ and all finite tori $T_n^k$; strictly disjoint from PR `#1123` which excluded the 4D vertex $(5/8, 25/64)$ from $\mathcal{P}(T^4)$.)

## 1. Source Problem and Literature Audit

### 1.1 Verbatim Problem Statement

From Section 6 ("Asymmetry of transition probabilities in the two-coloured torus", Ron Gray and Robert Johnson) of *A collection of open problems in celebration of Imre Leader's 60th birthday*, arXiv:2310.18163 (October 2023):

> Let $\mathbb{T}_n^k$ denote the graph of the $k$-dimensional discrete torus, i.e. the graph with vertex-set $\mathbb{Z}_n^k$, where $x$ is joined to $x \pm e_i$ for all $i \in [k]$ and all $x \in \mathbb{Z}_n^k$, with $e_i$ denoting the unit vector in the $i$th direction, as usual. Take a red-blue colouring of the vertices of $\mathbb{T}_n^k$ with an equal number of vertices in each colour. Let $p_R$ be the probability that a random walk starting from a random red vertex stays within the red class for at least two steps, and let $p_B$ be the corresponding probability for blue. For which pairs $(x, y) \in [0, 1]^2$ is there such a colouring with $(p_R, p_B) = (x, y)$?
>
> In [GJ] it is shown that for $k = 2$ the answer is essentially (once the appropriate large $n$ limit has been defined) the convex hull of the set:
> $$
> \left\{(0,0),\left(\frac{1}{2},\frac{1}{4}\right),\left(\frac{3}{4},\frac{9}{16}\right),\left(\frac{1}{4},\frac{1}{2}\right),\left(\frac{9}{16},\frac{3}{4}\right),(1,1)\right\}
> $$
> Our main question is: what happens for $k \ge 3$? A tentative conjecture is that the answer is the convex hull of the set:
> $$
> \left\{(0,0)\right\} \cup \left\{\left(\frac{l}{2k}, \frac{l^2}{(2k)^2}\right) : k \le l \le 2k\right\} \cup \left\{\left(\frac{l^2}{(2k)^2}, \frac{l}{2k}\right) : k \le l \le 2k\right\}.
> $$

### 1.2 Literature Audit (through December 2026)

1. Gray and Johnson's full paper, *Asymmetry of 2-step transit probabilities in 2-coloured regular graphs*, arXiv:2307.06054 (revised June 2025; published in *Discrete Mathematics*, Vol. 348, 2025, 114645), proves the $k = 2$ case via a 100-line ad-hoc auxiliary bipartite graph argument (Theorem 9) and explicitly leaves $k \ge 3$ open (Section 5, Question 1):
   - For $k = 3$, Gray and Johnson proved the lower bound $C_3 \subseteq \mathcal{P}(T^3)$ using independent exact $r$-covers of $\mathbb{Z}^3$ for $r \in \{0, 1, 2, 3, 6\}$, and noted: "For $m = 3$, Theorem 4 shows that this set is certainly contained in $\mathcal{P}(T^3)$ but the true answer may have additional extreme points. For $m \ge 4$, we are missing both constructions and non-existence results."
   - They also proved that the points $(l/(2k), l^2/(2k)^2)$ for $1 \le l \le k - 1$ do not lie in $\mathcal{P}(T^k)$, without obtaining any quantitative linear bound separating $\mathcal{P}(T^k)$ from those points.
2. Hou Tin Chau ("Graphs with independent exact $r$-covers for all $r$", arXiv:2501.05854, 2025) resolved a different question from Gray and Johnson (existence of finite $d$-regular graphs containing independent exact $r$-covers for all $0 \le r \le d$), not the torus question $\mathcal{P}(T^k)$.
3. In `Okidoki9903/unsolved-science` PR `#1123` (merged 30 November 2026), `aghilliotti` excluded the proposed 4D vertex $(5/8, 25/64)$ from $\mathcal{P}(T^4)$ (showing $C_4 \not\subseteq \mathcal{P}(T^4)$ and excluding independent exact $r$-covers when $2m + r$ is prime, including $(m, r) = (4, 3)$).
4. No prior proof of $2 p_B \ge p_R$ on $T_n^k$ for $k \ge 3$, nor of the universal upper bound $\mathcal{P}(T^k) \subseteq C_k$ for all $k \ge 1$, nor of $\mathcal{P}(T^3) = C_3$, exists in the literature through December 2026.

## 2. Main Results

Let $C_k \subseteq [0, 1]^2$ denote the conjectured convex hull:

$$
C_k := \mathrm{conv}\left(\{(0,0)\} \cup \left\{\left(\frac{l}{2k}, \frac{l^2}{(2k)^2}\right) : k \le l \le 2k\right\} \cup \left\{\left(\frac{l^2}{(2k)^2}, \frac{l}{2k}\right) : k \le l \le 2k\right\}\right).
$$

For any 2-colouring $\mathrm{col} : (\mathbb{Z}/n\mathbb{Z})^k \to \{\text{Red}, \text{Blue}\}$ with colour classes $R, B$, let $r(v)$ (resp. $b(v)$) be the number of same-colour neighbours of $v \in R$ (resp. $v \in B$) among the $2k$ steps $v \pm e_i$ ($1 \le i \le k$). For $n \ge 3$, these $2k$ neighbours are pairwise distinct (`step_injective`). Counting 2-step walks by their middle vertex gives

$$
p_R = \frac{1}{|R|(2k)^2} \sum_{v \in R} r(v)^2, \qquad p_B = \frac{1}{|B|(2k)^2} \sum_{v \in B} b(v)^2.
$$

### Theorem 1 (Exact 1D + 4-Cycle Decomposition Identity)

For **every** dimension $k \ge 1$, **every** $n \ge 1$, and **every** 2-colouring $\mathrm{col}$ of $T_n^k$ (not necessarily balanced), define

$$
\Delta(\mathrm{col}) := \sum_{v \in B} 2\, b(v)(b(v) - k) + \sum_{v \in R} r(v)(2k - r(v)).
$$

Then $\Delta(\mathrm{col})$ decomposes identically as a sum of pointwise nonnegative local terms:

$$
\Delta(\mathrm{col}) = \sum_{i=1}^k \sum_{v \in T_n^k} \Delta_{\mathrm{1D}}(v, i) + \sum_{1 \le i < j \le k} \sum_{v \in T_n^k} f_Q(v, i, j) \ge 0,
$$

where:

- $\Delta_{\mathrm{1D}}(v, i) := 4 \cdot \mathbf{1}[v - e_i, v, v + e_i \in B] + 2 \cdot \mathbf{1}[v - e_i \in B,\; v, v + e_i \in R] \ge 0$, and
- on each canonical 4-cycle $Q(v, i, j) = (v, v + e_i, v + e_i + e_j, v + e_j)$,
  $$
  f_Q(v, i, j) := 4\, (\text{blue corners of } Q) - 2\, (\text{blue edges of } Q) + 2\, (\text{red edges of } Q) - 2\, (\text{red corners of } Q) \ge 0.
  $$

Checking all 6 symmetry classes of 2-colourings of a 4-cycle confirms $f_Q \ge 0$ unconditionally:

| 4-cycle pattern | Blue corners | Blue edges | Red edges | Red corners | $f_Q$ |
| :--- | :---: | :---: | :---: | :---: | :---: |
| `RRRR` | 0 | 0 | 4 | 4 | `0` |
| `RRRB` | 0 | 0 | 2 | 1 | `+2` |
| `RRBB` (adjacent) | 0 | 1 | 1 | 0 | `0` |
| `RBRB` (opposite) | 0 | 0 | 0 | 0 | `0` |
| `RBBB` | 1 | 2 | 0 | 0 | `0` |
| `BBBB` | 4 | 4 | 0 | 0 | `+8` |

### Theorem 2 (Universal Upper Bound for All Dimensions $k \ge 1$)

For every $k \ge 1$, every $n \ge 1$, and every balanced 2-colouring of $T_n^k$:

1. **Edge balance (`edge_balance`):** $\sum_{v \in R} r(v) = \sum_{v \in B} b(v)$.
2. **Slope-1/2 inequalities (`two_bSqSum_ge_rSqSum`, `two_rSqSum_ge_bSqSum`):** Substituting edge balance into $\Delta(\mathrm{col}) \ge 0$ yields
   $$
   2 \sum_{v \in B} b(v)^2 \ge \sum_{v \in R} r(v)^2 \iff p_B \ge \frac{1}{2} p_R,
   $$
   and symmetrically $p_R \ge \frac{1}{2} p_B$.
3. **Supporting hyperplanes (`hyperplane_ineq`, `hyperplane_ineq_symm`):** For every integer $l$ with $2l + 1 \ge 0$,
   $$
   \sum_{v \in B} (b(v) - l)(b(v) - l - 1) + \frac{2l + 1}{2k} \sum_{v \in R} r(v)(2k - r(v)) \ge 0
   $$
   gives
   $$
   p_B - \frac{2l + 1}{2k} p_R + \frac{l(l + 1)}{(2k)^2} \ge 0, \qquad p_R - \frac{2l + 1}{2k} p_B + \frac{l(l + 1)}{(2k)^2} \ge 0.
   $$
4. **Exact convex hull membership (`torus_in_convexHull_Ck`):** Every pair $(p_R, p_B)$ of a balanced 2-colouring of $T_n^k$ is an explicit exact convex combination of at most 4 vertices of $C_k$. In particular, $\mathcal{P}(T^k) \subseteq C_k$ for every $k \ge 1$.

### Theorem 3 (Complete Determination for $k = 3$: $\mathcal{P}(T^3) = C_3$)

For $k = 3$, every extreme point of $C_3$ is asymptotically achieved by an explicit, **exactly balanced** family of 2-colourings of $T_n^3$ with explicit $O(1/n)$ error bounds:

| Extreme point | Construction on $T_n^3$ | Lean theorem | Quantitative bound |
| :--- | :--- | :--- | :--- |
| $(0, 0)$ | Chessboard $(x + y + z) \bmod 2 = 1$ on $T_{2m}^3$ | `chessCol_balanced`, `chessCol_zero_probs` | Exact $(0, 0)$ |
| $(1, 1)$ | Half-torus $x < m$ on $T_{2m}^3$ ($m \ge 2$) | `extreme_1_1` | $\le 8 / n$ |
| $(1/2, 1/4)$ | Slab $x < 9m$, $(x + y + z) \bmod 3 \ne 0$ on $T_{12m}^3$ | `extreme_1_2_1_4` | $\le 8 / n$ |
| $(2/3, 4/9)$ | Slab $x < 8m$, $(x + 2y + 3z) \bmod 4 \ne 0$ on $T_{12m}^3$ | `extreme_2_3_4_9` | $\le 8 / n$ |
| $(5/6, 25/36)$ | Slab $x < 49m$, $(x + 2y + 3z) \bmod 7 \ne 0$ on $T_{84m}^3$ | `extreme_5_6_25_36` | $\le 8 / n$ |
| Reflections | Colour swap `swapCol` | `isBalanced_swap`, `rSqSum_swap`, `bSqSum_swap` | $\le 8 / n$ |

Combining Theorem 2 (for $k = 3$) and Theorem 3 (together with convexity of $\mathcal{P}(T^3)$) completely determines

$$
\mathcal{P}(T^3) = \mathrm{conv}\left(\left\{(0,0), \left(\frac{1}{2}, \frac{1}{4}\right), \left(\frac{2}{3}, \frac{4}{9}\right), \left(\frac{5}{6}, \frac{25}{36}\right), \left(\frac{1}{4}, \frac{1}{2}\right), \left(\frac{4}{9}, \frac{2}{3}\right), \left(\frac{25}{36}, \frac{5}{6}\right), (1,1)\right\}\right).
$$

## 3. Lean 4 Formalization and Verification Summary

- **File:** `TorusAsymmetry.lean` (2,905 lines, standalone `Init`-only Lean 4 `v4.36.0`, zero external imports, zero custom axioms, zero incomplete proofs).
- **Axiom audit (`#print axioms`):**
  - `step_injective`, `edge_balance`, `deltaVal_eq_decompRHS`: `[propext, Quot.sound]`
  - `deltaVal_nonneg`, `two_bSqSum_ge_rSqSum`, `two_rSqSum_ge_bSqSum`, `hyperplane_ineq`, `hyperplane_ineq_symm`, `torus_in_convexHull_Ck`, `chessCol_balanced`, `chessCol_zero_probs`, `extreme_1_2_1_4`, `extreme_2_3_4_9`, `extreme_5_6_25_36`, `extreme_1_1`: `[propext, Classical.choice, Quot.sound]`
- **Independent Python verification (`verify_all.py`):** Passes all exhaustive 4-cycle checks, exact decomposition identity checks across $k \in \{1, 2, 3, 4\}$, exact rational $k = 3$ extreme-point checks, and Lean 4 kernel compilation.

## 4. Relation to $k \ge 4$

With $\mathcal{P}(T^k) \subseteq C_k$ now proved for all $k \ge 1$ and $\mathcal{P}(T^3) = C_3$ completely determined, the remaining open problem for $k \ge 4$ is the exact characterization of $\mathcal{P}(T^k)$ strictly inside $C_k$ (following `aghilliotti`'s exclusion of $(5/8, 25/64)$ from $\mathcal{P}(T^4)$ in PR `#1123`).
