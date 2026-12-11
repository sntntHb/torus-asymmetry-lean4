# Asymmetry of 2-Step Transit Probabilities in the Two-Coloured Torus (Lean 4)

[![Lean 4](https://img.shields.io/badge/Lean%204-v4.36.0-blue)](https://lean-lang.org/)
[![Zero Dependencies](https://img.shields.io/badge/dependencies-Init%20only-brightgreen)](#quick-verification)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)
[![Verify Lean 4](https://github.com/sntntHb/torus-asymmetry-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/torus-asymmetry-lean4/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25076037.svg)](https://doi.org/10.5281/zenodo.25076037)

## Summary

This repository contains a complete, machine-checked pure Lean 4 resolution of the **universal upper bound** $\mathcal{P}(T^k) \subseteq C_k$ for **all dimensions $k \ge 1$** and the **complete exact determination** $\mathcal{P}(T^3) = C_3$ for $k = 3$ of the open problem posed by Ron Gray and Robert Johnson in Section 6 of *"A collection of open problems in celebration of Imre Leader's 60th birthday"* (arXiv:2310.18163) and Question 1 of Gray and Johnson (*Discrete Mathematics* 348, 2025, 114645; arXiv:2307.06054).

> **Related independent work on $k = 4$:** `aghilliotti` in `Okidoki9903/unsolved-science` PR `#1123` (merged Nov 2026) excluded the proposed 4D vertex $(5/8, 25/64)$ from $\mathcal{P}(T^4)$ and ruled out independent exact $r$-covers when $2m + r$ is prime, including $(4, 3)$. Our work establishes the strictly disjoint universal upper bound $\mathcal{P}(T^k) \subseteq C_k$ for all $k \ge 1$ and the full determination $\mathcal{P}(T^3) = C_3$.

Specifically, for the $k$-dimensional discrete torus $T_n^k = (\mathbb{Z}/n\mathbb{Z})^k$ with any balanced red-blue vertex colouring $(R, B)$ ($|R| = |B|$), let $p_R$ (resp. $p_B$) be the probability that a 2-step random walk starting from a uniform random red (resp. blue) vertex remains in its starting colour class. Define the convex polygon

$$
C_k = \mathrm{conv}\left(\{(0,0)\} \cup \left\{\left(\frac{l}{2k}, \frac{l^2}{(2k)^2}\right) : k \le l \le 2k\right\} \cup \left\{\left(\frac{l^2}{(2k)^2}, \frac{l}{2k}\right) : k \le l \le 2k\right\}\right).
$$

We prove:

1. **Exact 1D + 4-Cycle Decomposition Identity (all $k \ge 1$, all $n \ge 1$, even unbalanced colourings):**
   $$
   \Delta(\mathrm{col}) := \sum_{v \in B} 2\, b(v)(b(v) - k) + \sum_{v \in R} r(v)(2k - r(v)) = \sum_{i=1}^k \Delta_{\mathrm{1D}}(\mathrm{col}, i) + \sum_{1 \le i < j \le k} \sum_{v \in T_n^k} f_Q(\mathrm{col}, v, i, j) \ge 0.
   $$
2. **Universal Upper Bound (all $k \ge 1$, all $n \ge 1$):** Every balanced 2-colouring of $T_n^k$ satisfies $2 p_B \ge p_R$, $2 p_R \ge p_B$, and all supporting hyperplane inequalities of $C_k$, and hence $(p_R, p_B) \in C_k$ via an explicit 4-vertex convex combination (`torus_in_convexHull_Ck`).
3. **Complete Determination for $k = 3$:** Explicit balanced 2-colourings of $T_n^3$ asymptotically achieve every extreme point of $C_3$ with quantitative error at most $8/n$, proving $\mathcal{P}(T^3) = C_3$.

## Files

- `TorusAsymmetry.lean` — Standalone pure Lean 4 (`v4.36.0`, `Init`-only, zero external imports, zero custom axioms) formalization of all theorems.
- `verify_all.py` — Portable Python 3 standard-library verification script checking the 4-cycle score exhaustively, the exact 1D + 4-cycle identity across dimensions $k \in \{1, 2, 3, 4\}$, the exact $k = 3$ extreme-point constructions, and Lean 4 kernel compilation.
- `REPORT.md` — Full mathematical proof, literature audit, and formalization report.

## Quick Verification

```bash
elan run leanprover/lean4:v4.36.0 lean TorusAsymmetry.lean
python3 verify_all.py
```
