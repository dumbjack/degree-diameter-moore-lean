# The Moore Bound and Classic Exact Cases of the Degree–Diameter Problem

## 1. Mathematical Statement

Let $n(d, k)$ (`DegreeDiameterProblem.degreeDiameterMax d k`) be the maximum number of vertices of a finite simple undirected graph with maximum degree at most $d$ and extended diameter at most $k$. Define the Moore bound
$$M(d, k) = 1 + d \sum_{i=0}^{k-1} (d - 1)^i.$$
This repository formalizes the Moore bound together with its three classic exact extremal families:

1. `degreeDiameterMax_le_moore`: for all $d \ge 1$ and $k \in \mathbb{N}$, $n(d, k) \le M(d, k)$.
2. `degreeDiameterMax_one`: for all $d \ge 1$, $n(d, 1) = d + 1$ (attained by $K_{d+1}$).
3. `degreeDiameterMax_two`: for all $k \ge 1$, $n(2, k) = 2k + 1$ (attained by the odd cycle $C_{2k+1}$).
4. `degreeDiameterMax_three_two`: $n(3, 2) = 10$ (attained by the Petersen graph).

## 2. Background and Significance

The degree–diameter problem is a central extremal problem in graph theory. A breadth-first search from any vertex yields the Moore bound $M(d, k)$. Determining which pairs $(d, k)$ admit Moore graphs (graphs achieving $n(d, k) = M(d, k)$) is a classic topic surveyed by Miller and Širáň (2013): beyond the trivial families $K_{d+1}$ ($k = 1$) and $C_{2k+1}$ ($d = 2$), the Petersen graph is the unique Moore graph for $(d, k) = (3, 2)$.

## 3. Scope and Limitations

- **Contribution type**: Formalization of known classic results on the degree–diameter problem (the Moore bound and the three exact cases $k = 1$, $d = 2$, and $(d, k) = (3, 2)$).
- **Conditionality**: Unconditional.
- **Scope**: Only the four theorems listed in Section 1 are proved. The open general degree–diameter problem (`degree_diameter_problem`) and the Hoffman–Singleton graph $(7, 2)$ are not addressed.
- **Grouping rationale**: All four theorems come from a single upstream source file (`DegreeDiameterProblem.lean`), share the exact same definitions (`IsDegreeDiameterBounded`, `degreeDiameterMax`, `mooreBound`), and each exact case directly applies `degreeDiameterMax_le_moore` as its upper bound.
- **`sorry` policy**: `Solution.lean` contains `0` `sorry`s, `0` `admit`s, and `0` custom axioms. `Challenge.lean` intentionally retains `sorry` placeholders for comparator statement verification.

## 4. Proof Overview

1. **BFS Moore bound (`card_le_moore`, `degreeDiameterMax_le_moore`)**: For any non-empty graph $G$ on `Fin n` with max degree $\le d$ and `G.ediam ≤ k`, partition vertices by distance layer `layer G r j` from `r = 0`. Using `exists_neighbor_prev_layer` (reversing a shortest walk), each vertex in `L(j+2)` has a neighbor in `L(j+1)`, and each vertex in `L(j+1)` already uses at least one incident edge to reach `L(j)`, leaving at most $d - 1$ edges into `L(j+2)`. Induction gives `|L(j+1)| ≤ d (d - 1)^j`, and summing over $0 \le j \le k$ yields $n \le M(d, k)$.
2. **Diameter $1$ (`degreeDiameterMax_one`)**: Combine `degreeDiameterMax_le_moore` ($M(d, 1) = d + 1$) with the complete graph `⊤ : SimpleGraph (Fin (d + 1))`.
3. **Degree $2$ (`degreeDiameterMax_two`)**: Combine `degreeDiameterMax_le_moore` ($M(2, k) = 2k + 1$) with the explicit odd cycle `cycleGraph k hk` on `Fin (2k + 1)`, proving `ediam ≤ k` by choosing the shorter arc around the cycle (`cycleGraph_edist_add`).
4. **Degree $3$, diameter $2$ (`degreeDiameterMax_three_two`)**: Combine `degreeDiameterMax_le_moore` ($M(3, 2) = 10$) with the explicit Petersen graph `petersenGraph` on `Fin 10` (outer 5-cycle, inner 5-star, and spokes), discharging maximum degree $\le 3$ and existence of common neighbors for non-adjacent pairs by `decide`.

## 5. Formalization Contributions

- Complete, self-contained Lean 4 formalization of the Moore bound and all three classic exact cases (`K_{d+1}`, `C_{2k+1}`, Petersen graph) using `module` visibility and standard Mathlib `SimpleGraph` APIs.
- All four theorems compile together in a single ~415-line module (`Solution.lean`) in ~2.7 seconds with zero warnings.

## 6. Relationship to Prior Work

The statements are adapted verbatim from `google-deepmind/formal-conjectures` (`FormalConjectures/Wikipedia/DegreeDiameterProblem.lean`, commit `b42a5b46ac502db3ae1d58bfa2e1fb0558ec12f1`). At the time of pre-creation deduplication (2026-12-29), zero duplicate registrations, zero open/merged PRs, and zero existing `dumbjack` repos matched any of the four target theorems.

## 7. Upstream Alignment

| Target | Upstream File | Commit | Status |
| --- | --- | --- | --- |
| `DegreeDiameterProblem.degreeDiameterMax_le_moore` | `FormalConjectures/Wikipedia/DegreeDiameterProblem.lean` | `b42a5b46ac502db3ae1d58bfa2e1fb0558ec12f1` | `EXACT` |
| `DegreeDiameterProblem.degreeDiameterMax_one` | `FormalConjectures/Wikipedia/DegreeDiameterProblem.lean` | `b42a5b46ac502db3ae1d58bfa2e1fb0558ec12f1` | `EXACT` |
| `DegreeDiameterProblem.degreeDiameterMax_two` | `FormalConjectures/Wikipedia/DegreeDiameterProblem.lean` | `b42a5b46ac502db3ae1d58bfa2e1fb0558ec12f1` | `EXACT` |
| `DegreeDiameterProblem.degreeDiameterMax_three_two` | `FormalConjectures/Wikipedia/DegreeDiameterProblem.lean` | `b42a5b46ac502db3ae1d58bfa2e1fb0558ec12f1` | `EXACT` |

## 8. Verification

- Local build: `lake build Challenge Solution` succeeds cleanly (0 errors, 0 warnings in `Solution.lean`).
- Axioms: restricted to standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`.
- `verify_before_publish.py` and upstream/pp.all alignment: checked prior to publication.
- Official Palomar Preflight verification: run via `palomar-preflight.yml` on GitHub Actions.

## 9. Reproduction

- **Lean toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib revision**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

```bash
lake build Challenge Solution
```

## 10. Authorship and AI Disclosure

Hong Haomiao directed the project, established the research selection criteria, coordinated the AI-assisted workflow, and maintains the repository. Gemini Neon generated and refined the Lean formalization and assisted with verification under human direction.

## 11. References and License

- Miller, M., and Širáň, J., *Moore graphs and beyond: A survey of the degree/diameter problem*. Electronic Journal of Combinatorics, Dynamic Survey DS14 (2013).
- [Wikipedia: Degree diameter problem](https://en.wikipedia.org/wiki/Degree_diameter_problem).
- `google-deepmind/formal-conjectures`, `FormalConjectures/Wikipedia/DegreeDiameterProblem.lean` (`b42a5b46ac502db3ae1d58bfa2e1fb0558ec12f1`).
- License: Apache-2.0 (see `LICENSE`).
