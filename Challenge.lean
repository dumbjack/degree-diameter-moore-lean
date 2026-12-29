module

public import Mathlib

/-!
Upstream: https://github.com/google-deepmind/formal-conjectures/blob/b42a5b46ac502db3ae1d58bfa2e1fb0558ec12f1/FormalConjectures/Wikipedia/DegreeDiameterProblem.lean
-/

@[expose] public section

open SimpleGraph

namespace DegreeDiameterProblem

/-- A graph on `Fin n` with maximum degree at most `d` and extended diameter at most `k`. The
finite simple graphs on `Fin n`, for arbitrary `n`, represent all finite simple graphs. Since the
extended diameter of a disconnected graph is `⊤`, the bound `G.ediam ≤ k` also forces `G` to be
connected. -/
def IsDegreeDiameterBounded {n : ℕ} (G : SimpleGraph (Fin n)) (d k : ℕ) : Prop :=
  (∀ v, (G.neighborSet v).ncard ≤ d) ∧ G.ediam ≤ k

/-- The largest number $n(d, k)$ of vertices of a finite simple graph with maximum degree at most
$d$ and diameter at most $k$. -/
noncomputable def degreeDiameterMax (d k : ℕ) : ℕ :=
  sSup {n : ℕ | ∃ G : SimpleGraph (Fin n), IsDegreeDiameterBounded G d k}

/-- The Moore bound $1 + d \sum_{i=0}^{k-1} (d - 1)^i$. -/
def mooreBound (d k : ℕ) : ℕ := 1 + d * ∑ i ∈ Finset.range k, (d - 1) ^ i

/-- Every graph of maximum degree at most $d \ge 1$ and diameter at most $k$ has at most
`mooreBound d k` vertices. -/
theorem degreeDiameterMax_le_moore {d k : ℕ} (hd : 1 ≤ d) :
    degreeDiameterMax d k ≤ mooreBound d k := by
  sorry

/-- For diameter $1$, the maximum order is $d + 1$, attained by $K_{d+1}$. -/
theorem degreeDiameterMax_one (d : ℕ) (hd : 1 ≤ d) : degreeDiameterMax d 1 = d + 1 := by
  sorry

/-- For degree $2$, the maximum order is $2k + 1$, attained by the odd cycle $C_{2k+1}$. -/
theorem degreeDiameterMax_two (k : ℕ) (hk : 1 ≤ k) : degreeDiameterMax 2 k = 2 * k + 1 := by
  sorry

/-- For degree $3$ and diameter $2$, the maximum order is $10$, attained by the Petersen graph. -/
theorem degreeDiameterMax_three_two : degreeDiameterMax 3 2 = 10 := by
  sorry

end DegreeDiameterProblem
