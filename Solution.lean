module

public import Mathlib

/-!
# The Moore Bound and Classic Exact Cases of the Degree–Diameter Problem

Formalization of:
1. `degreeDiameterMax_le_moore`: the BFS Moore bound `n(d, k) ≤ 1 + d ∑_{i=0}^{k-1} (d - 1)^i`
   for `d ≥ 1`.
2. `degreeDiameterMax_one`: `n(d, 1) = d + 1` (complete graph `K_{d+1}`).
3. `degreeDiameterMax_two`: `n(2, k) = 2k + 1` (odd cycle `C_{2k+1}`).
4. `degreeDiameterMax_three_two`: `n(3, 2) = 10` (Petersen graph).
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

private lemma edist_lt_top_of_ediam_le {n k : ℕ} {G : SimpleGraph (Fin n)}
    (hdiam : G.ediam ≤ k) (u v : Fin n) : G.edist u v ≤ k :=
  (edist_le_ediam).trans hdiam

/-- BFS distance layer `j` from root `r` in a finite simple graph. -/
private noncomputable def layer {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) (j : ℕ) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun v => G.edist r v = j

/-- Any vertex at finite distance `j + 1` from `r` has a neighbor at distance `j`. -/
private lemma exists_neighbor_prev_layer {n : ℕ} (G : SimpleGraph (Fin n)) (r u : Fin n) {j : ℕ}
    (hu : G.edist r u = (j + 1 : ℕ)) :
    ∃ w : Fin n, G.Adj w u ∧ G.edist r w = j := by
  have hreach : G.Reachable r u := by
    rw [← edist_ne_top_iff_reachable, hu]
    exact ENat.natCast_ne_top (j + 1)
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_edist
  rw [hu] at hp
  have hp_len : p.length = j + 1 := by exact_mod_cast hp
  -- Reverse `p` to peel off the last edge `w ~ u`
  have hq_len : p.reverse.length = j + 1 := by simp [hp_len]
  generalize p.reverse = q at hq_len
  cases q with
  | nil => simp [Walk.length_nil] at hq_len
  | @cons _ w _ h_uw q' =>
    have hq'_len : q'.length = j := by
      rw [Walk.length_cons] at hq_len
      omega
    have h_edist_le : G.edist r w ≤ j := by
      calc G.edist r w ≤ q'.reverse.length := edist_le q'.reverse
        _ = q'.length := by simp
        _ = j := by exact_mod_cast hq'_len
    have h_edist_ge : (j : ℕ∞) ≤ G.edist r w := by
      have htri : G.edist r u ≤ G.edist r w + G.edist w u := SimpleGraph.edist_triangle
      have hwu : G.edist w u ≤ 1 := (edist_le (Walk.cons h_uw.symm Walk.nil)).trans (by simp)
      rw [hu] at htri
      have h1 : ((j + 1 : ℕ) : ℕ∞) ≤ G.edist r w + 1 := htri.trans (add_le_add_right hwu _)
      cases hw : G.edist r w with
      | top => simp
      | coe m =>
        rw [hw] at h1
        have : j + 1 ≤ m + 1 := by exact_mod_cast h1
        exact_mod_cast (by omega : j ≤ m)
    exact ⟨w, h_uw.symm, le_antisymm h_edist_le h_edist_ge⟩

/-- Cardinality of a `SimpleGraph.neighborSet` equals `neighborFinset.card`. -/
private lemma ncard_neighborSet_eq_card_filter {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    [DecidableRel G.Adj] :
    (G.neighborSet v).ncard = (Finset.univ.filter fun u => G.Adj v u).card := by
  classical
  rw [Set.ncard_eq_toFinset_card']
  congr 1
  ext u
  simp [SimpleGraph.mem_neighborSet]

/-- Layer cardinality bound: `|L(j + 1)| ≤ d * (d - 1)^j`. -/
private lemma card_layer_succ_le {n d : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n)
    (hdeg : ∀ v, (G.neighborSet v).ncard ≤ d) :
    ∀ j : ℕ, (layer G r (j + 1)).card ≤ d * (d - 1) ^ j := by
  classical
  intro j
  induction j with
  | zero =>
    simp only [zero_add, pow_zero, mul_one]
    have hsub : layer G r 1 ⊆ (G.neighborSet r).toFinset := by
      intro u hu
      have hdist : G.edist r u = 1 := (Finset.mem_filter.mp hu).2
      rw [Set.mem_toFinset, SimpleGraph.mem_neighborSet]
      exact edist_eq_one_iff_adj.mp hdist
    calc (layer G r 1).card ≤ (G.neighborSet r).toFinset.card := Finset.card_le_card hsub
      _ = (G.neighborSet r).ncard := (Set.ncard_eq_toFinset_card' _).symm
      _ ≤ d := hdeg r
  | succ j ih =>
    have hsub : layer G r (j + 2) ⊆
        (layer G r (j + 1)).biUnion fun w =>
          (Finset.univ.filter fun u => G.Adj w u ∧ G.edist r u = ((j + 2 : ℕ) : ℕ∞)) := by
      intro u hu
      have hdist : G.edist r u = ((j + 2 : ℕ) : ℕ∞) := (Finset.mem_filter.mp hu).2
      obtain ⟨w, hwu, hw⟩ := exists_neighbor_prev_layer G r u (j := j + 1) hdist
      refine Finset.mem_biUnion.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwu, hdist⟩
    have h_inner : ∀ w ∈ layer G r (j + 1),
        (Finset.univ.filter fun u => G.Adj w u ∧ G.edist r u = ((j + 2 : ℕ) : ℕ∞)).card ≤ d - 1 := by
      intro w hw
      have hw_dist : G.edist r w = ((j + 1 : ℕ) : ℕ∞) := (Finset.mem_filter.mp hw).2
      obtain ⟨p, hpw, hp_dist⟩ := exists_neighbor_prev_layer G r w (j := j) hw_dist
      set F := Finset.univ.filter fun u => G.Adj w u ∧ G.edist r u = ((j + 2 : ℕ) : ℕ∞)
      have hp_not_mem : p ∉ F := by
        intro hmem
        have hpd : G.edist r p = ((j + 2 : ℕ) : ℕ∞) := (Finset.mem_filter.mp hmem).2.2
        rw [hp_dist] at hpd
        have : j = j + 2 := by exact_mod_cast hpd
        omega
      have hins_sub : insert p F ⊆ (G.neighborSet w).toFinset := by
        intro u hu
        rw [Set.mem_toFinset, SimpleGraph.mem_neighborSet]
        rcases Finset.mem_insert.mp hu with rfl | huF
        · exact hpw.symm
        · exact (Finset.mem_filter.mp huF).2.1
      have hcard_ins : (insert p F).card ≤ d := by
        calc (insert p F).card ≤ (G.neighborSet w).toFinset.card := Finset.card_le_card hins_sub
          _ = (G.neighborSet w).ncard := (Set.ncard_eq_toFinset_card' _).symm
          _ ≤ d := hdeg w
      rw [Finset.card_insert_of_notMem hp_not_mem] at hcard_ins
      omega
    calc (layer G r (j + 2)).card
        ≤ ((layer G r (j + 1)).biUnion fun w =>
            Finset.univ.filter fun u => G.Adj w u ∧ G.edist r u = ((j + 2 : ℕ) : ℕ∞)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ w ∈ layer G r (j + 1),
            (Finset.univ.filter fun u => G.Adj w u ∧ G.edist r u = ((j + 2 : ℕ) : ℕ∞)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ layer G r (j + 1), (d - 1) := Finset.sum_le_sum h_inner
      _ = (layer G r (j + 1)).card * (d - 1) := by simp
      _ ≤ (d * (d - 1) ^ j) * (d - 1) := Nat.mul_le_mul_right _ ih
      _ = d * (d - 1) ^ (j + 1) := by ring

/-- Pointwise Moore bound: any `n`-vertex graph with max degree `≤ d` and `ediam ≤ k`
satisfies `n ≤ mooreBound d k`. -/
private lemma card_le_moore {n d k : ℕ} {G : SimpleGraph (Fin n)}
    (hG : IsDegreeDiameterBounded G d k) : n ≤ mooreBound d k := by
  classical
  by_cases hn : n = 0
  · subst hn; exact Nat.zero_le _
  let r : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  have hcov : (Finset.univ : Finset (Fin n)) ⊆ (Finset.range (k + 1)).biUnion (layer G r) := by
    intro v _
    have hle : G.edist r v ≤ k := edist_lt_top_of_ediam_le hG.2 r v
    have hne : G.edist r v ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top k) hle
    set j := (G.edist r v).toNat
    have hj_eq : G.edist r v = j := (ENat.natCast_toNat hne).symm
    have hj_le : j ≤ k := by
      have := ENat.toNat_le_toNat hle (ENat.natCast_ne_top k)
      simpa using this
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (by omega),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_eq⟩⟩
  have h0 : (layer G r 0).card ≤ 1 := by
    have hsub : layer G r 0 ⊆ {r} := by
      intro u hu
      have hd0 : G.edist r u = 0 := (Finset.mem_filter.mp hu).2
      rw [Finset.mem_singleton]
      exact (edist_eq_zero_iff.mp hd0).symm
    simpa using Finset.card_le_card hsub
  have hsum : ∑ j ∈ Finset.range (k + 1), (layer G r j).card ≤ mooreBound d k := by
    rw [Finset.sum_range_succ']
    have htail : ∑ j ∈ Finset.range k, (layer G r (j + 1)).card ≤
        d * ∑ j ∈ Finset.range k, (d - 1) ^ j := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => card_layer_succ_le G r hG.1 j
    simp only [mooreBound]
    omega
  calc n = (Finset.univ : Finset (Fin n)).card := (Finset.card_fin n).symm
    _ ≤ ((Finset.range (k + 1)).biUnion (layer G r)).card := Finset.card_le_card hcov
    _ ≤ ∑ j ∈ Finset.range (k + 1), (layer G r j).card := Finset.card_biUnion_le
    _ ≤ mooreBound d k := hsum

private lemma bddAbove_degDiam (d k : ℕ) :
    BddAbove {n : ℕ | ∃ G : SimpleGraph (Fin n), IsDegreeDiameterBounded G d k} :=
  ⟨mooreBound d k, fun _ ⟨_, hG⟩ => card_le_moore hG⟩

private lemma zero_mem_degDiam (d k : ℕ) :
    0 ∈ {n : ℕ | ∃ G : SimpleGraph (Fin n), IsDegreeDiameterBounded G d k} := by
  refine ⟨⊥, fun v => Fin.elim0 v, ?_⟩
  rw [ediam_le_iff]
  intro u
  exact Fin.elim0 u

/-- Every graph of maximum degree at most $d \ge 1$ and diameter at most $k$ has at most
`mooreBound d k` vertices. -/
theorem degreeDiameterMax_le_moore {d k : ℕ} (hd : 1 ≤ d) :
    degreeDiameterMax d k ≤ mooreBound d k := by
  have _ := hd
  refine csSup_le ⟨0, zero_mem_degDiam d k⟩ ?_
  rintro n ⟨G, hG⟩
  exact card_le_moore hG

/-- The complete graph $K_{d+1}$ has maximum degree $d$ and diameter at most $1$. -/
private lemma isDegreeDiameterBounded_top (d : ℕ) :
    IsDegreeDiameterBounded (⊤ : SimpleGraph (Fin (d + 1))) d 1 := by
  refine ⟨fun v => ?_, ?_⟩
  · have hsub : ((⊤ : SimpleGraph (Fin (d + 1))).neighborSet v) = {v}ᶜ := by
      ext w; simp [ne_comm]
    rw [hsub, Set.ncard_eq_toFinset_card']
    have : ({v}ᶜ : Set (Fin (d + 1))).toFinset = (Finset.univ : Finset (Fin (d + 1))).erase v := by
      ext w; simp
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin]
    omega
  · rw [ediam_le_iff]
    intro u v
    by_cases h : u = v
    · subst h; simp
    · exact (edist_le (Walk.cons h Walk.nil)).trans (by simp)

/-- For diameter $1$, the maximum order is $d + 1$, attained by $K_{d+1}$. -/
theorem degreeDiameterMax_one (d : ℕ) (hd : 1 ≤ d) : degreeDiameterMax d 1 = d + 1 := by
  refine le_antisymm ?_ ?_
  · have h := degreeDiameterMax_le_moore (d := d) (k := 1) hd
    simp only [mooreBound, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one] at h
    omega
  · exact le_csSup (bddAbove_degDiam d 1) ⟨⊤, isDegreeDiameterBounded_top d⟩

/-- Odd cycle graph `C_{2k+1}` on `Fin (2 * k + 1)`. -/
private def cycleGraph (k : ℕ) (hk : 1 ≤ k) : SimpleGraph (Fin (2 * k + 1)) where
  Adj u v := (v.val + 1) % (2 * k + 1) = u.val ∨ (u.val + 1) % (2 * k + 1) = v.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by
    have hu_lt := u.isLt
    have : (u.val + 1) % (2 * k + 1) = u.val := h.elim id id
    by_cases htop : u.val + 1 < 2 * k + 1
    · rw [Nat.mod_eq_of_lt htop] at this; omega
    · rw [show u.val + 1 = 2 * k + 1 by omega, Nat.mod_self] at this; omega⟩

/-- Walking forward `t` steps in `C_{2k+1}` has length `t`. -/
private lemma cycleGraph_edist_add (k : ℕ) (hk : 1 ≤ k) (u : Fin (2 * k + 1)) (t : ℕ) :
    (cycleGraph k hk).edist u ⟨(u.val + t) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ ≤ t := by
  induction t generalizing u with
  | zero =>
    have heq : (⟨(u.val + 0) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k + 1)) = u := by
      ext; simp [Nat.mod_eq_of_lt u.isLt]
    rw [heq]; simp
  | succ t ih =>
    let u' : Fin (2 * k + 1) := ⟨(u.val + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩
    have hadj : (cycleGraph k hk).Adj u u' := Or.inr rfl
    have heq : (⟨(u'.val + t) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k + 1)) =
        ⟨(u.val + (t + 1)) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ := by
      ext
      show ((u.val + 1) % (2 * k + 1) + t) % (2 * k + 1) = (u.val + (t + 1)) % (2 * k + 1)
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    have hstep : (cycleGraph k hk).edist u u' ≤ 1 :=
      (edist_le (Walk.cons hadj Walk.nil)).trans (by simp)
    have htail : (cycleGraph k hk).edist u'
        ⟨(u.val + (t + 1)) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ ≤ t := by
      rw [← heq]; exact ih u'
    calc (cycleGraph k hk).edist u ⟨(u.val + (t + 1)) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩
        ≤ (cycleGraph k hk).edist u u' +
          (cycleGraph k hk).edist u' ⟨(u.val + (t + 1)) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ :=
          SimpleGraph.edist_triangle
      _ ≤ (1 : ℕ∞) + (t : ℕ∞) := add_le_add hstep htail
      _ = ((t + 1 : ℕ) : ℕ∞) := by push_cast; ring

/-- The odd cycle `C_{2k+1}` satisfies `IsDegreeDiameterBounded _ 2 k`. -/
private lemma isDegreeDiameterBounded_cycle (k : ℕ) (hk : 1 ≤ k) :
    IsDegreeDiameterBounded (cycleGraph k hk) 2 k := by
  refine ⟨fun v => ?_, ?_⟩
  · let prev : Fin (2 * k + 1) := ⟨(v.val + 2 * k) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩
    let next : Fin (2 * k + 1) := ⟨(v.val + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩
    have hsub : ((cycleGraph k hk).neighborSet v) ⊆ ({prev, next} : Set (Fin (2 * k + 1))) := by
      intro u hu
      rcases hu with h1 | h2
      · left; ext; show u.val = (v.val + 2 * k) % (2 * k + 1)
        have hu_lt := u.isLt; have hv_lt := v.isLt
        by_cases h0 : v.val = 0
        · rw [h0] at h1 ⊢
          rw [zero_add, Nat.mod_eq_of_lt (by omega)]
          by_cases htop : u.val + 1 < 2 * k + 1
          · rw [Nat.mod_eq_of_lt htop] at h1; omega
          · omega
        · have : u.val + 1 = v.val := by
            by_cases htop : u.val + 1 < 2 * k + 1
            · rwa [Nat.mod_eq_of_lt htop] at h1
            · have : u.val + 1 = 2 * k + 1 := by omega
              rw [this, Nat.mod_self] at h1; omega
          rw [show v.val + 2 * k = u.val + (2 * k + 1) by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt hu_lt]
      · right; ext; exact h2.symm
    calc ((cycleGraph k hk).neighborSet v).ncard
        ≤ ({prev, next} : Set (Fin (2 * k + 1))).ncard := Set.ncard_le_ncard hsub
      _ ≤ 2 := by
          classical
          rw [Set.ncard_eq_toFinset_card']
          have : ({prev, next} : Set (Fin (2 * k + 1))).toFinset = {prev, next} := by
            ext x; simp
          rw [this]
          exact Finset.card_le_two
  · rw [ediam_le_iff]
    intro u v
    by_cases h : u.val ≤ v.val
    · set d := v.val - u.val
      by_cases hd : d ≤ k
      · have heq : (⟨(u.val + d) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k + 1)) = v := by
          ext; show (u.val + d) % (2 * k + 1) = v.val
          rw [show u.val + d = v.val by omega, Nat.mod_eq_of_lt v.isLt]
        calc (cycleGraph k hk).edist u v
            = (cycleGraph k hk).edist u ⟨(u.val + d) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ := by
                rw [heq]
          _ ≤ d := cycleGraph_edist_add k hk u d
          _ ≤ k := by exact_mod_cast hd
      · set d' := 2 * k + 1 - d
        have hd' : d' ≤ k := by omega
        have heq : (⟨(v.val + d') % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k + 1)) = u := by
          ext; show (v.val + d') % (2 * k + 1) = u.val
          rw [show v.val + d' = u.val + (2 * k + 1) by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt u.isLt]
        rw [SimpleGraph.edist_comm]
        calc (cycleGraph k hk).edist v u
            = (cycleGraph k hk).edist v ⟨(v.val + d') % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ := by
                rw [heq]
          _ ≤ d' := cycleGraph_edist_add k hk v d'
          _ ≤ k := by exact_mod_cast hd'
    · set d := u.val - v.val
      by_cases hd : d ≤ k
      · have heq : (⟨(v.val + d) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k + 1)) = u := by
          ext; show (v.val + d) % (2 * k + 1) = u.val
          rw [show v.val + d = u.val by omega, Nat.mod_eq_of_lt u.isLt]
        rw [SimpleGraph.edist_comm]
        calc (cycleGraph k hk).edist v u
            = (cycleGraph k hk).edist v ⟨(v.val + d) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ := by
                rw [heq]
          _ ≤ d := cycleGraph_edist_add k hk v d
          _ ≤ k := by exact_mod_cast hd
      · set d' := 2 * k + 1 - d
        have hd' : d' ≤ k := by omega
        have heq : (⟨(u.val + d') % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k + 1)) = v := by
          ext; show (u.val + d') % (2 * k + 1) = v.val
          rw [show u.val + d' = v.val + (2 * k + 1) by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt v.isLt]
        calc (cycleGraph k hk).edist u v
            = (cycleGraph k hk).edist u ⟨(u.val + d') % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ := by
                rw [heq]
          _ ≤ d' := cycleGraph_edist_add k hk u d'
          _ ≤ k := by exact_mod_cast hd'

/-- For degree $2$, the maximum order is $2k + 1$, attained by the odd cycle $C_{2k+1}$. -/
theorem degreeDiameterMax_two (k : ℕ) (hk : 1 ≤ k) : degreeDiameterMax 2 k = 2 * k + 1 := by
  refine le_antisymm ?_ ?_
  · have h := degreeDiameterMax_le_moore (d := 2) (k := k) (by omega)
    have hm : mooreBound 2 k = 2 * k + 1 := by simp [mooreBound]; omega
    omega
  · exact le_csSup (bddAbove_degDiam 2 k) ⟨cycleGraph k hk, isDegreeDiameterBounded_cycle k hk⟩

/-- Adjacency predicate for the Petersen graph on `Fin 10`:
- outer 5-cycle on `{0, 1, 2, 3, 4}`: step `±1 mod 5`,
- inner 5-star on `{5, 6, 7, 8, 9}`: step `±2 mod 5`,
- spokes: `i ~ i + 5`. -/
private def petersenAdj (u v : Fin 10) : Prop :=
  (u.val < 5 ∧ v.val < 5 ∧ ((u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val)) ∨
  (5 ≤ u.val ∧ 5 ≤ v.val ∧
    (((u.val - 5) + 2) % 5 = v.val - 5 ∨ ((v.val - 5) + 2) % 5 = u.val - 5)) ∨
  (u.val + 5 = v.val ∨ v.val + 5 = u.val)

private instance : DecidableRel petersenAdj := fun u v => by
  unfold petersenAdj; infer_instance

private def petersenGraph : SimpleGraph (Fin 10) where
  Adj := petersenAdj
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | h
    · exact Or.inl ⟨h2, h1, h3.symm⟩
    · exact Or.inr (Or.inl ⟨h2, h1, h3.symm⟩)
    · exact Or.inr (Or.inr h.symm)⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩ | h
    · rcases h3 with h3 | h3 <;> omega
    · rcases h3 with h3 | h3 <;> omega
    · rcases h with h | h <;> omega⟩

private instance : DecidableRel petersenGraph.Adj := fun u v => by
  change Decidable (petersenAdj u v); infer_instance

private lemma isDegreeDiameterBounded_petersen :
    IsDegreeDiameterBounded petersenGraph 3 2 := by
  refine ⟨fun v => ?_, ?_⟩
  · have hcard : ∀ v : Fin 10, (Finset.univ.filter fun u : Fin 10 => petersenAdj v u).card ≤ 3 := by
      decide
    rw [ncard_neighborSet_eq_card_filter]
    exact hcard v
  · rw [ediam_le_iff]
    intro u v
    by_cases heq : u = v
    · subst heq; simp
    · by_cases hadj : petersenAdj u v
      · exact (edist_le (Walk.cons (G := petersenGraph) hadj Walk.nil)).trans
          (Nat.cast_le.mpr (by change (1 : ℕ) ≤ 2; omega))
      · have hcommon : ∀ u v : Fin 10, u ≠ v → ¬ petersenAdj u v →
            ∃ w : Fin 10, petersenAdj u w ∧ petersenAdj w v := by decide
        obtain ⟨w, huw, hwv⟩ := hcommon u v heq hadj
        exact (edist_le (Walk.cons (G := petersenGraph) huw (Walk.cons hwv Walk.nil))).trans
          (Nat.cast_le.mpr (by change (2 : ℕ) ≤ 2; rfl))

/-- For degree $3$ and diameter $2$, the maximum order is $10$, attained by the Petersen graph. -/
theorem degreeDiameterMax_three_two : degreeDiameterMax 3 2 = 10 := by
  refine le_antisymm ?_ ?_
  · have h := degreeDiameterMax_le_moore (d := 3) (k := 2) (by omega)
    have hm : mooreBound 3 2 = 10 := by decide
    omega
  · exact le_csSup (bddAbove_degDiam 3 2) ⟨petersenGraph, isDegreeDiameterBounded_petersen⟩

end DegreeDiameterProblem
