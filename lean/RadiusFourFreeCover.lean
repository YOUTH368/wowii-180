/- SPDX-License-Identifier: MIT -/
import RadiusFourSoft
import RadiusFourNormalize

namespace WOWII180
open SimpleGraph

variable {V : Type*} [Fintype V] [Nontrivial V] [DecidableEq V]

/-- Shared second-layer predecessor for two distinct free third-layer
components. -/
def RadiusFourSharedFreePredecessor (G : SimpleGraph V) (r : V) (I : Finset V) : Prop :=
  ∃ (a : V) (x y : (radius4Q G r I : Set V)),
    G.dist r a = 2 ∧ G.Adj a x.1 ∧ G.Adj a y.1 ∧
      ¬ (G.induce (radius4Q G r I : Set V)).Reachable x y

/-- Attachment of the free third layer can save either a paid third-layer
vertex, the root, or one on a shared predecessor, or be paired with two
additional low-layer vertices in the bipartite witness. -/
theorem conjecture180_witnesses_of_dist_le_four_of_free_cover_or_shared
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I : Finset V)
    (hI : G.IsIndepSet (I : Set V)) (hU : radius4U G r I = ∅)
    (h4 : ∀ d, G.dist r d = 4 → ∃ q ∈ radius4Q G r I, G.Adj q d)
    (h : RadiusFourSharedFreePredecessor G r I ∨
      (I.filter (fun v => G.dist r v = 3)).Nonempty ∨
      (G.induce {u | G.Adj r u}).Connected ∨
      ∃ Y : Finset V, Y.card = 2 ∧ G.IsIndepSet (Y : Set V) ∧
        (∀ y ∈ Y, y ∉ I ∧ G.dist r y ≤ 2) ∧
        (∀ y ∈ Y, G.dist r y = 2 → ∀ z ∈ radius4Q G r I, ¬ G.Adj y z)) :
    RadiusFourWitnesses G r I := by
  classical
  let Q := radius4Q G r I
  have hq (v : V) (hv : v ∈ Q) : G.dist r v = 3 ∧ v ∉ I := by
    simpa [Q, radius4Q] using hv
  have hW : radius4W G r I = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro d hd
    have hd' : G.dist r d = 4 ∧
        ¬ ∃ q ∈ Q ∪ radius4J G r I, G.Adj q d := by
      simpa [radius4W, Q] using hd
    obtain ⟨q, hq', e⟩ := h4 d hd'.1
    exact hd'.2 ⟨q, Finset.mem_union_left _ hq', e⟩
  by_cases hri : r ∈ I
  · exact conjecture180_witnesses_of_dist_le_four_of_no_hard_holes G hG r hr I hI hW
      (Or.inl hri)
  have reps : ∃ (R T : Finset V), R ⊆ Q ∧ G.IsIndepSet (R : Set V) ∧
      (∀ q : (Q : Set V), ∃ x : (Q : Set V),
        x.1 ∈ R ∧ (G.induce (Q : Set V)).Reachable q x) ∧
      (∀ v ∈ T, G.dist r v = 2) ∧ (∀ v ∈ R, ∃ t ∈ T, G.Adj t v) ∧
      T.card ≤ R.card ∧ (RadiusFourSharedFreePredecessor G r I → T.card + 1 ≤ R.card) := by
    by_cases hh : RadiusFourSharedFreePredecessor G r I
    · obtain ⟨a, x, y, ha, hax, hay, hxy⟩ := hh
      have hne : x.1 ≠ y.1 := by
        intro e
        have e' := Subtype.ext e
        exact hxy (e' ▸ Reachable.rfl)
      let P : Finset V := {x.1, y.1}
      have hpq : P ⊆ Q := by
        intro v hv
        have hv' : v = x.1 ∨ v = y.1 := by simpa [P] using hv
        exact hv'.elim (fun e => e ▸ x.2) (fun e => e ▸ y.2)
      have hp (u v : (Q : Set V)) (hu : u.1 ∈ P) (hv : v.1 ∈ P)
          (e : (G.induce (Q : Set V)).Reachable u v) : u = v := by
        have hu' : u = x ∨ u = y := by
          have t : u.1 = x.1 ∨ u.1 = y.1 := by simpa [P] using hu
          exact t.imp Subtype.ext Subtype.ext
        have hv' : v = x ∨ v = y := by
          have t : v.1 = x.1 ∨ v.1 = y.1 := by simpa [P] using hv
          exact t.imp Subtype.ext Subtype.ext
        rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
        · rfl
        · exact (hxy e).elim
        · exact (hxy e.symm).elim
        · rfl
      obtain ⟨R, hPR, hRQ, hiR, hR, _⟩ :=
        exists_component_representatives_containing G Q P hpq hp
      obtain ⟨T, hc, hd, hcov⟩ := exists_predecessor_cover_of_shared G hG r R
        (fun v hv => (hq v (hRQ hv)).1) x.1 y.1 a
        (hPR (by simp [P])) (hPR (by simp [P])) hne ha hax hay
      exact ⟨R, T, hRQ, hiR, hR, hd, hcov, by omega, fun _ => hc⟩
    · obtain ⟨R, hRQ, hiR, hR⟩ := exists_independent_component_representatives G Q
      obtain ⟨T, hc, hd, hcov⟩ := exists_predecessor_cover G hG r R
        (fun v hv => (hq v (hRQ hv)).1)
      exact ⟨R, T, hRQ, hiR, hR, hd, hcov, hc, fun h' => (hh h').elim⟩
  obtain ⟨R, T, hRQ, hiR, hR, hTdist, hTcov, hTcard, hTshared⟩ := reps
  have hattach (q : (Q : Set V)) : ∃ x : (Q : Set V),
      (G.induce (Q : Set V)).Reachable q x ∧ ∃ t ∈ T, G.Adj t x.1 := by
    obtain ⟨x, hx, e⟩ := hR q
    exact ⟨x, e, hTcov x.1 hx⟩
  have hattachF : ∀ y : ((∅ : Finset V) : Set V), ∃ x : ((∅ : Finset V) : Set V),
      (G.induce ((∅ : Finset V) : Set V)).Reachable y x ∧ ∃ q ∈ Q, G.Adj q x.1 :=
    fun y => (Finset.notMem_empty y.1 y.2).elim
  have cov₃ (v : V) (hv : G.dist r v = 3) :
      v ∈ Q ∨ ∃ u ∈ T ∪ Q ∪ (∅ : Finset V), G.Adj u v := by
    by_cases hi : v ∈ I
    · right
      by_contra! hn
      have hu : v ∈ radius4U G r I := by
        have hmiss : ¬ ∃ q ∈ Q, G.Adj v q :=
          fun ⟨q, hq', e⟩ => hn q
            (Finset.mem_union_left _ (Finset.mem_union_right _ hq')) e.symm
        simpa only [radius4U, Finset.mem_filter, Q] using And.intro hi (And.intro hv hmiss)
      rw [hU] at hu
      exact Finset.notMem_empty _ hu
    · exact Or.inl (by simp [Q, radius4Q, hv, hi])
  have cov₄ (v : V) (hv : G.dist r v = 4) :
      v ∈ (∅ : Finset V) ∨ ∃ u ∈ Q ∪ (∅ : Finset V), G.Adj u v :=
    Or.inr (by simpa using h4 v hv)
  have hqi : Q ∩ I = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    exact (hq a (Finset.mem_inter.mp ha).1).2 (Finset.mem_inter.mp ha).2
  have small (Y : Finset V) (hiY : G.IsIndepSet (Y : Set V))
      (hy : ∀ y ∈ Y, y ∉ I ∧ G.dist r y ≤ 2)
      (hsep : ∀ y ∈ Y, G.dist r y = 2 → ∀ z ∈ Q, ¬ G.Adj y z) :
      ∃ B : Finset V, I ⊆ B ∧ (G.induce (B : Set V)).IsBipartite ∧
        B.card = I.card + R.card + Y.card := by
    simpa using radius4_bipartite_of_low_extension G hG r I R ∅ Y hI hRQ hiR
      (by simp) (by simp) hiY hy (fun y hY z hz hd => hsep y hY hd z (hRQ hz))
  have one := small {r} (by simp) (by simpa using hri) (by simp)
  rcases h with hshared | h3 | hn | ⟨Y, hY, hiY, hy, hsep⟩
  · obtain ⟨D, hD, hbudget⟩ := radius_four_dominating_budget G hG r hr I T Q ∅
      hTdist (fun a ha => (hq a ha).1) hattach hattachF cov₃ cov₄
    simp only [hqi, Finset.card_empty, Nat.add_zero] at hbudget
    obtain ⟨B, hBI, hB, hCard⟩ := one
    rw [Finset.card_singleton] at hCard
    have hc := hTshared hshared
    exact radius_four_witnesses_of_budget G hG r I hI D B R.card hD hB
      ((Finset.filter_subset _ _).trans hBI) (by omega) (by omega)
  · obtain ⟨D, hD, hbudget⟩ := radius_four_dominating_budget G hG r hr I T Q ∅
      hTdist (fun a ha => (hq a ha).1) hattach hattachF cov₃ cov₄
    simp only [hqi, Finset.card_empty, Nat.add_zero] at hbudget
    obtain ⟨B, hBI, hB, hCard⟩ := one
    rw [Finset.card_singleton] at hCard
    have h3' := Finset.card_pos.mpr h3
    exact radius_four_witnesses_of_budget G hG r I hI D B R.card hD hB
      ((Finset.filter_subset _ _).trans hBI) (by omega) (by omega)
  · obtain ⟨D, hD, hbudget⟩ := radius_four_dominating_budget_of_connected_neighbors
      G hG r hr hn I T Q ∅ hTdist (fun a ha => (hq a ha).1) hattach hattachF cov₃ cov₄
    simp only [hqi, Finset.card_empty, Nat.add_zero] at hbudget
    obtain ⟨B, hBI, hB, hCard⟩ := one
    rw [Finset.card_singleton] at hCard
    exact radius_four_witnesses_of_budget G hG r I hI D B R.card hD hB
      ((Finset.filter_subset _ _).trans hBI) (by omega) (by omega)
  · obtain ⟨D, hD, hbudget⟩ := radius_four_dominating_budget G hG r hr I T Q ∅
      hTdist (fun a ha => (hq a ha).1) hattach hattachF cov₃ cov₄
    simp only [hqi, Finset.card_empty, Nat.add_zero] at hbudget
    obtain ⟨B, hBI, hB, hCard⟩ := small Y hiY hy hsep
    exact radius_four_witnesses_of_budget G hG r I hI D B (R.card + 1) hD hB
      ((Finset.filter_subset _ _).trans hBI) (by omega) (by omega)

/-- If every vertex in layers three and four is covered using the free third
layer alone, then a soft paid point, a connected root neighborhood, or a
two-vertex low-layer extension suffices for the pinned estimate. -/
theorem conjecture180_witnesses_of_dist_le_four_of_free_cover
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I : Finset V)
    (hI : G.IsIndepSet (I : Set V)) (hU : radius4U G r I = ∅)
    (h4 : ∀ d, G.dist r d = 4 → ∃ q ∈ radius4Q G r I, G.Adj q d)
    (h : (I.filter (fun v => G.dist r v = 3)).Nonempty ∨
      (G.induce {u | G.Adj r u}).Connected ∨
      ∃ Y : Finset V, Y.card = 2 ∧ G.IsIndepSet (Y : Set V) ∧
        (∀ y ∈ Y, y ∉ I ∧ G.dist r y ≤ 2) ∧
        (∀ y ∈ Y, G.dist r y = 2 → ∀ z ∈ radius4Q G r I, ¬ G.Adj y z)) :
    RadiusFourWitnesses G r I :=
  conjecture180_witnesses_of_dist_le_four_of_free_cover_or_shared G hG r hr I hI hU h4
    (Or.inr h)

/-- With no third-layer pins or paid points, a free second-layer point
can be paired with the root if its paid neighbors avoid the chosen
representatives. In particular, this applies when the second layer
contains no independent-set vertices. -/
theorem conjecture180_witnesses_of_dist_le_four_of_low_switch
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I : Finset V)
    (hI : G.IsIndepSet (I : Set V)) (hri : r ∉ I)
    (h3 : ∀ i ∈ I, G.dist r i ≠ 3)
    (h4 : ∀ d, G.dist r d = 4 → ∃ q ∈ radius4Q G r I, G.Adj q d)
    (a : V) (ha : G.dist r a = 2) (hai : a ∉ I)
    (hsep : ∀ i ∈ I, G.Adj a i → ∀ q ∈ radius4Q G r I, ¬ G.Adj i q) :
    RadiusFourWitnesses G r I := by
  classical
  let Q := radius4Q G r I
  have hq (v : V) (hv : v ∈ Q) : G.dist r v = 3 ∧ v ∉ I := by
    simpa [Q, radius4Q] using hv
  have hI3 : I.filter (fun v => G.dist r v = 3) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    exact h3 v (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hv).2
  have hJU := radius4J_add_radius4U_card G r I
  rw [hI3, Finset.card_empty] at hJU
  have hJ : radius4J G r I = ∅ := Finset.card_eq_zero.mp (by omega)
  have hU : radius4U G r I = ∅ := Finset.card_eq_zero.mp (by omega)
  have hW : radius4W G r I = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro d hd
    have hd' : G.dist r d = 4 ∧ ¬ ∃ q ∈ Q, G.Adj q d := by
      simpa [radius4W, Q, hJ] using hd
    exact hd'.2 (h4 d hd'.1)
  obtain ⟨R, hRQ, hiR, hR⟩ := exists_independent_component_representatives G Q
  obtain ⟨T, hTcard, hTdist, hTcov⟩ := exists_predecessor_cover G hG r R
    (fun q h => (hq q (hRQ h)).1)
  obtain ⟨D, hD, hcost⟩ := radius_four_standard_budget G hG r hr I ∅ ∅ R T ∅
    (by simp) (by simp) hR hTdist (by simpa [hU] using hTcov)
    (by simp) (by simp [hW]) 1 (Or.inl rfl)
  simp only [hJ, Finset.card_empty, Nat.add_zero] at hcost
  let P := I.filter (fun v => G.Adj r v ∨ G.Adj a v)
  let N := I \ P
  let Y : Finset V := {r,a}
  have hra : r ≠ a := by intro e; subst a; simp at ha
  have hY (v : V) (hv : v ∈ Y) : v = r ∨ v = a := by simpa [Y] using hv
  have psep (p : V) (hp : p ∈ P) (q : V) (hrq : q ∈ R) : ¬ G.Adj p q := by
    have hp' : p ∈ I ∧ (G.Adj r p ∨ G.Adj a p) := Finset.mem_filter.mp hp
    rcases hp'.2 with e | e
    · intro e'
      have hp1 := dist_eq_one_iff_adj.mpr e
      have hq3 := (hq q (hRQ hrq)).1
      have hle := layer_distance_le_succ_of_adj G hG r e'
      omega
    · exact hsep p hp'.1 e q (hRQ hrq)
  have hiL : G.IsIndepSet ((P ∪ R : Finset V) : Set V) := by
    intro x hx y hy hne e
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · exact hI (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hne e
    · exact psep x hx y hy e
    · exact psep y hy x hx e.symm
    · exact hiR hx hy hne e
  have nsep (n : V) (hn : n ∈ N) (v : V) (hv : v ∈ Y) : ¬ G.Adj n v := by
    have hn' := Finset.mem_sdiff.mp hn
    intro e
    rcases hY v hv with rfl | rfl
    · exact hn'.2 (Finset.mem_filter.mpr ⟨hn'.1, Or.inl e.symm⟩)
    · exact hn'.2 (Finset.mem_filter.mpr ⟨hn'.1, Or.inr e.symm⟩)
  have hiM : G.IsIndepSet ((N ∪ Y : Finset V) : Set V) := by
    intro x hx y hy hne e
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · exact hI (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1 hne e
    · exact nsep x hx y hy e
    · exact nsep y hy x hx e.symm
    · rcases hY x hx with rfl | rfl <;> rcases hY y hy with rfl | rfl
      · exact hne rfl
      · have h := dist_eq_one_iff_adj.mpr e
        omega
      · have h := dist_eq_one_iff_adj.mpr e.symm
        omega
      · exact hne rfl
  let B := (P ∪ R) ∪ (N ∪ Y)
  have beq : B = (I ∪ R) ∪ Y := by
    ext v
    by_cases hv : v ∈ I <;> by_cases hp : v ∈ P <;> simp [B, N, hv, hp]
    exact (hv (Finset.mem_filter.mp hp).1).elim
  have dIR : Disjoint I R := Finset.disjoint_left.mpr
    (fun v hi hv => (hq v (hRQ hv)).2 hi)
  have dRY : Disjoint (I ∪ R) Y := Finset.disjoint_left.mpr (by
    intro v hv hy
    rcases hY v hy with he | he <;> subst v <;> rcases Finset.mem_union.mp hv with hv | hv
    · exact hri hv
    · have h := (hq r (hRQ hv)).1
      simp at h
    · exact hai hv
    · have h := (hq a (hRQ hv)).1
      omega)
  have hcard : B.card = I.card + R.card + 2 := by
    rw [beq, Finset.card_union_of_disjoint dRY, Finset.card_union_of_disjoint dIR]
    simp [Y, hra]
  have hBI : I ⊆ B := by
    rw [beq]
    exact Finset.subset_union_left.trans Finset.subset_union_left
  exact radius_four_witnesses_of_budget G hG r I hI D B (R.card + 1)
    hD (bipartite_finset_union_of_indepSets G hiL hiM)
    ((Finset.filter_subset _ _).trans hBI) (by omega) (by omega)

/-- In particular, if layer one lies wholly in the independent set,
no layer-two point lies in it and a layer-two point can be switched. -/
theorem conjecture180_witnesses_of_dist_le_four_of_paid_first_layer
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I : Finset V)
    (hI : G.IsIndepSet (I : Set V))
    (h1 : ∀ v, G.Adj r v → v ∈ I)
    (h3 : ∀ i ∈ I, G.dist r i ≠ 3)
    (h4 : ∀ d, G.dist r d = 4 → ∃ q ∈ radius4Q G r I, G.Adj q d)
    (a : V) (ha : G.dist r a = 2) :
    RadiusFourWitnesses G r I := by
  have low (v : V) (hv : G.dist r v = 2) : v ∉ I := by
    intro hi
    obtain ⟨u, e, hu⟩ := exists_previous_layer G hG r v (by omega)
    have hd : G.dist r u = 1 := by omega
    exact hI (h1 u (dist_eq_one_iff_adj.mp hd)) hi e.ne e
  obtain ⟨u, _, hu⟩ := exists_previous_layer G hG r a (by omega)
  have hu1 : G.dist r u = 1 := by omega
  have e := dist_eq_one_iff_adj.mp hu1
  have hri : r ∉ I := fun h => hI h (h1 u e) e.ne e
  refine conjecture180_witnesses_of_dist_le_four_of_low_switch G hG r hr I hI hri
    h3 h4 a ha (low a ha) ?_
  intro i hi e q hq eq
  have hdq : G.dist r q = 3 := (show G.dist r q = 3 ∧ q ∉ I by simpa [radius4Q] using hq).1
  have hd := layer_distance_le_succ_of_adj G hG r e
  have hd' := layer_distance_le_succ_of_adj G hG r eq
  have hneq := h3 i hi
  have hi2 : G.dist r i = 2 := by omega
  exact low i hi2 hi

/-- A low independent set can replace the representatives it touches, as
long as it brings at least two more vertices than it displaces. Only the
bipartite witness changes: all representatives are used for attachment. -/
theorem conjecture180_witnesses_of_dist_le_four_of_low_profit
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I : Finset V)
    (hI : G.IsIndepSet (I : Set V)) (hU : radius4U G r I = ∅)
    (h4 : ∀ d, G.dist r d = 4 → ∃ q ∈ radius4Q G r I, G.Adj q d)
    (R Y : Finset V)
    (hRQ : R ⊆ radius4Q G r I) (hiR : G.IsIndepSet (R : Set V))
    (hR : ∀ q : (radius4Q G r I : Set V), ∃ x : (radius4Q G r I : Set V),
      x.1 ∈ R ∧ (G.induce (radius4Q G r I : Set V)).Reachable q x)
    (hiY : G.IsIndepSet (Y : Set V))
    (hy : ∀ y ∈ Y, y ∉ I ∧ G.dist r y ≤ 2)
    (hprofit : (R.filter (fun q => ∃ y ∈ Y, G.Adj y q)).card + 2 ≤ Y.card) :
    RadiusFourWitnesses G r I := by
  classical
  let Q := radius4Q G r I
  have hq (v : V) (hv : v ∈ Q) : G.dist r v = 3 ∧ v ∉ I := by
    simpa [Q, radius4Q] using hv
  obtain ⟨T, hTcard, hTdist, hTcov⟩ := exists_predecessor_cover G hG r R
    (fun a ha => (hq a (hRQ ha)).1)
  have hattach (q : (Q : Set V)) : ∃ x : (Q : Set V),
      (G.induce (Q : Set V)).Reachable q x ∧ ∃ t ∈ T, G.Adj t x.1 := by
    obtain ⟨x, hx, e⟩ := hR q
    exact ⟨x, e, hTcov x.1 hx⟩
  have hattachF : ∀ y : ((∅ : Finset V) : Set V), ∃ x : ((∅ : Finset V) : Set V),
      (G.induce ((∅ : Finset V) : Set V)).Reachable y x ∧ ∃ q ∈ Q, G.Adj q x.1 :=
    fun y => (Finset.notMem_empty y.1 y.2).elim
  have cov₃ (v : V) (hv : G.dist r v = 3) :
      v ∈ Q ∨ ∃ u ∈ T ∪ Q ∪ (∅ : Finset V), G.Adj u v := by
    by_cases hi : v ∈ I
    · right
      by_contra! hn
      have hu : v ∈ radius4U G r I := by
        have hmiss : ¬ ∃ q ∈ Q, G.Adj v q :=
          fun ⟨q, hq', e⟩ => hn q
            (Finset.mem_union_left _ (Finset.mem_union_right _ hq')) e.symm
        simpa only [radius4U, Finset.mem_filter, Q] using And.intro hi (And.intro hv hmiss)
      rw [hU] at hu
      exact Finset.notMem_empty _ hu
    · exact Or.inl (by simp [Q, radius4Q, hv, hi])
  have cov₄ (v : V) (hv : G.dist r v = 4) :
      v ∈ (∅ : Finset V) ∨ ∃ u ∈ Q ∪ (∅ : Finset V), G.Adj u v :=
    Or.inr (by simpa using h4 v hv)
  have hqi : Q ∩ I = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    exact (hq a (Finset.mem_inter.mp ha).1).2 (Finset.mem_inter.mp ha).2
  obtain ⟨D, hD, hbudget⟩ := radius_four_dominating_budget G hG r hr I T Q ∅
    hTdist (fun a ha => (hq a ha).1) hattach hattachF cov₃ cov₄
  simp only [hqi, Finset.card_empty, Nat.add_zero] at hbudget
  let P := fun q => ∃ y ∈ Y, G.Adj y q
  let R' := R.filter (fun q => ¬ P q)
  have hR' : R' ⊆ R := Finset.filter_subset _ _
  obtain ⟨B, hBI, hB, hcard⟩ := radius4_bipartite_of_low_extension G hG r
    I R' ∅ Y hI (hR'.trans hRQ) (fun a ha b hb e => hiR (hR' ha) (hR' hb) e)
    (by simp) (by simp) hiY hy (by
      intro y hy z hz _ e
      exact (Finset.mem_filter.mp hz).2 ⟨y, hy, e⟩)
  have hpart := Finset.card_filter_add_card_filter_not (s := R) (p := P)
  change (R.filter P).card + R'.card = R.card at hpart
  change (R.filter P).card + 2 ≤ Y.card at hprofit
  simp only [Finset.card_empty, Nat.add_zero] at hcard
  exact radius_four_witnesses_of_budget G hG r I hI D B (R.card + 1)
    hD hB ((Finset.filter_subset _ _).trans hBI) (by omega) (by omega)

/-- In particular, two nonadjacent free second-layer points that touch
only the same single free-third-layer component give a net gain of one,
and adding the root gives the second required vertex. -/
theorem conjecture180_witnesses_of_dist_le_four_of_two_low_same_component
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I : Finset V)
    (hI : G.IsIndepSet (I : Set V)) (hU : radius4U G r I = ∅)
    (h4 : ∀ d, G.dist r d = 4 → ∃ q ∈ radius4Q G r I, G.Adj q d)
    (hri : r ∉ I) (a b : V) (hab : a ≠ b) (hn : ¬ G.Adj a b)
    (ha : G.dist r a = 2) (hb : G.dist r b = 2) (hai : a ∉ I) (hbi : b ∉ I)
    (c : (radius4Q G r I : Set V))
    (hc : ∀ q : (radius4Q G r I : Set V), G.Adj a q.1 ∨ G.Adj b q.1 →
      (G.induce (radius4Q G r I : Set V)).Reachable q c) :
    RadiusFourWitnesses G r I := by
  classical
  let Q := radius4Q G r I
  obtain ⟨R, _, hRQ, hiR, hR, huniq⟩ :=
    exists_component_representatives_containing G Q ∅ (by simp) (by simp)
  let Y : Finset V := {r,a,b}
  have hra : r ≠ a := by intro e; subst a; simp at ha
  have hrb : r ≠ b := by intro e; subst b; simp at hb
  have hY (v : V) (hv : v ∈ Y) : v = r ∨ v = a ∨ v = b := by simpa [Y] using hv
  have era : ¬ G.Adj r a := fun e => by have h := dist_eq_one_iff_adj.mpr e; omega
  have erb : ¬ G.Adj r b := fun e => by have h := dist_eq_one_iff_adj.mpr e; omega
  have hiY : G.IsIndepSet (Y : Set V) := by
    intro x hx y hy hxy e
    rcases hY x hx with h | h | h <;> subst x <;>
      rcases hY y hy with h | h | h <;> subst y
    · exact hxy rfl
    · exact era e
    · exact erb e
    · exact era e.symm
    · exact hxy rfl
    · exact hn e
    · exact erb e.symm
    · exact hn e.symm
    · exact hxy rfl
  have hy (y : V) (hy : y ∈ Y) : y ∉ I ∧ G.dist r y ≤ 2 := by
    rcases hY y hy with h | h | h <;> subst y
    · exact ⟨hri, by simp⟩
    · exact ⟨hai, by omega⟩
    · exact ⟨hbi, by omega⟩
  have hYc : Y.card = 3 := by simp [Y, hra, hrb, hab]
  obtain ⟨p, hp, hpc⟩ := hR c
  have heq (q : V) (hq : q ∈ R) (h : ∃ y ∈ Y, G.Adj y q) : q = p.1 := by
    let q' : (Q : Set V) := ⟨q, hRQ hq⟩
    obtain ⟨y, hy, e⟩ := h
    have hreach : (G.induce (Q : Set V)).Reachable q' c := by
      rcases hY y hy with he | he | he <;> subst y
      · have h₁ := dist_eq_one_iff_adj.mpr e
        have h₃ : G.dist r q = 3 := (show G.dist r q = 3 ∧ q ∉ I by
          simpa [Q, radius4Q] using hRQ hq).1
        omega
      · exact hc q' (Or.inl e)
      · exact hc q' (Or.inr e)
    exact congrArg Subtype.val (huniq q' p hq hp (hreach.trans hpc))
  have hle : (R.filter (fun q => ∃ y ∈ Y, G.Adj y q)).card ≤ 1 := by
    have hsub : R.filter (fun q => ∃ y ∈ Y, G.Adj y q) ⊆ {p.1} := by
      intro q hq
      obtain ⟨hq, hh⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_singleton.mpr (heq q hq hh)
    simpa using Finset.card_le_card hsub
  exact conjecture180_witnesses_of_dist_le_four_of_low_profit G hG r hr I hI hU h4
    R Y hRQ hiR hR hiY hy (by omega)

end WOWII180

#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_free_cover

#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_free_cover_or_shared

#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_low_switch
#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_paid_first_layer

#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_low_profit
#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_two_low_same_component
