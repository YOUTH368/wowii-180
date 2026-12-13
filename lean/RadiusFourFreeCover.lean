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

end WOWII180

#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_free_cover

#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_free_cover_or_shared
