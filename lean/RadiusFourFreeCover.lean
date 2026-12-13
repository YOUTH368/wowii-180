/- SPDX-License-Identifier: MIT -/
import RadiusFourSoft
import RadiusFourNormalize

namespace WOWII180
open SimpleGraph

variable {V : Type*} [Fintype V] [Nontrivial V] [DecidableEq V]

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
  obtain ⟨R, hRQ, hiR, hR⟩ := exists_independent_component_representatives G Q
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
  have small (Y : Finset V) (hiY : G.IsIndepSet (Y : Set V))
      (hy : ∀ y ∈ Y, y ∉ I ∧ G.dist r y ≤ 2)
      (hsep : ∀ y ∈ Y, G.dist r y = 2 → ∀ z ∈ Q, ¬ G.Adj y z) :
      ∃ B : Finset V, I ⊆ B ∧ (G.induce (B : Set V)).IsBipartite ∧
        B.card = I.card + R.card + Y.card := by
    simpa using radius4_bipartite_of_low_extension G hG r I R ∅ Y hI hRQ hiR
      (by simp) (by simp) hiY hy (fun y hY z hz hd => hsep y hY hd z (hRQ hz))
  have one := small {r} (by simp) (by simpa using hri) (by simp)
  rcases h with h3 | hn | ⟨Y, hY, hiY, hy, hsep⟩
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

end WOWII180

#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_free_cover
