/- SPDX-License-Identifier: MIT -/
import RadiusFour

namespace WOWII180
open SimpleGraph

variable {V : Type*}

/-- If there are no hard fourth-layer holes but a fourth-layer vertex
misses all free third-layer points, the pinned radius-four estimate holds. -/
theorem conjecture180_witnesses_of_dist_le_four_of_soft_hole
    [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I : Finset V)
    (hI : G.IsIndepSet (I : Set V)) (hW : radius4W G r I = ∅)
    (d : V) (hd : G.dist r d = 4)
    (hdQ : ∀ q ∈ radius4Q G r I, ¬ G.Adj q d) :
    ∃ (B : Finset V) (T : SimpleGraph V) (_ : DecidableRel T.Adj),
      I.filter (fun v => Even (G.dist r v)) ⊆ B ∧
      (G.induce (B : Set V)).IsBipartite ∧ T ≤ G ∧ T.IsTree ∧
      1 + I.card + (Finset.univ.filter (fun v => Even (G.dist r v))).card ≤
        (Finset.univ.filter (fun v => T.degree v = 1)).card + B.card := by
  classical
  let Q := radius4Q G r I
  let U := radius4U G r I
  have hdI : d ∉ I := by
    intro hdi
    obtain ⟨u, e, hu⟩ := exists_previous_layer G hG r d (by omega)
    have hu3 : G.dist r u = 3 := by omega
    have hui : u ∉ I := fun hi => hI hi hdi e.ne e
    exact hdQ u (by simp [radius4Q, hu3, hui]) e
  obtain ⟨v, hvI, hvdist⟩ : ∃ v, v ∉ I ∧ G.dist r v ≤ 1 := by
    by_cases hi : r ∈ I
    · obtain ⟨w, e, _⟩ := exists_previous_layer G hG d r (by
        rw [dist_comm]; omega)
      exact ⟨w, fun hw => hI hw hi e.ne e, by
        rw [dist_eq_one_iff_adj.mpr e.symm]⟩
    · exact ⟨r, hi, by simp⟩
  have hdv : d ≠ v := by intro e; rw [e] at hd; omega
  have hdev : ¬ G.Adj d v := by
    intro e
    have h := layer_distance_le_succ_of_adj G hG r e.symm
    omega
  obtain ⟨R, hRQ, hiR, hR⟩ := exists_independent_component_representatives G Q
  have hqd (q : V) (hq : q ∈ R) : G.dist r q = 3 := by
    have h : G.dist r q = 3 ∧ q ∉ I := by simpa [Q,radius4Q] using hRQ hq
    exact h.1
  have hDemand (u : V) (hu : u ∈ R ∪ U) : G.dist r u = 3 := by
    rcases Finset.mem_union.mp hu with h | h
    · exact hqd u h
    · have hu : u ∈ I ∧ G.dist r u = 3 ∧ ¬ ∃ q ∈ Q, G.Adj u q := by
        simpa only [U, Q, radius4U, Finset.mem_filter] using h
      exact hu.2.1
  obtain ⟨T, hTcard, hTdist, hTcov⟩ := exists_predecessor_cover G hG r _ hDemand
  have hTle := hTcard.trans (Finset.card_union_le R U)
  have hcov : ∀ u ∈ R ∪ (radius4U G r I \ (∅ : Finset V)), ∃ a ∈ T, G.Adj a u := by
    simpa [U] using hTcov
  obtain ⟨D, hD, hcost⟩ := radius_four_standard_budget G hG r hr I ∅ ∅ R T ∅
    (by simp) (by simp) hR hTdist hcov (by simp) (by simp [hW]) 1 (Or.inl rfl)
  let Y : Finset V := {d,v}
  have hiY : G.IsIndepSet (Y : Set V) := by
    intro a ha b hb hn e
    have ha' : a = d ∨ a = v := by simpa [Y] using ha
    have hb' : b = d ∨ b = v := by simpa [Y] using hb
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    · exact hn rfl
    · exact hdev e
    · exact hdev e.symm
    · exact hn rfl
  have hy (y : V) (hy : y ∈ Y) : y ∉ I ∧ y ∉ R ∧ y ∉ (∅ : Finset V) := by
    have h : y = d ∨ y = v := by simpa [Y] using hy
    rcases h with rfl | rfl
    · exact ⟨hdI, fun hh => by have := hqd _ hh; omega, by simp⟩
    · exact ⟨hvI, fun hh => by have := hqd _ hh; omega, by simp⟩
  have hsep (y : V) (hy : y ∈ Y) (z : V) (hz : z ∈ R ∪ (∅ : Finset V)) :
      ¬ G.Adj y z := by
    have hzR : z ∈ R := by simpa using hz
    have h : y = d ∨ y = v := by simpa [Y] using hy
    rcases h with rfl | rfl
    · exact fun e => hdQ z (hRQ hzR) e.symm
    · intro e
      have h₁ := layer_distance_le_succ_of_adj G hG r e
      have h₂ := hqd z hzR
      omega
  obtain ⟨B, hBI, hB, hBcard⟩ := radius4_bipartite_of_extension G hG r
    I R ∅ Y hI hRQ hiR (by simp) (by simp) hiY hy hsep
  have hY : Y.card = 2 := by simp [Y, hdv]
  have hJU := radius4J_add_radius4U_card G r I
  change T.card ≤ R.card + (radius4U G r I).card at hTle
  simp only [Finset.card_empty, Nat.add_zero] at hBcard hcost
  exact radius_four_witnesses_of_budget G hG r I hI D B (R.card + 1)
    hD hB ((Finset.filter_subset _ _).trans hBI) (by omega) (by omega)

/-- Three no-hard-hole cases: a pinned root, a live paid third-layer
point, or a soft fourth-layer hole. -/
theorem conjecture180_witnesses_of_dist_le_four_of_no_hard_holes
    [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I : Finset V)
    (hI : G.IsIndepSet (I : Set V)) (hW : radius4W G r I = ∅)
    (h : r ∈ I ∨ (radius4U G r I).Nonempty ∨
      ∃ d, G.dist r d = 4 ∧ ∀ q ∈ radius4Q G r I, ¬ G.Adj q d) :
    ∃ (B : Finset V) (T : SimpleGraph V) (_ : DecidableRel T.Adj),
      I.filter (fun v => Even (G.dist r v)) ⊆ B ∧
      (G.induce (B : Set V)).IsBipartite ∧ T ≤ G ∧ T.IsTree ∧
      1 + I.card + (Finset.univ.filter (fun v => Even (G.dist r v))).card ≤
        (Finset.univ.filter (fun v => T.degree v = 1)).card + B.card := by
  classical
  have viaLive (hl : r ∉ I → (radius4U G r I \ (∅ : Finset V)).Nonempty) :=
    conjecture180_witnesses_of_dist_le_four_of_repair_or_root_mem G hG r hr I ∅ ∅ ∅ ∅
      hI (by simp) (by simp) (by simp) hl (by simp) (by simp [hW]) (by simp) (by simp) (by simp)
  rcases h with hri | hu | ⟨d, hd, hdQ⟩
  · exact viaLive (fun hr => (hr hri).elim)
  · exact viaLive (fun _ => by simpa using hu)
  · exact conjecture180_witnesses_of_dist_le_four_of_soft_hole G hG r hr I hI hW d hd hdQ

end WOWII180

#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_soft_hole
#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_no_hard_holes
