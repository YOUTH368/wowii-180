/-
SPDX-License-Identifier: MIT
Certificates for the join case of Section 50.
-/
import PinnedFour
import DominatingPath

namespace WOWII180

open SimpleGraph

variable {V : Type*}

/-- Every possible edge across the cut X / Xᶜ is present. -/
def IsCompleteAcross (G : SimpleGraph V) (X : Set V) : Prop :=
  ∀ ⦃x y⦄, x ∈ X → y ∉ X → G.Adj x y

/-- If the complement is disconnected, the component of any root that
cannot reach all vertices induces a nontrivial complete cut in the graph. -/
theorem exists_complete_cut_of_compl_not_connected (G : SimpleGraph V) [Nonempty V]
    (h : ¬ Gᶜ.Connected) :
    ∃ X : Set V, X.Nonempty ∧ Xᶜ.Nonempty ∧ IsCompleteAcross G X := by
  classical
  have H : ∃ r y : V, ¬ Gᶜ.Reachable r y := by
    by_contra! hn
    exact h (SimpleGraph.Connected.mk hn)
  obtain ⟨r, y, hy⟩ := H
  let X : Set V := {v | Gᶜ.Reachable r v}
  refine ⟨X, ⟨r, SimpleGraph.Reachable.refl r⟩, ⟨y, hy⟩, ?_⟩
  intro a b ha hb
  by_contra hab
  have hne : a ≠ b := fun he => hb (he ▸ ha)
  have e : Gᶜ.Adj a b := (SimpleGraph.compl_adj G a b).mpr ⟨hne, hab⟩
  exact hb ((show Gᶜ.Reachable r a from ha).trans e.reachable)

/-- Independent sets cannot cross a complete cut. -/
theorem indepSet_subset_one_side (G : SimpleGraph V) {X I : Set V}
    (hX : IsCompleteAcross G X) (hI : G.IsIndepSet I) :
    I ⊆ X ∨ I ⊆ Xᶜ := by
  classical
  by_cases h : I ⊆ X
  · exact Or.inl h
  · right
    obtain ⟨y, hyI, hyX⟩ : ∃ y ∈ I, y ∉ X := by
      by_contra hn
      apply h
      intro z hz
      by_contra hf
      exact hn ⟨z, hz, hf⟩
    intro x hx
    show x ∉ X
    intro hxX
    have e := hX hxX hyX
    exact hI hx hyI e.ne e

/-- Two points on opposite sides of a complete cut form a connected
dominating set. -/
theorem cross_pair_dominating (G : SimpleGraph V) {X : Set V}
    (hX : IsCompleteAcross G X) {a b : V} (ha : a ∈ X) (hb : b ∉ X) :
    IsConnectedDominating G ({a,b} : Set V) := by
  classical
  let D : Set V := {a,b}
  let aa : D := ⟨a, by simp [D]⟩
  let bb : D := ⟨b, by simp [D]⟩
  have e : (G.induce D).Adj aa bb := hX ha hb
  have reach (z : D) : (G.induce D).Reachable aa z := by
    have hz : z.1 = a ∨ z.1 = b := by simpa only [D, Set.mem_insert_iff, Set.mem_singleton_iff] using z.2
    rcases hz with he | he
    · rw [show z = aa from Subtype.ext he]
    · rw [show z = bb from Subtype.ext he]
      exact e.reachable
  have : Nonempty D := ⟨aa⟩
  refine ⟨SimpleGraph.Connected.mk (fun x y => (reach x).symm.trans (reach y)), ?_⟩
  intro z
  by_cases hz : z ∈ X
  · exact Or.inr ⟨b, bb.2, (hX hz hb).symm⟩
  · exact Or.inr ⟨a, aa.2, hX ha hz⟩

/-- A vertex adjacent to all other vertices dominates by itself. -/
theorem universal_singleton_dominating (G : SimpleGraph V) {r : V}
    (h : ∀ v, r ≠ v → G.Adj r v) : IsConnectedDominating G ({r} : Set V) := by
  classical
  have : Nonempty ({r} : Set V) := ⟨⟨r, by simp⟩⟩
  refine ⟨SimpleGraph.Connected.of_subsingleton, ?_⟩
  intro v
  by_cases he : r = v
  · exact Or.inl (Set.mem_singleton_iff.mpr he.symm)
  · exact Or.inr ⟨r, Set.mem_singleton r, h v he⟩

/-- The union of two independent sets induces a bipartite graph, even if
the two sets are not disjoint. -/
theorem bipartite_union_of_indepSets (G : SimpleGraph V) {X Y : Set V}
    (hX : G.IsIndepSet X) (hY : G.IsIndepSet Y) :
    (G.induce (X ∪ Y)).IsBipartite := by
  classical
  refine ⟨Coloring.mk (fun u : (X ∪ Y : Set V) => if u.val ∈ X then (0 : Fin 2) else 1) ?_⟩
  intro u v edge
  have e : G.Adj u.1 v.1 := edge
  have hu : u.1 ∈ X ∨ u.1 ∈ Y := u.2
  have hv : v.1 ∈ X ∨ v.1 ∈ Y := v.2
  change (if u.1 ∈ X then (0 : Fin 2) else 1) ≠ (if v.1 ∈ X then 0 else 1)
  by_cases hux : u.1 ∈ X <;> by_cases hvx : v.1 ∈ X
  · exact (hX hux hvx e.ne e).elim
  · simp [hux, hvx]
  · simp [hux, hvx]
  · exact (hY (hu.resolve_left hux) (hv.resolve_left hvx) e.ne e).elim

/-- In a nontrivial complete cut, a nonadjacent vertex distinct from the
root is at distance two from the root. -/
theorem dist_eq_two_of_complete_cut_nonedge (G : SimpleGraph V) {X : Set V}
    (hX : IsCompleteAcross G X) (hY : Xᶜ.Nonempty)
    {r v : V} (hr : r ∈ X) (hne : r ≠ v) (hno : ¬ G.Adj r v) :
    G.dist r v = 2 := by
  have hv : v ∈ X := by
    by_contra hn
    exact hno (hX hr hn)
  obtain ⟨y, hy⟩ := hY
  have e : G.edist r v = 2 :=
    G.edist_eq_two_iff.mpr ⟨hne, hno, ⟨y, G.mem_commonNeighbors.mpr ⟨hX hr hy, hX hv hy⟩⟩⟩
  rw [SimpleGraph.dist, e]
  rfl

/-- The cross pair costs at most one whenever one endpoint is free. -/
theorem cross_pair_paid_le_one [DecidableEq V] (G : SimpleGraph V) {X : Set V}
    (hX : IsCompleteAcross G X) {a b : V} (ha : a ∈ X) (hb : b ∉ X)
    (paid : V → Prop) [DecidablePred paid] (hfree : ¬ paid a ∨ ¬ paid b) :
    ∃ D : Finset V, a ∈ D ∧ b ∈ D ∧ (D.filter paid).card ≤ 1 ∧
      IsConnectedDominating G (D : Set V) := by
  classical
  let D : Finset V := {a,b}
  have hc : D.card ≤ 2 := by
    have h := Finset.card_insert_le a ({b} : Finset V)
    simpa [D] using h
  have hlt : (D.filter paid).card < D.card := by
    apply Finset.card_lt_card
    apply Finset.filter_ssubset.mpr
    rcases hfree with hf | hf
    · exact ⟨a, by simp [D], hf⟩
    · exact ⟨b, by simp [D], hf⟩
  exact ⟨D, by simp [D], by simp [D], by omega, by simpa [D] using cross_pair_dominating G hX ha hb⟩

/-- With the even side chosen, and independent set entirely on the root
side of the complete cut, the pair containing the root costs at most one. -/
theorem even_join_pair_paid_le_one [DecidableEq V] (G : SimpleGraph V)
    {X I : Set V} (hX : IsCompleteAcross G X) (hI : I ⊆ X)
    {r y : V} (hr : r ∈ X) (hy : y ∉ X) :
    let paid := fun v => Even (G.dist r v) ∨ v ∈ I
    ∃ _ : DecidablePred paid, ∃ D : Finset V, r ∈ D ∧ y ∈ D ∧
      (D.filter paid).card ≤ 1 ∧ IsConnectedDominating G (D : Set V) := by
  classical
  let paid : V → Prop := fun v => Even (G.dist r v) ∨ v ∈ I
  let inst : DecidablePred paid := Classical.decPred _
  have hf : ¬ paid y := by
    rintro (he | hi)
    · rw [G.dist_eq_one_iff_adj.mpr (hX hr hy)] at he
      exact (by decide : ¬ Even (1 : ℕ)) he
    · exact hy (hI hi)
  exact ⟨inst, @cross_pair_paid_le_one V _ G X hX r y hr hy paid inst (Or.inr hf)⟩

/-- With the odd side chosen and the root outside the independent set,
the cross pair containing it costs at most one. -/
theorem odd_join_pair_paid_le_one [DecidableEq V] (G : SimpleGraph V)
    {X I : Set V} (hX : IsCompleteAcross G X)
    {r y : V} (hr : r ∈ X) (hy : y ∉ X) (hrI : r ∉ I) :
    let paid := fun v => Odd (G.dist r v) ∨ v ∈ I
    ∃ _ : DecidablePred paid, ∃ D : Finset V, r ∈ D ∧ y ∈ D ∧
      (D.filter paid).card ≤ 1 ∧ IsConnectedDominating G (D : Set V) := by
  classical
  let paid : V → Prop := fun v => Odd (G.dist r v) ∨ v ∈ I
  let inst : DecidablePred paid := Classical.decPred _
  have hf : ¬ paid r := by
    rintro (he | hi)
    · simp at he
    · exact hrI hi
  exact ⟨inst, @cross_pair_paid_le_one V _ G X hX r y hr hy paid inst (Or.inl hf)⟩

end WOWII180

#print axioms WOWII180.exists_complete_cut_of_compl_not_connected
#print axioms WOWII180.indepSet_subset_one_side
#print axioms WOWII180.cross_pair_dominating
#print axioms WOWII180.universal_singleton_dominating
#print axioms WOWII180.bipartite_union_of_indepSets
#print axioms WOWII180.dist_eq_two_of_complete_cut_nonedge
#print axioms WOWII180.cross_pair_paid_le_one
#print axioms WOWII180.even_join_pair_paid_le_one
#print axioms WOWII180.odd_join_pair_paid_le_one
