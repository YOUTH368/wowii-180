/- SPDX-License-Identifier: MIT -/
import RadiusFourParentSurplus

namespace WOWII180
open SimpleGraph

variable {V : Type*} [Fintype V] [Nontrivial V] [DecidableEq V]

/-- Retained parents may cover holes directly, while unused parents
adjacent to retained pivots repay units of the repair budget. -/
theorem conjecture180_witnesses_of_dist_le_four_of_parent_and_pivot_cover
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I X Y P : Finset V)
    (hI : G.IsIndepSet (I : Set V)) (hY : Y ⊆ radius4W G r I)
    (hiY : G.IsIndepSet (Y : Set V))
    (hP : P ⊆ radius4U G r I) (hPn : P.Nonempty)
    (hpar : ∀ x ∈ X, ∃ p ∈ P, G.Adj p x)
    (hcover : ∀ w ∈ radius4W G r I, w ∈ X ∨ ∃ x ∈ P ∪ X, G.Adj x w)
    (hcost : P.card + X.card ≤ Y.card +
      ((radius4U G r I).filter (fun p => ∃ x ∈ X, G.Adj p x) \ P).card) :
    RadiusFourWitnesses G r I := by
  classical
  let O := (radius4U G r I).filter (fun p => ∃ x ∈ X, G.Adj p x) \ P
  have hP' : P ⊆ radius4U G r I \ O := by
    intro p hp
    exact Finset.mem_sdiff.mpr ⟨hP hp, fun ho => (Finset.mem_sdiff.mp ho).2 hp⟩
  refine conjecture180_witnesses_of_dist_le_four_of_repair_or_root_mem
    G hG r hr I O P X Y hI (fun p hp => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1)
    hP' ?_ ?_ ?_ ?_ hY hiY hcost
  · intro p hp
    obtain ⟨x,hx,e⟩ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
    exact ⟨x,hx,e.symm⟩
  · intro _
    obtain ⟨p,hp⟩ := hPn
    exact ⟨p,hP' hp⟩
  · intro x
    obtain ⟨p,hp,e⟩ := hpar x.1 x.2
    exact ⟨x,Reachable.rfl,p,Finset.mem_union_right _ hp,e⟩
  · intro w hw
    exact (hcover w hw).imp id (fun ⟨x,hx,e⟩ => ⟨x,(Finset.mem_union.mp hx).elim
      (fun hp => Finset.mem_union_left _ (Finset.mem_union_right _ hp))
      (Finset.mem_union_right _),e⟩)

/-- A pivot is redundant if the retained parents cover its whole closed
hole neighborhood. Dropping it pays for one unit without normalization. -/
theorem conjecture180_witnesses_of_dist_le_four_of_redundant_pivot
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I X Y P : Finset V) (a : V)
    (hI : G.IsIndepSet (I : Set V)) (hY : Y ⊆ radius4W G r I)
    (hiY : G.IsIndepSet (Y : Set V))
    (hP : P ⊆ radius4U G r I) (hPn : P.Nonempty)
    (hpar : ∀ x ∈ X, ∃ p ∈ P, G.Adj p x)
    (hcover : ∀ w ∈ radius4W G r I, w ∈ X ∨ ∃ x ∈ X, G.Adj x w)
    (ha : a ∈ X)
    (hcell : ∀ w ∈ radius4W G r I, w = a ∨ G.Adj a w → ∃ p ∈ P, G.Adj p w)
    (hcost : P.card + X.card ≤ Y.card + 1) :
    RadiusFourWitnesses G r I := by
  classical
  refine conjecture180_witnesses_of_dist_le_four_of_parent_and_pivot_cover G hG r hr I
    (X.erase a) Y P hI hY hiY hP hPn (fun x hx => hpar x (Finset.mem_erase.mp hx).2) ?_ ?_
  · intro w hw
    by_cases ha' : w = a ∨ G.Adj a w
    · obtain ⟨p,hp,e⟩ := hcell w hw ha'
      exact Or.inr ⟨p,Finset.mem_union_left _ hp,e⟩
    · rcases hcover w hw with h | ⟨x,hx,e⟩
      · exact Or.inl (Finset.mem_erase.mpr ⟨fun hn => ha' (Or.inl hn),h⟩)
      · have hn : x ≠ a := fun h => ha' (Or.inr (h ▸ e))
        exact Or.inr ⟨x,Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hn,hx⟩),e⟩
  · have hc := Finset.card_erase_of_mem ha
    have hp := Finset.card_pos.mpr (show X.Nonempty from ⟨a,ha⟩)
    omega

/-- After choosing retained parents, only holes not adjacent to them
consume pivot slots; one can choose at most one pivot per residual hole. -/
theorem conjecture180_witnesses_of_dist_le_four_of_few_residual_holes
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I X Y P : Finset V)
    (hI : G.IsIndepSet (I : Set V)) (hY : Y ⊆ radius4W G r I)
    (hiY : G.IsIndepSet (Y : Set V))
    (hP : P ⊆ radius4U G r I) (hPn : P.Nonempty)
    (hpar : ∀ x ∈ X, ∃ p ∈ P, G.Adj p x)
    (hcover : ∀ w ∈ radius4W G r I, w ∈ X ∨ ∃ x ∈ X, G.Adj x w)
    (hcost : P.card + ((radius4W G r I).filter (fun w => ¬ ∃ p ∈ P, G.Adj p w)).card ≤ Y.card) :
    RadiusFourWitnesses G r I := by
  classical
  let R := (radius4W G r I).filter (fun w => ¬ ∃ p ∈ P, G.Adj p w)
  have hc (w : V) (hw : w ∈ R) : ∃ x ∈ X, w = x ∨ G.Adj x w := by
    rcases hcover w (Finset.mem_filter.mp hw).1 with h | ⟨x,h,e⟩
    · exact ⟨w,h,Or.inl rfl⟩
    · exact ⟨x,h,Or.inr e⟩
  let m (w : V) := if h : w ∈ R then Classical.choose (hc w h) else r
  have hm (w : V) (hw : w ∈ R) : m w ∈ X ∧ (w = m w ∨ G.Adj (m w) w) := by
    simpa [m,hw] using Classical.choose_spec (hc w hw)
  let F := R.image m
  have hcard : F.card ≤ R.card := Finset.card_image_le
  refine conjecture180_witnesses_of_dist_le_four_of_parent_and_pivot_cover G hG r hr I
    F Y P hI hY hiY hP hPn ?_ ?_ ?_
  · intro v hv
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
    exact hpar _ (hm w hw).1
  · intro w hw
    by_cases hp : ∃ p ∈ P, G.Adj p w
    · obtain ⟨p,hp,e⟩ := hp
      exact Or.inr ⟨p,Finset.mem_union_left _ hp,e⟩
    · have hwR : w ∈ R := Finset.mem_filter.mpr ⟨hw,hp⟩
      have hmF : m w ∈ F := Finset.mem_image_of_mem _ hwR
      rcases (hm w hwR).2 with e | e
      · exact Or.inl (e ▸ hmF)
      · exact Or.inr ⟨m w,Finset.mem_union_right _ hmF,e⟩
  · change P.card + R.card ≤ Y.card at hcost
    omega

end WOWII180

#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_parent_and_pivot_cover
#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_redundant_pivot
#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_few_residual_holes
