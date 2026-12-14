/- SPDX-License-Identifier: MIT -/
import RadiusFourParentSurplus

namespace WOWII180
open SimpleGraph

variable {V : Type*} [Fintype V] [Nontrivial V] [DecidableEq V]

/-- A pivot can attach through another pivot or through one extra vertex
adjacent to Q, while dropping its original parent's demand. -/
theorem conjecture180_witnesses_of_dist_le_four_of_linked_pivot
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I X Y A : Finset V) (x p z : V)
    (hI : G.IsIndepSet (I : Set V)) (hX : X ⊆ radius4W G r I)
    (hY : Y ⊆ radius4W G r I) (hiY : G.IsIndepSet (Y : Set V))
    (hcover : ∀ w ∈ radius4W G r I, w ∈ X ∨ ∃ y ∈ X, G.Adj y w)
    (hcost : X.card + X.card ≤ Y.card + 1)
    (hx : x ∈ X) (hp : p ∈ radius4U G r I) (ep : G.Adj p x)
    (hothers : ∀ y ∈ X.erase x, ¬ G.Adj p y)
    (hAc : A.card ≤ 1)
    (hA : ∀ a ∈ A, ∃ q ∈ radius4Q G r I, G.Adj q a)
    (hz : z ∈ X.erase x ∪ A) (ez : G.Adj x z) :
    RadiusFourWitnesses G r I := by
  classical
  let U := radius4U G r I
  have hxpos := Finset.card_pos.mpr (show X.Nonempty from ⟨x,hx⟩)
  have hYpos : 0 < Y.card := by omega
  by_cases hLive : (U \ {p}).Nonempty
  swap
  · refine conjecture180_witnesses_of_dist_le_four_of_parent_cover G hG r hr I {p} Y hI
      (by simpa using hp) (by simp) ?_ hY hiY (by simpa using hYpos)
    intro w hw
    obtain ⟨t,ht,et⟩ := (radius4W_has_parent G hG r I hI w hw).2.2
    have e : t = p := by
      by_contra hn
      exact hLive ⟨t,Finset.mem_sdiff.mpr ⟨ht,by simpa using hn⟩⟩
    exact ⟨p,by simp,e ▸ et⟩
  let D := X.erase x
  have hpar (y : V) (hy : y ∈ D) : ∃ t ∈ U \ {p}, G.Adj t y := by
    obtain ⟨t,ht,e⟩ := (radius4W_has_parent G hG r I hI y (hX (Finset.mem_erase.mp hy).2)).2.2
    have hn : t ≠ p := fun h => hothers y hy (h ▸ e)
    exact ⟨t,Finset.mem_sdiff.mpr ⟨ht,by simpa using hn⟩,e⟩
  let m (y : V) := if h : y ∈ D then Classical.choose (hpar y h) else r
  have hm (y : V) (hy : y ∈ D) : m y ∈ U \ {p} ∧ G.Adj (m y) y := by
    simpa [m,hy] using Classical.choose_spec (hpar y hy)
  let P := D.image m
  have hP : P ⊆ U \ {p} := by
    intro t ht
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp ht
    exact (hm y hy).1
  let F := X ∪ A
  have hF : ∀ y ∈ D ∪ A, ∃ t ∈ radius4Q G r I ∪ radius4J G r I ∪ P, G.Adj t y := by
    intro y hy
    rcases Finset.mem_union.mp hy with hd | ha
    · exact ⟨m y,Finset.mem_union_right _ (Finset.mem_image_of_mem _ hd),(hm y hd).2⟩
    · obtain ⟨q,hq,eq⟩ := hA y ha
      exact ⟨q,Finset.mem_union_left _ (Finset.mem_union_left _ hq),eq⟩
  have hDF : D ∪ A ⊆ F := Finset.union_subset_union (Finset.erase_subset _ _) (fun _ h => h)
  have hcP : P.card ≤ D.card := Finset.card_image_le
  have hcD : D.card = X.card - 1 := Finset.card_erase_of_mem hx
  have hcF : F.card ≤ X.card + A.card := Finset.card_union_le _ _
  refine conjecture180_witnesses_of_dist_le_four_of_repair_or_root_mem
    G hG r hr I {p} P F Y hI (by simpa using hp) hP ?_ (fun _ => hLive) ?_ ?_ hY hiY ?_
  · intro t ht
    obtain rfl := Finset.mem_singleton.mp ht
    exact ⟨x,Finset.mem_union_left _ hx,ep.symm⟩
  · intro y
    by_cases hy : y.1 = x
    · let zf : (F : Set V) := ⟨z,hDF hz⟩
      have e : (G.induce (F : Set V)).Adj y zf := by
        change G.Adj y.1 z
        rw [hy]
        exact ez
      exact ⟨zf,e.reachable,hF z hz⟩
    · have hd : y.1 ∈ D ∪ A := by
        rcases Finset.mem_union.mp y.2 with hyX | hyA
        · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hy,hyX⟩)
        · exact Finset.mem_union_right _ hyA
      exact ⟨y,Reachable.rfl,hF y.1 hd⟩
  · intro w hw
    rcases hcover w hw with hwX | ⟨y,hy,ey⟩
    · exact Or.inl (Finset.mem_union_left _ hwX)
    · exact Or.inr ⟨y,Finset.mem_union_right _ (Finset.mem_union_left _ hy),ey⟩
  · rw [Finset.card_singleton]
    omega

/-- The direct twice-minus-one budget suffices unless the dominating pivots
are independent, unanchored, and have pairwise distinct sole parents. -/
theorem conjecture180_witnesses_of_dist_le_four_of_short_pivots_with_link
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I X Y : Finset V)
    (hI : G.IsIndepSet (I : Set V)) (hX : X ⊆ radius4W G r I)
    (hY : Y ⊆ radius4W G r I) (hiY : G.IsIndepSet (Y : Set V))
    (hcover : ∀ w ∈ radius4W G r I, w ∈ X ∨ ∃ y ∈ X, G.Adj y w)
    (hcost : X.card + X.card ≤ Y.card + 1)
    (hlink : ∃ x ∈ X, ∃ z, G.Adj x z ∧ (z ∈ X ∨ z ∈ I ∧ G.dist r z = 4)) :
    RadiusFourWitnesses G r I := by
  classical
  let U := radius4U G r I
  by_cases hShared : ∃ a ∈ X, ∃ b ∈ X, a ≠ b ∧ ∃ p ∈ U, G.Adj p a ∧ G.Adj p b
  · exact conjecture180_witnesses_of_dist_le_four_of_non_private_pivot_parents
      G hG r hr I X Y hI hX hY hiY hcover hcost (Or.inl hShared)
  obtain ⟨x,hx,z,e,hz⟩ := hlink
  obtain ⟨p,hp,ep⟩ := (radius4W_has_parent G hG r I hI x (hX hx)).2.2
  have hother : ∀ y ∈ X.erase x, ¬ G.Adj p y := by
    intro y hy ey
    obtain ⟨hne,hy'⟩ := Finset.mem_erase.mp hy
    exact hShared ⟨y,hy',x,hx,hne,p,hp,ey,ep⟩
  rcases hz with hzX | ⟨hzI,hz4⟩
  · exact conjecture180_witnesses_of_dist_le_four_of_linked_pivot G hG r hr I X Y ∅ x p z
      hI hX hY hiY hcover hcost hx hp ep hother (by simp) (by simp)
      (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨e.ne.symm,hzX⟩)) e
  · obtain ⟨q,eq,hq⟩ := exists_previous_layer G hG r z (by omega)
    have hq3 : G.dist r q = 3 := by omega
    have hqI : q ∉ I := fun h => hI h hzI eq.ne eq
    have hqQ : q ∈ radius4Q G r I := by simp [radius4Q,hq3,hqI]
    refine conjecture180_witnesses_of_dist_le_four_of_linked_pivot G hG r hr I X Y {z} x p z
      hI hX hY hiY hcover hcost hx hp ep hother (by simp) ?_
      (Finset.mem_union_right _ (by simp)) e
    intro a ha
    obtain rfl := Finset.mem_singleton.mp ha
    exact ⟨q,hqQ,eq⟩

end WOWII180
#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_linked_pivot
#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_short_pivots_with_link
