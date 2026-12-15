/- SPDX-License-Identifier: MIT -/
import RadiusFourMatchedOwnerExchange

namespace WOWII180
open SimpleGraph

variable {V : Type*} [Fintype V] [Nontrivial V] [DecidableEq V]

/-- Group pivots by one selected hard parent. In each group of size
at least two, reserve the parent and omit just one sponsor that the
parent can replace on all coverage not already supplied by the old reserve. -/
theorem radius4_witnesses_of_shared_parent_sponsors
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I X Y C : Finset V) (m : V → V)
    (hI : G.IsIndepSet (I : Set V)) (hWn : (radius4W G r I).Nonempty)
    (hstrict : RadiusFourStrict G r I)
    (hX : X ⊆ radius4W G r I) (hY : Y ⊆ radius4W G r I)
    (hiY : G.IsIndepSet (Y : Set V)) (budget : C.card + X.card ≤ Y.card)
    (hC : C ⊆ radius4U G r I)
    (hm : ∀ x ∈ X, m x ∈ radius4U G r I ∧ G.Adj (m x) x)
    (cover : ∀ w ∈ radius4W G r I, w ∈ X ∨ ∃ x ∈ X ∪ C, G.Adj x w)
    (sponsor : ∀ p ∉ C, (∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ m x = p ∧ m y = p) →
      ∃ z ∈ X, m z = p ∧
        ∀ w ∈ radius4W G r I, (w = z ∨ G.Adj z w) →
          (¬ ∃ c ∈ C, G.Adj c w) → G.Adj p w) :
    RadiusFourWitnesses G r I := by
  classical
  let U := radius4U G r I
  let W := radius4W G r I
  let P := U.filter (fun p => p ∉ C ∧
    ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ m x = p ∧ m y = p)
  have hz (p : V) (hp : p ∈ P) : ∃ z ∈ X, m z = p ∧
      ∀ w ∈ W, (w = z ∨ G.Adj z w) →
        (¬ ∃ c ∈ C, G.Adj c w) → G.Adj p w :=
    sponsor p (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hp).2.2
  let z (p : V) : V := if hp : p ∈ P then Classical.choose (hz p hp) else r
  have hzp (p : V) (hp : p ∈ P) : z p ∈ X ∧ m (z p) = p ∧
      ∀ w ∈ W, (w = z p ∨ G.Adj (z p) w) →
        (¬ ∃ c ∈ C, G.Adj c w) → G.Adj p w := by
    simpa [z,hp] using Classical.choose_spec (hz p hp)
  let Z := P.image z
  let R := X \ Z
  let C' := C ∪ P
  have hP : P ⊆ U := Finset.filter_subset _ _
  have hZ : Z ⊆ X := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    exact (hzp p hp).1
  have hzi : Set.InjOn z (P : Set V) := by
    intro p hp q hq he
    exact ((hzp p hp).2.1).symm.trans ((congrArg m he).trans (hzp q hq).2.1)
  have hZP : Z.card = P.card := Finset.card_image_of_injOn hzi
  have hBudget : C'.card + R.card ≤ Y.card := by
    have hc := Finset.card_union_le C P
    have hzx := Finset.card_le_card hZ
    have hr : R.card = X.card - Z.card := Finset.card_sdiff_of_subset hZ
    change (C ∪ P).card + R.card ≤ Y.card
    omega
  have hR : R ⊆ X := Finset.sdiff_subset
  have remCover (w : V) (hw : w ∈ W) : w ∈ R ∨ ∃ p ∈ R ∪ C', G.Adj p w := by
    by_cases hc : ∃ c ∈ C, G.Adj c w
    · obtain ⟨c,hc,e⟩ := hc
      exact Or.inr ⟨c,Finset.mem_union_right _ (Finset.mem_union_left _ hc),e⟩
    · have repair (x : V) (hx : x ∈ Z) (he : w = x ∨ G.Adj x w) :
        w ∈ R ∨ ∃ p ∈ R ∪ C', G.Adj p w := by
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
        exact Or.inr ⟨p,Finset.mem_union_right _ (Finset.mem_union_right _ hp),
          (hzp p hp).2.2 w hw he hc⟩
      rcases cover w hw with h | ⟨x,hx,e⟩
      · by_cases zh : w ∈ Z
        · exact repair w zh (Or.inl rfl)
        · exact Or.inl (Finset.mem_sdiff.mpr ⟨h,zh⟩)
      · rcases Finset.mem_union.mp hx with h | h
        · by_cases zh : x ∈ Z
          · exact repair x zh (Or.inr e)
          · exact Or.inr ⟨x,Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h,zh⟩),e⟩
        · exact False.elim (hc ⟨x,h,e⟩)
  refine radius4_witnesses_of_mixed_hole_cover G hG r hr I R Y C'
    hI hWn hstrict (hR.trans hX) hY hiY hBudget (Finset.union_subset hC hP) remCover m ?_ ?_
  · intro x hx y hy he
    by_contra hn
    obtain ⟨hx,hxn⟩ := Finset.mem_filter.mp hx
    have hy' := hR (Finset.mem_filter.mp hy).1
    obtain ⟨hu,e⟩ := hm x (hR hx)
    have hnC : m x ∉ C := fun hc => hxn ⟨m x,Finset.mem_union_left _ hc,e⟩
    have hp : m x ∈ P := Finset.mem_filter.mpr ⟨hu,hnC,x,hR hx,y,hy',hn,rfl,he.symm⟩
    exact hxn ⟨m x,Finset.mem_union_right _ hp,e⟩
  · intro x hx _
    exact hm x (hR hx)

end WOWII180

#print axioms WOWII180.radius4_witnesses_of_shared_parent_sponsors
