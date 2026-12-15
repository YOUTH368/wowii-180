/- SPDX-License-Identifier: MIT -/
import RadiusFourHitDeficiencies

namespace WOWII180
open SimpleGraph

variable {V : Type*} [Fintype V] [Nontrivial V] [DecidableEq V]

/-- A matched owner can fund promotion of its own parent. Unmatched
pivots using the promoted parents can stay and keep their coverage. -/
theorem radius4_witnesses_of_matched_parent_owner_exchange
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I X Y C D Z : Finset V) (m : V → V)
    (hI : G.IsIndepSet (I : Set V)) (hWn : (radius4W G r I).Nonempty)
    (hstrict : RadiusFourStrict G r I)
    (hX : X ⊆ radius4W G r I) (hY : Y ⊆ radius4W G r I)
    (hiY : G.IsIndepSet (Y : Set V)) (budget : C.card + X.card ≤ Y.card)
    (hC : C ⊆ radius4U G r I)
    (hD : D ⊆ X) (hZ : Z ⊆ D)
    (mi : Set.InjOn m (D : Set V))
    (hm : ∀ x ∈ D, m x ∈ radius4U G r I ∧ G.Adj (m x) x) :
    let W := radius4W G r I
    let R := X \ Z
    let P := Z.image m
    let Covered (w : V) := w ∈ R ∨ ∃ q ∈ R ∪ C, G.Adj q w
    (∀ x ∈ X, x ∉ D → ∃ p ∈ C ∪ P, G.Adj p x) →
    (∀ w ∈ W, w ∈ X ∨ ∃ x ∈ X ∪ C, G.Adj x w) →
    (∀ z ∈ Z, ∀ w ∈ W, (w = z ∨ G.Adj z w) →
      ¬ Covered w → G.Adj (m z) w) →
    RadiusFourWitnesses G r I := by
  classical
  intro W R P Covered foothold cover repair
  let C' := C ∪ P
  have hP : P ⊆ radius4U G r I := by
    intro p hp
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hp
    exact (hm z (hZ hz)).1
  have hC' : C' ⊆ radius4U G r I := Finset.union_subset hC hP
  have hR : R ⊆ X := Finset.sdiff_subset
  have hZX := hZ.trans hD
  have hBudget : C'.card + R.card ≤ Y.card := by
    have hc := Finset.card_union_le C P
    have hp : P.card ≤ Z.card := Finset.card_image_le
    have hzx := Finset.card_le_card hZX
    have hcr : R.card = X.card - Z.card := Finset.card_sdiff_of_subset hZX
    change (C ∪ P).card + R.card ≤ Y.card
    omega
  have need (x : V) (hx : x ∈ R) (hn : ¬ ∃ c ∈ C', G.Adj c x) : x ∈ D := by
    by_contra hf
    exact hn (foothold x (hR hx) hf)
  refine radius4_witnesses_of_mixed_hole_cover G hG r hr I R Y C'
    hI hWn hstrict (hR.trans hX) hY hiY hBudget hC' ?_ m ?_ ?_
  · intro w hw
    by_cases hc : Covered w
    · rcases hc with h | ⟨p,hp,e⟩
      · exact Or.inl h
      · rcases Finset.mem_union.mp hp with hp | hp
        · exact Or.inr ⟨p,Finset.mem_union_left _ hp,e⟩
        · exact Or.inr ⟨p,Finset.mem_union_right _ (Finset.mem_union_left _ hp),e⟩
    · have hz : ∃ z ∈ Z, w = z ∨ G.Adj z w := by
        rcases cover w hw with hXw | ⟨p,hp,e⟩
        · by_cases h : w ∈ Z
          · exact ⟨w,h,Or.inl rfl⟩
          · exact False.elim (hc (Or.inl (Finset.mem_sdiff.mpr ⟨hXw,h⟩)))
        · rcases Finset.mem_union.mp hp with hp | hp
          · by_cases h : p ∈ Z
            · exact ⟨p,h,Or.inr e⟩
            · exact False.elim (hc (Or.inr
                ⟨p,Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp,h⟩),e⟩))
          · exact False.elim (hc (Or.inr ⟨p,Finset.mem_union_right _ hp,e⟩))
      obtain ⟨z,hz,he⟩ := hz
      exact Or.inr ⟨m z,Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z,hz,rfl⟩)),repair z hz w hw he hc⟩
  · exact mi.mono (fun x hx => need x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2)
  · intro x hx hn
    exact hm x (need x hx hn)

end WOWII180

#print axioms WOWII180.radius4_witnesses_of_matched_parent_owner_exchange
