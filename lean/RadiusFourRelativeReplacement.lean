/- SPDX-License-Identifier: MIT -/
import RadiusFourPromotedParents

namespace WOWII180
open SimpleGraph

variable {V : Type*} [Fintype V] [Nontrivial V] [DecidableEq V]

/-- A pivot can be exchanged for a parent if that parent covers what
the old reserve and the retained pivots do not already cover. Only
the retained pivots need a Hall certificate. -/
theorem radius4_witnesses_of_relative_parent_replacement
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I X Y C D : Finset V)
    (hI : G.IsIndepSet (I : Set V)) (hWn : (radius4W G r I).Nonempty)
    (hstrict : RadiusFourStrict G r I)
    (hX : X ⊆ radius4W G r I) (hY : Y ⊆ radius4W G r I)
    (hiY : G.IsIndepSet (Y : Set V)) (budget : C.card + X.card ≤ Y.card)
    (hC : C ⊆ radius4U G r I) (hD : D ⊆ X) :
    let W := radius4W G r I
    let U := radius4U G r I
    let R := X \ D
    let Q := R.filter (fun x => ¬ ∃ c ∈ C, G.Adj c x)
    let Covered (w : V) := w ∈ R ∨ ∃ q ∈ R ∪ C, G.Adj q w
    (∀ w ∈ W, w ∈ X ∨ ∃ x ∈ X ∪ C, G.Adj x w) →
    (∀ T ⊆ Q, T.card ≤ (exchangeParents G U T).card) →
    (∀ x ∈ D, ∃ p ∈ U, ∀ w ∈ W, (w = x ∨ G.Adj x w) →
      ¬ Covered w → G.Adj p w) →
    RadiusFourWitnesses G r I := by
  classical
  intro W U R Q Covered cover hall rep
  obtain ⟨f,hf⟩ : ∃ f : V → V,
      ∀ x ∈ D, f x ∈ U ∧ ∀ w ∈ W, (w = x ∨ G.Adj x w) →
        ¬ Covered w → G.Adj (f x) w := by
    have H (x : V) : ∃ p : V, (x ∈ D →
        p ∈ U ∧ ∀ w ∈ W, (w = x ∨ G.Adj x w) → ¬ Covered w → G.Adj p w) := by
      by_cases hx : x ∈ D
      · obtain ⟨p,hp,h⟩ := rep x hx
        exact ⟨p,fun _ => ⟨hp,h⟩⟩
      · exact ⟨r,fun h => False.elim (hx h)⟩
    choose f hf using H
    exact ⟨f,fun x hx => hf x hx⟩
  let P := D.image f
  let C' := C ∪ P
  have hP : P ⊆ U := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    exact (hf x hx).1
  have hC' : C' ⊆ U := Finset.union_subset hC hP
  have hR : R ⊆ X := Finset.sdiff_subset
  have hBudget : C'.card + R.card ≤ Y.card := by
    have hc := Finset.card_union_le C P
    have hp : P.card ≤ D.card := Finset.card_image_le
    have hdx := Finset.card_le_card hD
    have hr : R.card = X.card - D.card := Finset.card_sdiff_of_subset hD
    change (C ∪ P).card + R.card ≤ Y.card
    omega
  have newCover (w : V) (hw : w ∈ W) : w ∈ R ∨ ∃ q ∈ R ∪ C', G.Adj q w := by
    by_cases cov : Covered w
    · rcases cov with h | ⟨q,hq,e⟩
      · exact Or.inl h
      · exact Or.inr ⟨q,(Finset.union_subset_union (fun _ h => h)
          (Finset.subset_union_left : C ⊆ C ∪ P)) hq,e⟩
    · have xNear : ∃ x ∈ D, w = x ∨ G.Adj x w := by
        rcases cover w hw with hx | ⟨x,hx,e⟩
        · by_cases hd : w ∈ D
          · exact ⟨w,hd,Or.inl rfl⟩
          · exact False.elim (cov (Or.inl (Finset.mem_sdiff.mpr ⟨hx,hd⟩)))
        · rcases Finset.mem_union.mp hx with hX | hC
          · by_cases hd : x ∈ D
            · exact ⟨x,hd,Or.inr e⟩
            · exact False.elim (cov (Or.inr
                ⟨x,Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hX,hd⟩),e⟩))
          · exact False.elim (cov (Or.inr ⟨x,Finset.mem_union_right _ hC,e⟩))
      obtain ⟨x,hx,he⟩ := xNear
      have hp : f x ∈ P := Finset.mem_image.mpr ⟨x,hx,rfl⟩
      exact Or.inr ⟨f x,Finset.mem_union_right _ (Finset.mem_union_right _ hp),
        (hf x hx).2 w hw he cov⟩
  obtain ⟨m,mi,hm⟩ := parent_matching_of_hall G Q U hall
  have hsub : R.filter (fun x => ¬ ∃ c ∈ C', G.Adj c x) ⊆ Q := by
    intro x hx
    obtain ⟨hx,hn⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hx,fun ⟨c,hc,e⟩ => hn ⟨c,Finset.mem_union_left _ hc,e⟩⟩
  exact radius4_witnesses_of_mixed_hole_cover G hG r hr I R Y C'
    hI hWn hstrict (hR.trans hX) hY hiY hBudget hC' newCover m
    (mi.mono hsub) (fun x hx hn => hm x (hsub (Finset.mem_filter.mpr ⟨hx,hn⟩)))

end WOWII180

#print axioms WOWII180.radius4_witnesses_of_relative_parent_replacement
