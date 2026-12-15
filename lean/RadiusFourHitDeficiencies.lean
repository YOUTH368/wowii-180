/- SPDX-License-Identifier: MIT -/
import RadiusFourRelativeReplacement

namespace WOWII180
open SimpleGraph

variable {V : Type*}

/-- A finite parent neighborhood increases when its pivot set increases. -/
private theorem promotedParents_mono (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    {A B : Finset V} (h : A ⊆ B) :
    exchangeParents G U A ⊆ exchangeParents G U B := by
  intro p hp
  obtain ⟨hu,t,ht,e⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hu,t,h ht,e⟩

/-- Any violating subset contains an inclusion-minimal violation. -/
theorem exists_minimal_parent_deficiency
    (G : SimpleGraph V) [DecidableRel G.Adj] (U T : Finset V)
    (h : (exchangeParents G U T).card < T.card) :
    ∃ B ⊆ T, (exchangeParents G U B).card < B.card ∧
      ∀ A ⊂ B, A.card ≤ (exchangeParents G U A).card := by
  classical
  let cand := T.powerset.filter (fun A => (exchangeParents G U A).card < A.card)
  have hmem : T ∈ cand := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun _ h => h),h⟩
  obtain ⟨B,hB,hmin⟩ := Finset.exists_min_image cand Finset.card ⟨T,hmem⟩
  obtain ⟨hBT,hd⟩ := Finset.mem_filter.mp hB
  refine ⟨B,Finset.mem_powerset.mp hBT,hd,?_⟩
  intro A hAB
  by_contra! nh
  have ha : A ∈ cand := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (hAB.subset.trans (Finset.mem_powerset.mp hBT)),nh⟩
  exact (not_le_of_gt (Finset.card_lt_card hAB)) (hmin A ha)

variable [DecidableEq V]

/-- A minimal obstruction has exactly one fewer parent than pivot. -/
theorem minimal_parent_deficiency_eq_one
    (G : SimpleGraph V) [DecidableRel G.Adj] (U B : Finset V)
    (h : (exchangeParents G U B).card < B.card)
    (small : ∀ A ⊂ B, A.card ≤ (exchangeParents G U A).card) :
    (exchangeParents G U B).card + 1 = B.card := by
  have hn : B.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x,hx⟩ := hn
  have hb := small (B.erase x) (Finset.erase_ssubset hx)
  have hc := Finset.card_le_card (promotedParents_mono G U (Finset.erase_subset x B))
  rw [Finset.card_erase_of_mem hx] at hb
  omega

variable [Fintype V] [Nontrivial V]

/-- For any bounded boundary, it suffices to hit the parent sets of the
small inclusion-minimal Hall obstructions. -/
theorem radius4_witnesses_of_hitting_small_deficiencies
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I S X Y P Z : Finset V) (L : Finset V)
    (hI : G.IsIndepSet (I : Set V)) (hWn : (radius4W G r I).Nonempty)
    (hstrict : RadiusFourStrict G r I) :
    let W := radius4W G r I
    let U := radius4U G r I
    let N := exchangeParents G U
    let C := N S
    S ⊆ W → X ⊆ W → Y ⊆ W →
    G.IsIndepSet (S : Set V) → G.IsIndepSet (X : Set V) → G.IsIndepSet (Y : Set V) →
    Disjoint S X → Disjoint C (N X) →
    (∀ Q ⊆ W, G.IsIndepSet (Q : Set V) →
      (Q.card : ℤ) - (N Q).card ≤ (S.card : ℤ) - C.card) →
    (∀ Q ⊆ W, G.IsIndepSet (Q : Set V) →
      (Q.card : ℤ) - (N Q).card = (S.card : ℤ) - C.card → Q.card ≤ S.card) →
    exchangeBoundary G S X ⊆ L →
    (∀ A ⊆ L, A.card ≤ (C \ N (S \ A)).card + 1) →
    P ⊆ U → Z ⊆ X → P.card ≤ Z.card →
    (∀ T ⊆ X, T.card ≤ L.card → (N T).card < T.card →
      (∀ B ⊂ T, B.card ≤ (N B).card) → ∃ p ∈ P, p ∈ N T) →
    (∀ w ∈ W, w ∈ X ∨ ∃ x ∈ X ∪ C, G.Adj x w) →
    (∀ w ∈ W, (w ∈ Z ∨ ∃ z ∈ Z, G.Adj z w) →
      w ∈ X \ Z ∨ ∃ x ∈ (X \ Z) ∪ (C ∪ P), G.Adj x w) →
    C.card + X.card ≤ Y.card → RadiusFourWitnesses G r I := by
  classical
  intro W U N C hS hX hY iS iX iY dis pdis maxS maxSize boundary loses hp hz cost bad cover repair budget
  let X' := X \ Z
  let C' := C ∪ P
  let R := X'.filter (fun x => ¬ ∃ c ∈ C', G.Adj c x)
  have hX' : X' ⊆ X := Finset.sdiff_subset
  have hRX : R ⊆ X := (Finset.filter_subset _ _).trans hX'
  have hc : C'.card + X'.card ≤ Y.card := by
    have hd := Finset.card_union_le C P
    have he := Finset.card_sdiff_of_subset hz
    have hf := Finset.card_le_card hz
    change (C ∪ P).card + (X \ Z).card ≤ Y.card
    omega
  have hall (T : Finset V) (ht : T ⊆ R) : T.card ≤ (N T).card := by
    have hTX := ht.trans hRX
    let A := exchangeBoundary G S T
    have hA : A ⊆ L := (promotedParents_mono G S hTX).trans boundary
    have hbound := Finset.card_le_card hA
    have hPay := loses A hA
    have hTi : G.IsIndepSet (T : Set V) :=
      fun _ ha _ hb hne e => iX (hTX ha) (hTX hb) hne e
    by_cases hBig : L.card < T.card
    · have hbnd : (exchangeBoundary G S T).card < T.card := by
        change A.card < T.card
        omega
      have hh := independent_reserve_exchange_strict G U W S T hS (hTX.trans hX)
        iS hTi (dis.mono_right hTX) (pdis.mono_right (promotedParents_mono G U hTX))
        maxS maxSize hbnd
      change T.card + (C \ N (S \ A)).card + 1 ≤ (N T).card + A.card at hh
      omega
    · by_contra! hf
      obtain ⟨B,hBT,hBad,hMin⟩ := exists_minimal_parent_deficiency G U T hf
      have hbc := Finset.card_le_card hBT
      obtain ⟨p,hp,hnp⟩ := bad B (hBT.trans hTX) (by omega) hBad hMin
      obtain ⟨_,x,hx,e⟩ := Finset.mem_filter.mp hnp
      exact (Finset.mem_filter.mp (ht (hBT hx))).2 ⟨p,Finset.mem_union_right _ hp,e⟩
  obtain ⟨m,mi,hm⟩ := parent_matching_of_hall G R U hall
  refine radius4_witnesses_of_mixed_hole_cover G hG r hr I X' Y C'
    hI hWn hstrict (hX'.trans hX) hY iY hc
    (Finset.union_subset (Finset.filter_subset _ _) hp) ?_ m mi ?_
  · intro w hw
    rcases cover w hw with hm | ⟨x,hx,e⟩
    · by_cases hwZ : w ∈ Z
      · exact repair w hw (Or.inl hwZ)
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨hm,hwZ⟩)
    · rcases Finset.mem_union.mp hx with hX | hC
      · by_cases hxZ : x ∈ Z
        · exact repair w hw (Or.inr ⟨x,hxZ,e⟩)
        · exact Or.inr ⟨x,Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hX,hxZ⟩),e⟩
      · exact Or.inr ⟨x,Finset.mem_union_right _ (Finset.mem_union_left _ hC),e⟩
  · intro x hx hnc
    exact hm x (Finset.mem_filter.mpr ⟨hx,hnc⟩)

end WOWII180

#print axioms WOWII180.exists_minimal_parent_deficiency
#print axioms WOWII180.radius4_witnesses_of_hitting_small_deficiencies

#print axioms WOWII180.minimal_parent_deficiency_eq_one
