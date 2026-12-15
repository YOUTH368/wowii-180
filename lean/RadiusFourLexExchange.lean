/- SPDX-License-Identifier: MIT -/
import RadiusFourReserveExchange

namespace WOWII180
open SimpleGraph

variable {V : Type*}
private theorem exchangeParents_mono (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    {A B : Finset V} (h : A ⊆ B) : exchangeParents G U A ⊆ exchangeParents G U B := by
  classical
  intro p hp
  obtain ⟨hu,t,ht,e⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hu,t,h ht,e⟩

variable [DecidableEq V]

private theorem exchangeParents_union (G : SimpleGraph V) [DecidableRel G.Adj] (U A B : Finset V) :
    exchangeParents G U (A ∪ B) = exchangeParents G U A ∪ exchangeParents G U B := by
  classical
  ext p
  simp only [exchangeParents,Finset.mem_filter,Finset.mem_union]
  constructor
  · rintro ⟨hp,t,ht,e⟩
    rcases ht with h | h
    · exact Or.inl ⟨hp,t,h,e⟩
    · exact Or.inr ⟨hp,t,h,e⟩
  · rintro (⟨hp,t,ht,e⟩ | ⟨hp,t,ht,e⟩)
    · exact ⟨hp,t,Or.inl ht,e⟩
    · exact ⟨hp,t,Or.inr ht,e⟩

/-- A maximum-cardinality reserve among deficiency maximizers cannot
tie with a strictly larger independent exchange. -/
theorem independent_reserve_exchange_strict
    (G : SimpleGraph V) [DecidableRel G.Adj] (U W S T : Finset V)
    (hS : S ⊆ W) (hT : T ⊆ W) (iS : G.IsIndepSet (S : Set V))
    (iT : G.IsIndepSet (T : Set V)) (dis : Disjoint S T)
    (pdis : Disjoint (exchangeParents G U S) (exchangeParents G U T))
    (maxS : ∀ Z ⊆ W, G.IsIndepSet (Z : Set V) →
      (Z.card : ℤ) - (exchangeParents G U Z).card ≤
        (S.card : ℤ) - (exchangeParents G U S).card)
    (maxSize : ∀ Z ⊆ W, G.IsIndepSet (Z : Set V) →
      (Z.card : ℤ) - (exchangeParents G U Z).card =
        (S.card : ℤ) - (exchangeParents G U S).card → Z.card ≤ S.card)
    (grows : (exchangeBoundary G S T).card < T.card) :
    T.card + (exchangeParents G U S \ exchangeParents G U (S \ exchangeBoundary G S T)).card + 1 ≤
      (exchangeParents G U T).card + (exchangeBoundary G S T).card := by
  classical
  let A := exchangeBoundary G S T
  let Z := S \ A
  have hA : A ⊆ S := Finset.filter_subset _ _
  have hZ : Z ⊆ S := Finset.sdiff_subset
  have hZdis : Disjoint Z T := dis.mono_left hZ
  have hd : Disjoint (exchangeParents G U Z) (exchangeParents G U T) :=
    pdis.mono_left (exchangeParents_mono G U hZ)
  have ne (a b : V) (ha : a ∈ Z) (hb : b ∈ T) : ¬ G.Adj a b := by
    intro e
    exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mpr ⟨hZ ha,b,hb,e⟩)
  have hi : G.IsIndepSet ((Z ∪ T : Finset V) : Set V) := by
    intro a ha b hb hab e
    rcases Finset.mem_union.mp ha with za | ta <;> rcases Finset.mem_union.mp hb with zb | tb
    · exact iS (hZ za) (hZ zb) hab e
    · exact ne a b za tb e
    · exact ne b a zb ta e.symm
    · exact iT ta tb hab e
  have sub := Finset.union_subset (hZ.trans hS) hT
  have ht := maxS (Z ∪ T) sub hi
  have lower : S.card < (Z ∪ T).card := by
    rw [Finset.card_union_of_disjoint hZdis]
    have hSz : Z.card = S.card - A.card := Finset.card_sdiff_of_subset hA
    change A.card < T.card at grows
    have hAs := Finset.card_le_card hA
    omega
  have ht' : ((Z ∪ T).card : ℤ) - (exchangeParents G U (Z ∪ T)).card <
      (S.card : ℤ) - (exchangeParents G U S).card := by
    by_contra! hn
    have heq : ((Z ∪ T).card : ℤ) - (exchangeParents G U (Z ∪ T)).card =
        (S.card : ℤ) - (exchangeParents G U S).card := le_antisymm ht hn
    exact (not_le_of_gt lower) (maxSize _ sub hi heq)
  rw [Finset.card_union_of_disjoint hZdis, exchangeParents_union,
      Finset.card_union_of_disjoint hd] at ht'
  have hSz : Z.card = S.card - A.card := Finset.card_sdiff_of_subset hA
  have hF := Finset.card_sdiff_of_subset (exchangeParents_mono G U hZ)
  have hAs := Finset.card_le_card hA
  have hPs := Finset.card_le_card (exchangeParents_mono G U hZ)
  change T.card + (exchangeParents G U S \ exchangeParents G U Z).card + 1 ≤
    (exchangeParents G U T).card + A.card
  omega

variable [Fintype V] [Nontrivial V]

/-- For a largest maximum-deficiency reserve, an exchange adding more
pivots than it removes can leave one parent loss unpaid. -/
theorem radius4_witnesses_of_lex_reserve_exchange_cover
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I S X Y : Finset V)
    (hI : G.IsIndepSet (I : Set V)) (hWn : (radius4W G r I).Nonempty)
    (hstrict : RadiusFourStrict G r I) :
    let W := radius4W G r I
    let U := radius4U G r I
    let N := exchangeParents G U
    let C := N S
    S ⊆ W → X ⊆ W → Y ⊆ W →
    G.IsIndepSet (S : Set V) → G.IsIndepSet (X : Set V) → G.IsIndepSet (Y : Set V) →
    Disjoint S X → Disjoint C (N X) →
    (∀ Z ⊆ W, G.IsIndepSet (Z : Set V) →
      (Z.card : ℤ) - (N Z).card ≤ (S.card : ℤ) - C.card) →
    (∀ Z ⊆ W, G.IsIndepSet (Z : Set V) →
      (Z.card : ℤ) - (N Z).card = (S.card : ℤ) - C.card → Z.card ≤ S.card) →
    (∀ T ⊆ X, T.card ≤ (N T).card ∨
      (exchangeBoundary G S T).card ≤ (C \ N (S \ exchangeBoundary G S T)).card ∨
      ((exchangeBoundary G S T).card < T.card ∧
        (exchangeBoundary G S T).card ≤ (C \ N (S \ exchangeBoundary G S T)).card + 1)) →
    (∀ w ∈ W, w ∈ X ∨ ∃ x ∈ X ∪ C, G.Adj x w) →
    C.card + X.card ≤ Y.card → RadiusFourWitnesses G r I := by
  classical
  intro W U N C hS hX hY iS iX iY dis pdis maxS maxSize pay cover budget
  obtain ⟨m,mi,hm⟩ := parent_matching_of_hall G X U (by
    intro T hTX
    have hT : G.IsIndepSet (T : Set V) :=
      fun _ a _ b hne e => iX (hTX a) (hTX b) hne e
    have d := dis.mono_right hTX
    have pd := pdis.mono_right (exchangeParents_mono G U hTX)
    rcases pay T hTX with direct | c | ⟨grows,c⟩
    · exact direct
    · have b := independent_reserve_exchange G U W S T hS (hTX.trans hX) iS hT d pd maxS
      change _ + (C \ N (S \ exchangeBoundary G S T)).card ≤ (N T).card + _ at b
      exact show T.card ≤ (N T).card by omega
    · have b := independent_reserve_exchange_strict G U W S T hS (hTX.trans hX)
        iS hT d pd maxS maxSize grows
      change _ + (C \ N (S \ exchangeBoundary G S T)).card + 1 ≤ (N T).card + _ at b
      exact show T.card ≤ (N T).card by omega)
  exact radius4_witnesses_of_mixed_hole_cover G hG r hr I X Y C
    hI hWn hstrict hX hY iY budget (Finset.filter_subset _ _) cover m
    (mi.mono (Finset.filter_subset _ _)) (fun x hx _ => hm x hx)

/-- If all outside repair pivots meet at most one reserve hole,
the lexicographic exchange handles every nonsingleton Hall test. -/
theorem radius4_witnesses_of_one_exchange_boundary
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I S X Y : Finset V) (a : V)
    (hI : G.IsIndepSet (I : Set V)) (hWn : (radius4W G r I).Nonempty)
    (hstrict : RadiusFourStrict G r I) :
    let W := radius4W G r I
    let U := radius4U G r I
    let N := exchangeParents G U
    let C := N S
    S ⊆ W → X ⊆ W → Y ⊆ W →
    G.IsIndepSet (S : Set V) → G.IsIndepSet (X : Set V) → G.IsIndepSet (Y : Set V) →
    Disjoint S X → Disjoint C (N X) →
    (∀ Z ⊆ W, G.IsIndepSet (Z : Set V) →
      (Z.card : ℤ) - (N Z).card ≤ (S.card : ℤ) - C.card) →
    (∀ Z ⊆ W, G.IsIndepSet (Z : Set V) →
      (Z.card : ℤ) - (N Z).card = (S.card : ℤ) - C.card → Z.card ≤ S.card) →
    exchangeBoundary G S X ⊆ ({a} : Finset V) →
    (∀ w ∈ W, w ∈ X ∨ ∃ x ∈ X ∪ C, G.Adj x w) →
    C.card + X.card ≤ Y.card → RadiusFourWitnesses G r I := by
  classical
  intro W U N C hS hX hY iS iX iY dis pdis maxS maxSize boundary cover budget
  refine radius4_witnesses_of_lex_reserve_exchange_cover G hG r hr I S X Y hI hWn hstrict
    hS hX hY iS iX iY dis pdis maxS maxSize ?_ cover budget
  intro T hTX
  have hb : (exchangeBoundary G S T).card ≤ 1 := by
    have sub : exchangeBoundary G S T ⊆ exchangeBoundary G S X :=
      exchangeParents_mono G S hTX
    simpa using Finset.card_le_card (sub.trans boundary)
  by_cases hn : 1 < T.card
  · exact Or.inr (Or.inr ⟨by omega,by omega⟩)
  · left
    change T.card ≤ (N T).card
    by_cases hz : T.Nonempty
    · obtain ⟨v,hv⟩ := hz
      obtain ⟨p,hp,e⟩ := (radius4W_has_parent G hG r I hI v (hX (hTX hv))).2.2
      have hh : 0 < (N T).card :=
        Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,v,hv,e⟩⟩
      omega
    · have he : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hz
      simp [he]

end WOWII180

#print axioms WOWII180.independent_reserve_exchange_strict
#print axioms WOWII180.radius4_witnesses_of_lex_reserve_exchange_cover

#print axioms WOWII180.radius4_witnesses_of_one_exchange_boundary
