/- SPDX-License-Identifier: MIT -/
import RadiusFourLexExchange

namespace WOWII180
open SimpleGraph

variable {V : Type*}

private theorem exchangeBoundary_mono (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    {A B : Finset V} (h : A ⊆ B) : exchangeBoundary G U A ⊆ exchangeBoundary G U B := by
  intro p hp
  obtain ⟨hu,t,ht,e⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hu,t,h ht,e⟩

variable [Fintype V] [Nontrivial V] [DecidableEq V]

/-- Only the small subsets need direct Hall checks when the repair
boundary is bounded and each boundary subset loses enough parents. -/
theorem radius4_witnesses_of_bounded_exchange_boundary
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I S X Y : Finset V) (D : Finset V)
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
    exchangeBoundary G S X ⊆ D →
    (∀ A ⊆ D, A.card ≤ (C \ N (S \ A)).card + 1) →
    (∀ T ⊆ X, T.card ≤ D.card → T.card ≤ (N T).card) →
    (∀ w ∈ W, w ∈ X ∨ ∃ x ∈ X ∪ C, G.Adj x w) →
    C.card + X.card ≤ Y.card → RadiusFourWitnesses G r I := by
  classical
  intro W U N C hS hX hY iS iX iY dis pdis maxS maxSize boundary loss small cover budget
  refine radius4_witnesses_of_lex_reserve_exchange_cover G hG r hr I S X Y hI hWn hstrict
    hS hX hY iS iX iY dis pdis maxS maxSize ?_ cover budget
  intro T hTX
  by_cases ht : T.card ≤ D.card
  · exact Or.inl (small T hTX ht)
  · have sub : exchangeBoundary G S T ⊆ D :=
      (exchangeBoundary_mono G S hTX).trans boundary
    have hc := Finset.card_le_card sub
    exact Or.inr (Or.inr ⟨by omega,loss _ sub⟩)

/-- Two boundary vertices require only pair checks, provided removing
both would lose at least one reserve parent. -/
theorem radius4_witnesses_of_two_exchange_boundary
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I S X Y : Finset V) (a b : V)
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
    a ≠ b → exchangeBoundary G S X ⊆ ({a,b} : Finset V) →
    (C \ N (S \ {a,b})).Nonempty →
    (∀ T ⊆ X, T.card = 2 → 2 ≤ (N T).card) →
    (∀ w ∈ W, w ∈ X ∨ ∃ x ∈ X ∪ C, G.Adj x w) →
    C.card + X.card ≤ Y.card → RadiusFourWitnesses G r I := by
  classical
  intro W U N C hS hX hY iS iX iY dis pdis maxS maxSize hab boundary loses pairs cover budget
  refine radius4_witnesses_of_bounded_exchange_boundary G hG r hr I S X Y {a,b} hI hWn hstrict
    hS hX hY iS iX iY dis pdis maxS maxSize boundary ?_ ?_ cover budget
  · intro A hA
    have hD : ({a,b} : Finset V).card = 2 := Finset.card_pair hab
    have hle := Finset.card_le_card hA
    by_cases h : A.card = 2
    · have he : A = ({a,b} : Finset V) := Finset.eq_of_subset_of_card_le hA (by omega)
      rw [he, hD]
      change 2 ≤ (C \ N (S \ {a,b})).card + 1
      have hp := Finset.card_pos.mpr loses
      omega
    · omega
  · intro T hTX ht
    change T.card ≤ (N T).card
    rw [Finset.card_pair hab] at ht
    by_cases h : T.card = 2
    · simpa only [h] using pairs T hTX h
    · by_cases hz : T.Nonempty
      · obtain ⟨v,hv⟩ := hz
        obtain ⟨p,hp,e⟩ := (radius4W_has_parent G hG r I hI v (hX (hTX hv))).2.2
        have hh : 0 < (N T).card :=
          Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,v,hv,e⟩⟩
        omega
      · have he : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hz
        simp [he]

end WOWII180

#print axioms WOWII180.radius4_witnesses_of_bounded_exchange_boundary
#print axioms WOWII180.radius4_witnesses_of_two_exchange_boundary
