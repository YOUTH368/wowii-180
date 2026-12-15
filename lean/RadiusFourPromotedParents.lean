/- SPDX-License-Identifier: MIT -/
import RadiusFourBoundedExchange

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

variable [Fintype V] [Nontrivial V] [DecidableEq V]

/-- In a two-boundary reserve instance, parents shared by failing
pairs can be promoted to the reserve. Each promotion is paid for
by an omitted pivot, and only coverage lost at omitted pivots needs repair. -/
theorem radius4_witnesses_of_promoted_pair_parents
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I S X Y P Z : Finset V) (a b : V)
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
    a ≠ b → exchangeBoundary G S X ⊆ ({a,b} : Finset V) →
    (C \ N (S \ {a,b})).Nonempty →
    P ⊆ U → Z ⊆ X → P.card ≤ Z.card →
    (∀ T ⊆ X, T.card = 2 → (N T).card = 1 → N T ⊆ P) →
    (∀ w ∈ W, w ∈ X ∨ ∃ x ∈ X ∪ C, G.Adj x w) →
    (∀ w ∈ W, (w ∈ Z ∨ ∃ z ∈ Z, G.Adj z w) →
      w ∈ X \ Z ∨ ∃ x ∈ (X \ Z) ∪ (C ∪ P), G.Adj x w) →
    C.card + X.card ≤ Y.card → RadiusFourWitnesses G r I := by
  classical
  intro W U N C hS hX hY iS iX iY dis pdis maxS maxSize hab boundary loses hp hz cost bad cover repair budget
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
    have hA : A ⊆ ({a,b} : Finset V) := (promotedParents_mono G S hTX).trans boundary
    have hD : ({a,b} : Finset V).card = 2 := Finset.card_pair hab
    have hbound := Finset.card_le_card hA
    have hPay : A.card ≤ (C \ N (S \ A)).card + 1 := by
      by_cases h : A.card = 2
      · have he : A = ({a,b} : Finset V) := Finset.eq_of_subset_of_card_le hA (by omega)
        rw [he,hD]
        have hpos := Finset.card_pos.mpr loses
        omega
      · omega
    have hTi : G.IsIndepSet (T : Set V) :=
      fun _ ha _ hb hne e => iX (hTX ha) (hTX hb) hne e
    by_cases hBig : 2 < T.card
    · have hbnd : (exchangeBoundary G S T).card < T.card := by
        change A.card < T.card
        omega
      have hh := independent_reserve_exchange_strict G U W S T hS (hTX.trans hX)
        iS hTi (dis.mono_right hTX) (pdis.mono_right (promotedParents_mono G U hTX))
        maxS maxSize hbnd
      change T.card + (C \ N (S \ A)).card + 1 ≤ (N T).card + A.card at hh
      omega
    · by_cases hn : T.Nonempty
      · obtain ⟨x,hx⟩ := hn
        obtain ⟨p,hp,e⟩ := (radius4W_has_parent G hG r I hI x (hX (hTX hx))).2.2
        have hmem : p ∈ N T := Finset.mem_filter.mpr ⟨hp,x,hx,e⟩
        have hpos : 0 < (N T).card := Finset.card_pos.mpr ⟨p,hmem⟩
        by_contra! hf
        have hP := bad T hTX (by omega) (by omega) hmem
        exact (Finset.mem_filter.mp (ht hx)).2 ⟨p,Finset.mem_union_right _ hP,e⟩
      · have he : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
        simp [he]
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

#print axioms WOWII180.radius4_witnesses_of_promoted_pair_parents
