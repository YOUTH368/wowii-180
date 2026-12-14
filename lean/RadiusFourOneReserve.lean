/- SPDX-License-Identifier: MIT -/
import RadiusFourLeakage

namespace WOWII180
open SimpleGraph

variable {V : Type*} [Fintype V] [Nontrivial V] [DecidableEq V]

set_option maxHeartbeats 1200000 in
/-- Only a single maximizing reserve is needed, and any independent
witness of sufficient size may pay for the repair. -/
theorem radius4_witnesses_of_one_parent_reserve
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I S A X Y : Finset V)
    (hI : G.IsIndepSet (I : Set V)) (hWn : (radius4W G r I).Nonempty)
    (hstrict : RadiusFourStrict G r I)
    (hSW : S ⊆ radius4W G r I) (hiS : G.IsIndepSet (S : Set V))
    (hAS : A ⊆ S)
    (hY : Y ⊆ radius4W G r I) (hiY : G.IsIndepSet (Y : Set V)) :
    let W := radius4W G r I
    let U := radius4U G r I
    let N (T : Finset V) := U.filter (fun p => ∃ t ∈ T, G.Adj p t)
    let C := N S
    let R := W.filter (fun w => (¬ ∃ c ∈ C, G.Adj c w) ∧ ∀ s ∈ S, ¬ G.Adj s w)
    (∀ T ⊆ W, G.IsIndepSet (T : Set V) →
      (T.card : ℤ) - (N T).card ≤ (S.card : ℤ) - C.card) →
    (∀ w ∈ W, (¬ ∃ c ∈ C, G.Adj c w) → (∃ s ∈ S, G.Adj s w) → ∃ a ∈ A, G.Adj a w) →
    X ⊆ R → G.IsIndepSet (X : Set V) →
    (∀ w ∈ R, w ∈ X ∨ ∃ x ∈ X, G.Adj x w) →
    C.card + A.card + X.card ≤ Y.card →
    RadiusFourWitnesses G r I := by
  classical
  intro W U N C R hmaxS hAdom hXR hix hdom hBudget
  have hC : C ⊆ U := Finset.filter_subset _ _
  have hRW : R ⊆ W := Finset.filter_subset _ _
  have hsep (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ R) : ¬ G.Adj x y :=
    (Finset.mem_filter.mp hy).2.2 x hx
  have hdis : Disjoint S R := Finset.disjoint_left.mpr (by
    intro x hx hxR
    obtain ⟨p,hp,e⟩ := (radius4W_has_parent G hG r I hI x (hSW hx)).2.2
    exact (Finset.mem_filter.mp hxR).2.1 ⟨p,Finset.mem_filter.mpr ⟨hp,x,hx,e⟩,e⟩)
  have hcombine (T : Finset V) (hTR : T ⊆ R) (hiT : G.IsIndepSet (T : Set V)) :
      G.IsIndepSet ((S ∪ T : Finset V) : Set V) := by
    intro a ha b hb hne e
    rcases Finset.mem_union.mp ha with hs | ht
    · rcases Finset.mem_union.mp hb with hs' | ht'
      · exact hiS hs hs' hne e
      · exact hsep a hs b (hTR ht') e
    · rcases Finset.mem_union.mp hb with hs' | ht'
      · exact hsep b hs' a (hTR ht) e.symm
      · exact hiT ht ht' hne e
  have hNU (T : Finset V) (hTR : T ⊆ R) : Disjoint C (N T) := Finset.disjoint_left.mpr (by
    intro p hp ht
    obtain ⟨_,w,hw,e⟩ := Finset.mem_filter.mp ht
    exact (Finset.mem_filter.mp (hTR hw)).2.1 ⟨p,hp,e⟩)
  have hall (T : Finset V) (hTR : T ⊆ R) (hiT : G.IsIndepSet (T : Set V)) :
      T.card ≤ (N T).card := by
    have hc := Finset.card_union_of_disjoint (hdis.mono_right hTR)
    have hN : N (S ∪ T) = C ∪ N T := by
      ext p
      simp only [N,C,Finset.mem_filter,Finset.mem_union]
      constructor
      · rintro ⟨hp,x,hx,e⟩
        rcases hx with h | h
        · exact Or.inl ⟨hp,x,h,e⟩
        · exact Or.inr ⟨hp,x,h,e⟩
      · rintro (⟨hp,x,hx,e⟩ | ⟨hp,x,hx,e⟩)
        · exact ⟨hp,x,Or.inl hx,e⟩
        · exact ⟨hp,x,Or.inr hx,e⟩
    have hcN := Finset.card_union_of_disjoint (hNU T hTR)
    have h := hmaxS (S ∪ T) (Finset.union_subset hSW (hTR.trans hRW)) (hcombine T hTR hiT)
    change ((S ∪ T).card : ℤ) - (N (S ∪ T)).card ≤ (S.card : ℤ) - C.card at h
    rw [hc,hN,hcN] at h
    omega
  obtain ⟨m,hmi,hm⟩ := parent_matching_of_hall G X U (by
    intro T hTX
    exact hall T (hTX.trans hXR) (fun _ a _ b hne e => hix (hTX a) (hTX b) hne e))
  have hAcover (a : V) (ha : a ∈ A) : ∃ p ∈ C, G.Adj p a := by
    obtain ⟨p,hp,e⟩ := (radius4W_has_parent G hG r I hI a (hSW (hAS ha))).2.2
    exact ⟨p,Finset.mem_filter.mpr ⟨hp,a,hAS ha,e⟩,e⟩
  have hsub : (X ∪ A).filter (fun x => ¬ ∃ c ∈ C, G.Adj c x) ⊆ X := by
    intro v hv
    obtain ⟨h,hn⟩ := Finset.mem_filter.mp hv
    exact (Finset.mem_union.mp h).resolve_right (fun ha => hn (hAcover v ha))
  have hcost : C.card + (X ∪ A).card ≤ Y.card := by
    have h := Finset.card_union_le X A
    omega
  refine radius4_witnesses_of_mixed_hole_cover G hG r hr I (X ∪ A) Y C hI hWn hstrict
    (Finset.union_subset (hXR.trans hRW) (hAS.trans hSW))
    hY hiY
    hcost hC ?_ m (hmi.mono hsub) ?_
  · intro w hw
    by_cases h : ∃ p ∈ C, G.Adj p w
    · obtain ⟨p,hp,e⟩ := h
      exact Or.inr ⟨p,Finset.mem_union_right _ hp,e⟩
    by_cases hn : ∃ x ∈ S, G.Adj x w
    · obtain ⟨a,ha,e⟩ := hAdom w hw h hn
      exact Or.inr ⟨a,Finset.mem_union_left _ (Finset.mem_union_right _ ha),e⟩
    · have hallno : ∀ x ∈ S, ¬ G.Adj x w := fun x hx e => hn ⟨x,hx,e⟩
      exact (hdom w (Finset.mem_filter.mpr ⟨hw,h,hallno⟩)).imp
        (Finset.mem_union_left _) (fun ⟨x,hx,e⟩ =>
          ⟨x,Finset.mem_union_left _ (Finset.mem_union_left _ hx),e⟩)
  · intro x hx hn
    exact hm x (hsub (Finset.mem_filter.mpr ⟨hx,hn⟩))


/-- A minimum cover from one side of a finite bipartite relation
has a private element for every selected vertex. Those pairs form
an induced matching across the cut. -/
theorem exists_min_cover_with_private_matching {L R : Type*} [DecidableEq L] [DecidableEq R] [Nonempty R]
    (S : Finset L) (T : Finset R) (rel : L → R → Prop)
    (hall : ∀ t ∈ T, ∃ s ∈ S, rel s t) :
    ∃ A ⊆ S, (∀ t ∈ T, ∃ a ∈ A, rel a t) ∧
      ∃ f : L → R, Set.InjOn f (A : Set L) ∧
        ∀ a ∈ A, f a ∈ T ∧ rel a (f a) ∧ ∀ b ∈ A, b ≠ a → ¬ rel b (f a) := by
  classical
  let candidates := S.powerset.filter (fun A => ∀ t ∈ T, ∃ a ∈ A, rel a t)
  have hcand (A : Finset L) : A ∈ candidates ↔ A ⊆ S ∧ (∀ t ∈ T, ∃ a ∈ A, rel a t) := by
    simp only [candidates,Finset.mem_filter,Finset.mem_powerset]
  have hS : S ∈ candidates := (hcand S).mpr ⟨le_rfl,hall⟩
  obtain ⟨A,hA,hmin⟩ := Finset.exists_min_image candidates Finset.card ⟨S,hS⟩
  obtain ⟨hAS,hCov⟩ := (hcand A).mp hA
  have hPriv (a : L) (ha : a ∈ A) :
      ∃ t ∈ T, rel a t ∧ ∀ b ∈ A, b ≠ a → ¬ rel b t := by
    have hn : ¬ (∀ t ∈ T, ∃ b ∈ A.erase a, rel b t) := by
      intro h
      have hh : A.erase a ∈ candidates := (hcand _).mpr ⟨(Finset.erase_subset _ _).trans hAS,h⟩
      have hc := hmin _ hh
      rw [Finset.card_erase_of_mem ha] at hc
      have hp := Finset.card_pos.mpr (show A.Nonempty from ⟨a,ha⟩)
      omega
    push Not at hn
    obtain ⟨t,ht,ht'⟩ := hn
    obtain ⟨b,hb,e⟩ := hCov t ht
    have he : b = a := by
      by_contra h
      exact ht' b (Finset.mem_erase.mpr ⟨h,hb⟩) e
    exact ⟨t,ht,he ▸ e,fun b hb he => ht' b (Finset.mem_erase.mpr ⟨he,hb⟩)⟩
  let f (a : L) : R := if ha : a ∈ A then Classical.choose (hPriv a ha) else Classical.choice (inferInstance : Nonempty R)
  have hf (a : L) (ha : a ∈ A) :
      f a ∈ T ∧ rel a (f a) ∧ ∀ b ∈ A, b ≠ a → ¬ rel b (f a) := by
    simpa [f,ha] using Classical.choose_spec (hPriv a ha)
  refine ⟨A,hAS,hCov,f,?_,hf⟩
  intro a ha b hb he
  by_contra hn
  exact (hf b hb).2.2 a ha hn (he ▸ (hf a ha).2.1)


/-- A bound on an induced matching in the leakage cut can be used
in place of an explicit repair set. -/
theorem radius4_witnesses_of_bounded_leakage_matching
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I S X Y : Finset V) (k : ℕ)
    (hI : G.IsIndepSet (I : Set V)) (hWn : (radius4W G r I).Nonempty)
    (hstrict : RadiusFourStrict G r I)
    (hSW : S ⊆ radius4W G r I) (hiS : G.IsIndepSet (S : Set V))
    (hY : Y ⊆ radius4W G r I) (hiY : G.IsIndepSet (Y : Set V)) :
    let W := radius4W G r I
    let U := radius4U G r I
    let N (T : Finset V) := U.filter (fun p => ∃ t ∈ T, G.Adj p t)
    let C := N S
    let R := W.filter (fun w => (¬ ∃ c ∈ C, G.Adj c w) ∧ ∀ s ∈ S, ¬ G.Adj s w)
    let L := W.filter (fun w => (¬ ∃ c ∈ C, G.Adj c w) ∧ ∃ s ∈ S, G.Adj s w)
    (∀ T ⊆ W, G.IsIndepSet (T : Set V) →
      (T.card : ℤ) - (N T).card ≤ (S.card : ℤ) - C.card) →
    (∀ A ⊆ S, ∀ f : V → V, Set.InjOn f (A : Set V) →
      (∀ a ∈ A, f a ∈ L ∧ G.Adj a (f a) ∧ ∀ b ∈ A, b ≠ a → ¬ G.Adj b (f a)) →
      A.card ≤ k) →
    X ⊆ R → G.IsIndepSet (X : Set V) →
    (∀ w ∈ R, w ∈ X ∨ ∃ x ∈ X, G.Adj x w) →
    C.card + k + X.card ≤ Y.card →
    RadiusFourWitnesses G r I := by
  classical
  intro W U N C R L hmax hBound hXR hiX hDom hBudget
  obtain ⟨A,hAS,hCov,f,hInj,hPriv⟩ := exists_min_cover_with_private_matching S L G.Adj
    (fun w hw => (Finset.mem_filter.mp hw).2.2)
  have hA := hBound A hAS f hInj hPriv
  refine radius4_witnesses_of_one_parent_reserve G hG r hr I S A X Y hI hWn hstrict
    hSW hiS hAS hY hiY hmax ?_ hXR hiX hDom ?_
  · intro w hw hnc hns
    exact hCov w (Finset.mem_filter.mpr ⟨hw,hnc,hns⟩)
  · change C.card + A.card + X.card ≤ Y.card
    omega

end WOWII180

#print axioms WOWII180.radius4_witnesses_of_one_parent_reserve
#print axioms WOWII180.exists_min_cover_with_private_matching
#print axioms WOWII180.radius4_witnesses_of_bounded_leakage_matching
