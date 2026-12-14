/- SPDX-License-Identifier: MIT -/
import RadiusFourIndependentHall

namespace WOWII180
open SimpleGraph

variable {V : Type*} [Fintype V] [Nontrivial V] [DecidableEq V]

set_option maxHeartbeats 1200000 in
/-- Spend part of the largest independent-set Hall deficiency on
pivots covering the holes missed by the reserved parent labels. -/
theorem radius4_witnesses_of_parent_leakage
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I : Finset V)
    (hI : G.IsIndepSet (I : Set V)) (hWn : (radius4W G r I).Nonempty)
    (hstrict : RadiusFourStrict G r I)
    (hRepair : ∀ S ⊆ radius4W G r I, G.IsIndepSet (S : Set V) →
      let C := (radius4U G r I).filter (fun p => ∃ x ∈ S, G.Adj p x)
      C.card < S.card →
      ∃ A ⊆ S, C.card + A.card ≤ S.card ∧
        ∀ w ∈ radius4W G r I, (¬ ∃ p ∈ C, G.Adj p w) →
          (∃ x ∈ S, G.Adj x w) → ∃ a ∈ A, G.Adj a w) :
    RadiusFourWitnesses G r I := by
  classical
  let W := radius4W G r I
  let U := radius4U G r I
  let N (S : Finset V) := U.filter (fun p => ∃ x ∈ S, G.Adj p x)
  by_cases hDef : ∃ S ⊆ W, G.IsIndepSet (S : Set V) ∧ (N S).card < S.card
  swap
  · refine conjecture180_witnesses_of_dist_le_four_of_independent_parent_hall G hG r hr I hI hWn ?_
    intro H hH hi
    exact Nat.le_of_not_gt (fun h => hDef ⟨H,hH,hi,h⟩)
  let score (S : Finset V) : ℤ := (S.card : ℤ) - (N S).card
  let inds := W.powerset.filter (fun S : Finset V => G.IsIndepSet (S : Set V))
  have hemp : ∅ ∈ inds := by simp [inds]
  obtain ⟨S,hS,hmaxS⟩ := Finset.exists_max_image inds score ⟨∅,hemp⟩
  have hSW := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  have hiS := (Finset.mem_filter.mp hS).2
  let C := N S
  have hC : C ⊆ U := Finset.filter_subset _ _
  have hNC : C.card < S.card := by
    obtain ⟨T,hTW,hiT,hT⟩ := hDef
    have h := hmaxS T (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTW,hiT⟩)
    change (T.card : ℤ) - (N T).card ≤ (S.card : ℤ) - (N S).card at h
    change (N S).card < S.card
    omega
  obtain ⟨A,hAS,hAcard,hAdom⟩ := hRepair S hSW hiS hNC
  let R := W.filter (fun w => (¬ ∃ c ∈ C, G.Adj c w) ∧ ∀ x ∈ S, ¬ G.Adj x w)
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
    have hsT : S ∪ T ∈ inds := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.union_subset hSW (hTR.trans hRW)),hcombine T hTR hiT⟩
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
    have h := hmaxS (S ∪ T) hsT
    change ((S ∪ T).card : ℤ) - (N (S ∪ T)).card ≤ (S.card : ℤ) - C.card at h
    rw [hc,hN,hcN] at h
    omega
  let cand := R.powerset.filter (fun X : Finset V => G.IsIndepSet (X : Set V))
  have hc : cand.Nonempty :=
    ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by simp),by simp⟩⟩
  obtain ⟨X,hX,hmax⟩ := Finset.exists_max_image cand Finset.card hc
  obtain ⟨hxw,hix⟩ := Finset.mem_filter.mp hX
  have hXR := Finset.mem_powerset.mp hxw
  have hdom : ∀ w ∈ R, w ∈ X ∨ ∃ x ∈ X, G.Adj x w := by
    intro w hw
    by_cases h : w ∈ X
    · exact Or.inl h
    · right
      by_contra! hn
      have hs : insert w X ⊆ R := Finset.insert_subset hw hXR
      have hi : G.IsIndepSet ((insert w X : Finset V) : Set V) := by
        intro a ha b hb hne e
        rcases Finset.mem_insert.mp ha with ea | eA
        · subst a
          rcases Finset.mem_insert.mp hb with eb | eB
          · exact hne eb.symm
          · exact hn b eB e.symm
        · rcases Finset.mem_insert.mp hb with eb | eB
          · subst b
            exact hn a eA e
          · exact hix eA eB hne e
      have mem : insert w X ∈ cand :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs,hi⟩
      have hle := hmax (insert w X) mem
      rw [Finset.card_insert_of_notMem h] at hle
      omega
  obtain ⟨m,hmi,hm⟩ := parent_matching_of_hall G X U (by
    intro T hTX
    exact hall T (hTX.trans hXR) (fun _ a _ b hne e => hix (hTX a) (hTX b) hne e))
  have hcY := Finset.card_union_of_disjoint (hdis.mono_right hXR)
  have hAcover (a : V) (ha : a ∈ A) : ∃ p ∈ C, G.Adj p a := by
    obtain ⟨p,hp,e⟩ := (radius4W_has_parent G hG r I hI a (hSW (hAS ha))).2.2
    exact ⟨p,Finset.mem_filter.mpr ⟨hp,a,hAS ha,e⟩,e⟩
  have hsub : (X ∪ A).filter (fun x => ¬ ∃ c ∈ C, G.Adj c x) ⊆ X := by
    intro v hv
    obtain ⟨h,hn⟩ := Finset.mem_filter.mp hv
    exact (Finset.mem_union.mp h).resolve_right (fun ha => hn (hAcover v ha))
  change C.card + A.card ≤ S.card at hAcard
  have hcost : C.card + (X ∪ A).card ≤ (S ∪ X).card := by
    have h := Finset.card_union_le X A
    omega
  refine radius4_witnesses_of_mixed_hole_cover G hG r hr I (X ∪ A) (S ∪ X) C hI hWn hstrict
    (Finset.union_subset (hXR.trans hRW) (hAS.trans hSW))
    (Finset.union_subset hSW (hXR.trans hRW)) (hcombine X hXR hix)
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

/-- All unsupported hole edges may be incident to a single vertex.
Positive Hall deficiency pays for at most one extra pivot. -/
theorem conjecture180_witnesses_of_dist_le_four_of_unsupported_parent_star
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I : Finset V) (v : V)
    (hI : G.IsIndepSet (I : Set V)) (hWn : (radius4W G r I).Nonempty)
    (hStar : ∀ x ∈ radius4W G r I, ∀ y ∈ radius4W G r I, G.Adj x y →
      x = v ∨ y = v ∨ ∃ p ∈ radius4U G r I, G.Adj p x ∧ G.Adj p y) :
    RadiusFourWitnesses G r I := by
  classical
  rcases radius4_witnesses_or_nonempty_strict G hG r hr I hI hWn with
    h | ⟨K,hi,hk,hpin,hs,hn,hstr⟩
  · exact h
  have hStep : RadiusFourWitnesses G r K := by
    refine radius4_witnesses_of_parent_leakage G hG r hr K hi hn hstr ?_
    intro S hSW hiS C hδ
    have endpt (w : V) (hw : w ∈ radius4W G r K) (hwc : ¬ ∃ p ∈ C, G.Adj p w)
        (x : V) (hx : x ∈ S) (e : G.Adj x w) : x = v ∨ w = v := by
      rcases hStar x (hs (hSW hx)) w (hs hw) e with h | h | ⟨p,hp,ex,ew⟩
      · exact Or.inl h
      · exact Or.inr h
      have hp' := radius4_parent_of_hole_of_dist_three G r K (hSW hx)
        (radius4_parent_layer_three G r I hp) ex
      exact False.elim (hwc ⟨p,Finset.mem_filter.mpr ⟨hp',x,hx,ex⟩,ew⟩)
    by_cases hv : v ∈ S
    · refine ⟨{v},by simpa using hv,by simpa using hδ,?_⟩
      intro w hw hc h
      obtain ⟨x,hx,e⟩ := h
      rcases endpt w hw hc x hx e with h | h
      · exact ⟨v,by simp,h ▸ e⟩
      · exact False.elim (hiS hx (h.symm ▸ hv) e.ne e)
    · by_cases he : ∃ x ∈ S, G.Adj x v
      · obtain ⟨x,hx,ex⟩ := he
        refine ⟨{x},by simpa using hx,by simpa using hδ,?_⟩
        intro w hw hc h
        obtain ⟨y,hy,e⟩ := h
        have ew := (endpt w hw hc y hy e).resolve_left (fun ey => hv (ey ▸ hy))
        exact ⟨x,by simp,ew ▸ ex⟩
      · refine ⟨∅,Finset.empty_subset _,by simpa using Nat.le_of_lt hδ,?_⟩
        intro w hw hc h
        obtain ⟨x,hx,e⟩ := h
        have ew := (endpt w hw hc x hx e).resolve_left (fun ex => hv (ex ▸ hx))
        exact False.elim (he ⟨x,hx,ew ▸ e⟩)
  obtain ⟨B,T,dec,hp,hb,hle,ht,hbnd⟩ := hStep
  exact ⟨B,T,dec,hpin.trans hp,hb,hle,ht,(Nat.add_le_add_right (Nat.add_le_add_left hk 1) _).trans hbnd⟩

end WOWII180

#print axioms WOWII180.radius4_witnesses_of_parent_leakage
#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_unsupported_parent_star
