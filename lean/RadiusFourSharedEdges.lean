/- SPDX-License-Identifier: MIT -/
import RadiusFourIndependentHall

namespace WOWII180
open SimpleGraph

variable {V : Type*} [Fintype V] [Nontrivial V] [DecidableEq V]

/-- A maximal independent-set Hall deficiency can be reserved when
every hole edge shares a parent. Its residual holes have ordinary Hall. -/
theorem radius4_witnesses_of_edge_shared_parents
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I : Finset V)
    (hI : G.IsIndepSet (I : Set V)) (hWn : (radius4W G r I).Nonempty)
    (hstrict : RadiusFourStrict G r I)
    (hShare : ∀ x ∈ radius4W G r I, ∀ y ∈ radius4W G r I, G.Adj x y →
      ∃ p ∈ radius4U G r I, G.Adj p x ∧ G.Adj p y) :
    RadiusFourWitnesses G r I := by
  classical
  let W := radius4W G r I
  let U := radius4U G r I
  let N (S : Finset V) := U.filter (fun p => ∃ x ∈ S, G.Adj p x)
  let score (S : Finset V) : ℤ := (S.card : ℤ) - (N S).card
  let inds := W.powerset.filter (fun S : Finset V => G.IsIndepSet (S : Set V))
  have hemp : ∅ ∈ inds := by simp [inds]
  obtain ⟨S,hS,hmaxS⟩ := Finset.exists_max_image inds score ⟨∅,hemp⟩
  have hSW := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  have hiS := (Finset.mem_filter.mp hS).2
  let C := N S
  have hC : C ⊆ U := Finset.filter_subset _ _
  have hNC : C.card ≤ S.card := by
    have h := hmaxS ∅ hemp
    have h0 : N ∅ = ∅ := by simp [N]
    simp only [score,h0,Finset.card_empty,Int.ofNat_zero,sub_zero] at h
    change (N S).card ≤ S.card
    omega
  let R := W.filter (fun w => ¬ ∃ c ∈ C, G.Adj c w)
  have hRW : R ⊆ W := Finset.filter_subset _ _
  have hsep (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ R) : ¬ G.Adj x y := by
    intro e
    obtain ⟨p,hp,ex,ey⟩ := hShare x (hSW hx) y (hRW hy) e
    exact (Finset.mem_filter.mp hy).2 ⟨p,Finset.mem_filter.mpr ⟨hp,x,hx,ex⟩,ey⟩
  have hdis : Disjoint S R := Finset.disjoint_left.mpr (by
    intro x hx hxR
    obtain ⟨p,hp,e⟩ := (radius4W_has_parent G hG r I hI x (hSW hx)).2.2
    exact (Finset.mem_filter.mp hxR).2 ⟨p,Finset.mem_filter.mpr ⟨hp,x,hx,e⟩,e⟩)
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
    exact (Finset.mem_filter.mp (hTR hw)).2 ⟨p,hp,e⟩)
  have hall (T : Finset V) (hTR : T ⊆ R) (hiT : G.IsIndepSet (T : Set V)) :
      T.card ≤ (N T).card := by
    have hsT : S ∪ T ∈ inds := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.union_subset hSW (hTR.trans hRW)),hcombine T hTR hiT⟩
    have hc := Finset.card_union_of_disjoint (hdis.mono_right hTR)
    have hN : N (S ∪ T) = C ∪ N T := by
      ext p
      simp only [N,C,Finset.mem_filter,Finset.mem_union]
      aesop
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
  refine radius4_witnesses_of_mixed_hole_cover G hG r hr I X (S ∪ X) C hI hWn hstrict
    (hXR.trans hRW) (Finset.union_subset hSW (hXR.trans hRW)) (hcombine X hXR hix)
    (by omega) hC ?_ m ?_ (fun x hx _ => hm x hx)
  · intro w hw
    by_cases h : ∃ p ∈ C, G.Adj p w
    · obtain ⟨p,hp,e⟩ := h
      exact Or.inr ⟨p,Finset.mem_union_right _ hp,e⟩
    · exact (hdom w (Finset.mem_filter.mpr ⟨hw,h⟩)).imp id
        (fun ⟨x,hx,e⟩ => ⟨x,Finset.mem_union_left _ hx,e⟩)
  · exact hmi.mono (fun _ h => (Finset.mem_filter.mp h).1)

/-- It suffices that each edge of the original hard-hole graph
has a common hard parent. Hall on independent sets need not hold. -/
theorem conjecture180_witnesses_of_dist_le_four_of_edge_shared_parents
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I : Finset V)
    (hI : G.IsIndepSet (I : Set V)) (hWn : (radius4W G r I).Nonempty)
    (hShare : ∀ x ∈ radius4W G r I, ∀ y ∈ radius4W G r I, G.Adj x y →
      ∃ p ∈ radius4U G r I, G.Adj p x ∧ G.Adj p y) :
    RadiusFourWitnesses G r I := by
  classical
  rcases radius4_witnesses_or_nonempty_strict G hG r hr I hI hWn with
    h | ⟨K,hi,hk,hpin,hs,hn,hstr⟩
  · exact h
  obtain ⟨B,T,dec,hp,hb,hle,ht,hbnd⟩ := radius4_witnesses_of_edge_shared_parents
    G hG r hr K hi hn hstr (by
      intro x hx y hy e
      obtain ⟨p,hp,ex,ey⟩ := hShare x (hs hx) y (hs hy) e
      exact ⟨p,radius4_parent_of_hole_of_dist_three G r K hx
        (radius4_parent_layer_three G r I hp) ex,ex,ey⟩)
  exact ⟨B,T,dec,hpin.trans hp,hb,hle,ht,(Nat.add_le_add_right (Nat.add_le_add_left hk 1) _).trans hbnd⟩

end WOWII180

#print axioms WOWII180.radius4_witnesses_of_edge_shared_parents
#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_edge_shared_parents
