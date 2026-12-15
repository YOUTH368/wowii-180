/- SPDX-License-Identifier: MIT -/
import RadiusFourSponsorPool

namespace WOWII180
open SimpleGraph

variable {V : Type*}

/-- Normalize while protecting marked holes from gaining an anchor. -/
theorem radius4_witnesses_or_guarded_strict
    [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4)
    (I Bad : Finset V) (hI : G.IsIndepSet (I : Set V)) (hW : (radius4W G r I).Nonempty)
    (hBad : ∀ x ∈ Bad, ∀ y ∈ I, G.dist r y = 4 → ¬ G.Adj x y)
    (hShare : ∀ H ⊆ radius4W G r I, G.IsIndepSet (H : Set V) →
      (exchangeParents G (radius4U G r I) H).card ≤ H.card →
      ∀ x ∈ Bad, x ∈ radius4W G r I → (∃ y ∈ H, G.Adj x y) →
        ∃ p ∈ radius4U G r I, G.Adj p x ∧ ∃ y ∈ H, G.Adj p y) :
    RadiusFourWitnesses G r I ∨
      ∃ K : Finset V, G.IsIndepSet (K : Set V) ∧ I.card ≤ K.card ∧
        I.filter (fun v => Even (G.dist r v)) ⊆ K.filter (fun v => Even (G.dist r v)) ∧
        radius4W G r K ⊆ radius4W G r I ∧ (radius4W G r K).Nonempty ∧
        RadiusFourStrict G r K ∧
        (∀ x ∈ Bad, x ∈ radius4W G r K →
          ∀ y ∈ K, G.dist r y = 4 → ¬ G.Adj x y) := by
  classical
  let pins (J : Finset V) := J.filter (fun v => Even (G.dist r v))
  let Good (K : Finset V) := G.IsIndepSet (K : Set V) ∧ I.card ≤ K.card ∧
    pins I ⊆ pins K ∧ radius4W G r K ⊆ radius4W G r I ∧ (radius4W G r K).Nonempty ∧
    (∀ x ∈ Bad, x ∈ radius4W G r K →
      ∀ y ∈ K, G.dist r y = 4 → ¬ G.Adj x y)
  have hex : ∃ n : ℕ, ∃ K : Finset V, Good K ∧ (radius4W G r K).card = n :=
    ⟨_,I,⟨hI,le_rfl,fun _ h => h,fun _ h => h,hW,fun x hx _ => hBad x hx⟩,rfl⟩
  obtain ⟨K,hK,hmin⟩ := Nat.find_spec hex
  by_cases hstrict : RadiusFourStrict G r K
  · exact Or.inr ⟨K,hK.1,hK.2.1,hK.2.2.1,hK.2.2.2.1,hK.2.2.2.2.1,hstrict,hK.2.2.2.2.2⟩
  simp only [RadiusFourStrict] at hstrict
  push Not at hstrict
  obtain ⟨H,P,hHn,hH,hiH,hno,hP,hph⟩ := hstrict
  let K' := (K \ P) ∪ H
  obtain ⟨hiK',hc,hpin,hWK⟩ := radius4_exchange_hard_holes G hG r hr K H P hK.1
    hiH hH hP hno
  change K'.card + P.card = K.card + H.card at hc
  have hic : I.card ≤ K'.card := by have := hK.2.1; omega
  by_cases he : radius4W G r K' = ∅
  · have hwit := conjecture180_witnesses_before_terminal_exchange G hG r hr K H P
      hK.1 hiH hH hHn hP hno hph he
    obtain ⟨B,T,dec,hpin',hb,hle,ht,hs⟩ := hwit
    refine Or.inl ⟨B,T,dec,hK.2.2.1.trans hpin',hb,hle,ht,?_⟩
    have := hK.2.1
    omega
  · have hsub : radius4W G r K' ⊆ radius4W G r K := fun w hw => ((hWK w).mp hw).1
    have hproper : radius4W G r K' ⊂ radius4W G r K := by
      obtain ⟨x,hx⟩ := hHn
      obtain ⟨u,hu,e⟩ := (radius4W_has_parent G hG r K hK.1 x (hH hx)).2.2
      have huP := (hP u).mpr ⟨hu,x,hx,e⟩
      exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub,fun h =>
        ((hWK x).mp (h.symm ▸ hH hx)).2 ⟨u,huP,e⟩⟩
    have hn : (radius4W G r K').Nonempty := Finset.nonempty_iff_ne_empty.mpr he
    have ho : exchangeParents G (radius4U G r I) H ⊆ P := by
      intro p hp
      obtain ⟨hp,y,hy,ey⟩ := Finset.mem_filter.mp hp
      have hpK := radius4_parent_of_hole_of_dist_three G r K (hH hy)
        (radius4_parent_layer_three G r I hp) ey
      exact (hP p).mpr ⟨hpK,y,hy,ey⟩
    have hsH := (Finset.card_le_card ho).trans hph
    have guard : ∀ x ∈ Bad, x ∈ radius4W G r K' →
        ∀ y ∈ K', G.dist r y = 4 → ¬ G.Adj x y := by
      intro x hx hxs y hy hd e
      change y ∈ (K \ P) ∪ H at hy
      rcases Finset.mem_union.mp hy with hy | hy
      · exact hK.2.2.2.2.2 x hx (hsub hxs) y (Finset.mem_sdiff.mp hy).1 hd e
      · obtain ⟨p,hp,ex,z,hz,ez⟩ := hShare H (hH.trans hK.2.2.2.1) hiH hsH x hx
          (hK.2.2.2.1 (hsub hxs)) ⟨y,hy,e⟩
        exact ((hWK x).mp hxs).2 ⟨p,ho (Finset.mem_filter.mpr ⟨hp,z,hz,ez⟩),ex⟩
    have hgood : Good K' := ⟨hiK',hic,hK.2.2.1.trans hpin,hsub.trans hK.2.2.2.1,hn,guard⟩
    have hle := Nat.find_min' hex ⟨K',hgood,rfl⟩
    exact False.elim ((Nat.not_le_of_gt (Finset.card_lt_card hproper)) (hmin ▸ hle))

/-- Nonreplaceable holes can remain unanchored if each potentially
anchor-creating deficient exchange also removes every marked hole it touches. -/
theorem conjecture180_witnesses_of_guarded_anchored_replacement
    [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I Bad : Finset V)
    (hI : G.IsIndepSet (I : Set V)) (hW : (radius4W G r I).Nonempty)
    (hBad : ∀ x ∈ Bad, ∀ y ∈ I, G.dist r y = 4 → ¬ G.Adj x y)
    (hShare : ∀ H ⊆ radius4W G r I, G.IsIndepSet (H : Set V) →
      (exchangeParents G (radius4U G r I) H).card ≤ H.card →
      ∀ x ∈ Bad, x ∈ radius4W G r I → (∃ y ∈ H, G.Adj x y) →
        ∃ p ∈ radius4U G r I, G.Adj p x ∧ ∃ y ∈ H, G.Adj p y)
    (hGood : ∀ x ∈ radius4W G r I, x ∉ Bad →
        ∃ p ∈ radius4U G r I, G.Adj p x ∧
          ∀ w ∈ radius4W G r I, G.Adj x w → G.Adj p w) :
    RadiusFourWitnesses G r I := by
  classical
  rcases radius4_witnesses_or_guarded_strict G hG r hr I Bad hI hW hBad hShare with
    h | ⟨K,hi,hk,hpin,hs,hn,hstr,guard⟩
  · exact h
  obtain ⟨B,T,dec,hp,hb,hle,ht,hbnd⟩ := radius4_witnesses_of_replaceable_anchored_holes
    G hG r hr K hi hn hstr (by
      intro x hx ha
      have hxB : x ∉ Bad := by
        intro hbad
        obtain ⟨y,hy,hd,e⟩ := ha
        exact guard x hbad hx y hy hd e
      obtain ⟨p,hp,e,hpAll⟩ := hGood x (hs hx) hxB
      exact ⟨p,radius4_parent_of_hole_of_dist_three G r K hx
        (radius4_parent_layer_three G r I hp) e,e,fun w hw ew => hpAll w (hs hw) ew⟩)
  exact ⟨B,T,dec,hpin.trans hp,hb,hle,ht,(Nat.add_le_add_right (Nat.add_le_add_left hk 1) _).trans hbnd⟩


/-- It is enough to check shared parents on edges with two marked
ends: a replaceable end already supplies a parent for a crossing edge. -/
theorem conjecture180_witnesses_of_shared_parents_on_bad_holes
    [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I Bad : Finset V)
    (hI : G.IsIndepSet (I : Set V)) (hW : (radius4W G r I).Nonempty)
    (hBad : ∀ x ∈ Bad, ∀ y ∈ I, G.dist r y = 4 → ¬ G.Adj x y)
    (hShare : ∀ x ∈ Bad, x ∈ radius4W G r I →
      ∀ y ∈ Bad, y ∈ radius4W G r I → G.Adj x y →
        ∃ p ∈ radius4U G r I, G.Adj p x ∧ G.Adj p y)
    (hGood : ∀ x ∈ radius4W G r I, x ∉ Bad →
        ∃ p ∈ radius4U G r I, G.Adj p x ∧
          ∀ w ∈ radius4W G r I, G.Adj x w → G.Adj p w) :
    RadiusFourWitnesses G r I := by
  classical
  refine conjecture180_witnesses_of_guarded_anchored_replacement G hG r hr I Bad
    hI hW hBad ?_ hGood
  intro H hH _ _ x hx hwx he
  obtain ⟨y,hy,e⟩ := he
  by_cases hb : y ∈ Bad
  · obtain ⟨p,hp,ex,ey⟩ := hShare x hx hwx y hb (hH hy) e
    exact ⟨p,hp,ex,y,hy,ey⟩
  · obtain ⟨p,hp,py,common⟩ := hGood y (hH hy) hb
    exact ⟨p,hp,common x hwx e.symm,y,hy,py⟩

end WOWII180

#print axioms WOWII180.radius4_witnesses_or_guarded_strict
#print axioms WOWII180.conjecture180_witnesses_of_guarded_anchored_replacement

#print axioms WOWII180.conjecture180_witnesses_of_shared_parents_on_bad_holes
