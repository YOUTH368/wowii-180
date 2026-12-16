/- SPDX-License-Identifier: MIT -/
import RadiusFourLocalDeficiency

namespace WOWII180
open SimpleGraph

variable {V : Type*}

/-- Original hard holes with no anchor among the original fourth-layer pins. -/
noncomputable def radius4Unanchored [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : V) (I : Finset V) : Finset V := by
  classical
  exact (radius4W G r I).filter fun x => ∀ y ∈ I, G.dist r y = 4 → ¬ G.Adj x y

theorem mem_radius4Unanchored [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : V) (I : Finset V) (x : V) :
    x ∈ radius4Unanchored G r I ↔
      x ∈ radius4W G r I ∧ ∀ y ∈ I, G.dist r y = 4 → ¬ G.Adj x y := by
  classical
  simp only [radius4Unanchored,Finset.mem_filter]

/-- Only initially unanchored holes need be tested during normalization. -/
theorem radius4_witnesses_or_unanchored_guarded_strict
    [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4)
    (I Bad : Finset V) (hI : G.IsIndepSet (I : Set V)) (hW : (radius4W G r I).Nonempty)
    (hBad : ∀ x ∈ Bad, ∀ y ∈ I, G.dist r y = 4 → ¬ G.Adj x y)
    (hShare : ∀ H ⊆ radius4Unanchored G r I, G.IsIndepSet (H : Set V) →
      (exchangeParents G (radius4U G r I) H).card ≤ H.card →
      ∀ x ∈ Bad, x ∈ radius4Unanchored G r I → (∃ y ∈ H, G.Adj x y) →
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
    have hHU : H ⊆ radius4Unanchored G r I := by
      intro z hz
      refine (mem_radius4Unanchored G r I z).mpr ⟨hK.2.2.2.1 (hH hz),?_⟩
      intro y hy hd
      have hyK : y ∈ K := (Finset.mem_filter.mp (hK.2.2.1
        (Finset.mem_filter.mpr ⟨hy,by rw [hd]; exact ⟨2, rfl⟩⟩))).1
      exact hno z hz y hyK hd
    have hsH := (Finset.card_le_card ho).trans hph
    have guard : ∀ x ∈ Bad, x ∈ radius4W G r K' →
        ∀ y ∈ K', G.dist r y = 4 → ¬ G.Adj x y := by
      intro x hx hxs y hy hd e
      change y ∈ (K \ P) ∪ H at hy
      rcases Finset.mem_union.mp hy with hy | hy
      · exact hK.2.2.2.2.2 x hx (hsub hxs) y (Finset.mem_sdiff.mp hy).1 hd e
      · obtain ⟨p,hp,ex,z,hz,ez⟩ := hShare H hHU hiH hsH x hx
          ((mem_radius4Unanchored G r I x).mpr ⟨hK.2.2.2.1 (hsub hxs),hBad x hx⟩) ⟨y,hy,e⟩
        exact ((hWK x).mp hxs).2 ⟨p,ho (Finset.mem_filter.mpr ⟨hp,z,hz,ez⟩),ex⟩
    have hgood : Good K' := ⟨hiK',hic,hK.2.2.1.trans hpin,hsub.trans hK.2.2.2.1,hn,guard⟩
    have hle := Nat.find_min' hex ⟨K',hgood,rfl⟩
    exact False.elim ((Nat.not_le_of_gt (Finset.card_lt_card hproper)) (hmin ▸ hle))

/-- Nonreplaceable holes can remain unanchored if each potentially
anchor-creating deficient exchange also removes every marked hole it touches. -/
theorem conjecture180_witnesses_of_unanchored_guard
    [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I Bad : Finset V)
    (hI : G.IsIndepSet (I : Set V)) (hW : (radius4W G r I).Nonempty)
    (hBad : ∀ x ∈ Bad, ∀ y ∈ I, G.dist r y = 4 → ¬ G.Adj x y)
    (hShare : ∀ H ⊆ radius4Unanchored G r I, G.IsIndepSet (H : Set V) →
      (exchangeParents G (radius4U G r I) H).card ≤ H.card →
      ∀ x ∈ Bad, x ∈ radius4Unanchored G r I → (∃ y ∈ H, G.Adj x y) →
        ∃ p ∈ radius4U G r I, G.Adj p x ∧ ∃ y ∈ H, G.Adj p y)
    (hGood : ∀ x ∈ radius4W G r I, x ∉ Bad →
        ∃ p ∈ radius4U G r I, G.Adj p x ∧
          ∀ w ∈ radius4W G r I, G.Adj x w → G.Adj p w) :
    RadiusFourWitnesses G r I := by
  classical
  rcases radius4_witnesses_or_unanchored_guarded_strict G hG r hr I Bad hI hW hBad hShare with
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



theorem conjecture180_witnesses_of_unanchored_local_deficiency
    [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4)
    (I Bad : Finset V) (hI : G.IsIndepSet (I : Set V)) (hW : (radius4W G r I).Nonempty)
    (hBad : ∀ x ∈ Bad, ∀ y ∈ I, G.dist r y = 4 → ¬ G.Adj x y) :
    let W₀ := radius4Unanchored G r I
    let U := radius4U G r I
    (∀ x ∈ Bad, x ∈ W₀ → ∀ y ∈ W₀, G.Adj x y →
      (¬ ∃ p ∈ U, G.Adj p x ∧ G.Adj p y) →
      ∀ A ⊆ radius4GuardRemainder G W₀ U x y, G.IsIndepSet (A : Set V) →
        let P := exchangeParents G U {y}
        A.card + 2 ≤ P.card + (exchangeParents G (U \ P) A).card) →
    (∀ x ∈ radius4W G r I, x ∉ Bad →
        ∃ p ∈ radius4U G r I, G.Adj p x ∧
          ∀ w ∈ radius4W G r I, G.Adj x w → G.Adj p w) →
    RadiusFourWitnesses G r I := by
  intro W₀ U guard repl
  exact conjecture180_witnesses_of_unanchored_guard G hG r hr I Bad hI hW hBad
    ((exchange_parent_guard_iff_local_deficiency G W₀ U Bad).mpr guard) repl


/-- Maximum independent sets rule out negative parent surplus. -/
theorem radius4_unanchored_parent_hall_of_maximum
    [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I H : Finset V)
    (hI : G.IsIndepSet (I : Set V))
    (maximum : ∀ J : Finset V, G.IsIndepSet (J : Set V) → J.card ≤ I.card)
    (hH : H ⊆ radius4Unanchored G r I) (iH : G.IsIndepSet (H : Set V)) :
    H.card ≤ (exchangeParents G (radius4U G r I) H).card := by
  let P := exchangeParents G (radius4U G r I) H
  obtain ⟨ik,hk,_,_⟩ := radius4_exchange_hard_holes G hG r hr I H P hI iH
    (fun z hz => ((mem_radius4Unanchored G r I z).mp (hH hz)).1)
    (fun _ => Finset.mem_filter)
    (fun z hz => ((mem_radius4Unanchored G r I z).mp (hH hz)).2)
  have hb := maximum _ ik
  change H.card ≤ P.card
  omega

end WOWII180

#print axioms WOWII180.radius4_unanchored_parent_hall_of_maximum

#print axioms WOWII180.conjecture180_witnesses_of_unanchored_local_deficiency
