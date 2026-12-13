/- SPDX-License-Identifier: MIT -/
import RadiusFourReserved

namespace WOWII180
open SimpleGraph

variable {V : Type*}


/-- Stop a bulk exchange before it empties a nonempty hard-hole set:
the labels that would be removed already pay for a covering witness. -/
theorem conjecture180_witnesses_before_terminal_exchange
    [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I H P : Finset V)
    (hI : G.IsIndepSet (I : Set V)) (hiH : G.IsIndepSet (H : Set V))
    (hH : H ⊆ radius4W G r I) (hHn : H.Nonempty)
    (hP : ∀ u, u ∈ P ↔ u ∈ radius4U G r I ∧ ∃ x ∈ H, G.Adj u x)
    (hno : ∀ x ∈ H, ∀ y ∈ I, G.dist r y = 4 → ¬ G.Adj x y)
    (hBudget : P.card ≤ H.card) (hEmpty : radius4W G r ((I \ P) ∪ H) = ∅) :
    ∃ (B : Finset V) (T : SimpleGraph V) (_ : DecidableRel T.Adj),
      I.filter (fun v => Even (G.dist r v)) ⊆ B ∧
      (G.induce (B : Set V)).IsBipartite ∧ T ≤ G ∧ T.IsTree ∧
      1 + I.card + (Finset.univ.filter (fun v => Even (G.dist r v))).card ≤
        (Finset.univ.filter (fun v => T.degree v = 1)).card + B.card := by
  classical
  obtain ⟨_,_,_,hW⟩ := radius4_exchange_hard_holes G hG r hr I H P hI hiH hH hP hno
  have hcover (w : V) (hw : w ∈ radius4W G r I) : ∃ u ∈ P, G.Adj u w := by
    by_contra h
    have he := (hW w).mpr ⟨hw,h⟩
    simp [hEmpty] at he
  obtain ⟨w,hw⟩ := hHn
  obtain ⟨p,hp,_⟩ := hcover w (hH hw)
  exact conjecture180_witnesses_of_dist_le_four_of_parent_cover G hG r hr I P H hI
    (fun u hu => ((hP u).mp hu).1) ⟨p,hp⟩ hcover hH hiH hBudget


/-- The fixed-root obligation, with the specified even-distance pins. -/
abbrev RadiusFourWitnesses [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : V) (I : Finset V) : Prop :=
    ∃ (B : Finset V) (T : SimpleGraph V) (_ : DecidableRel T.Adj),
      I.filter (fun v => Even (G.dist r v)) ⊆ B ∧
      (G.induce (B : Set V)).IsBipartite ∧ T ≤ G ∧ T.IsTree ∧
      1 + I.card + (Finset.univ.filter (fun v => Even (G.dist r v))).card ≤
        (Finset.univ.filter (fun v => T.degree v = 1)).card + B.card

/-- Strict expansion among independent hard holes without a fourth-layer anchor
in the prescribed independent set. -/
def RadiusFourStrict [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) (I : Finset V) : Prop :=
  ∀ H P : Finset V, H.Nonempty → H ⊆ radius4W G r I → G.IsIndepSet (H : Set V) →
    (∀ x ∈ H, ∀ y ∈ I, G.dist r y = 4 → ¬ G.Adj x y) →
    (∀ u, u ∈ P ↔ u ∈ radius4U G r I ∧ ∃ x ∈ H, G.Adj u x) →
    H.card < P.card

/-- Reduce to a strictly expanding nonempty hard-hole set, or get the
original fixed-root witnesses directly. In particular, a terminal
exchange never forces the proof into the initially-empty case. -/
theorem radius4_witnesses_or_nonempty_strict
    [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4)
    (I : Finset V) (hI : G.IsIndepSet (I : Set V)) (hW : (radius4W G r I).Nonempty) :
    RadiusFourWitnesses G r I ∨
      ∃ K : Finset V, G.IsIndepSet (K : Set V) ∧ I.card ≤ K.card ∧
        I.filter (fun v => Even (G.dist r v)) ⊆ K.filter (fun v => Even (G.dist r v)) ∧
        radius4W G r K ⊆ radius4W G r I ∧ (radius4W G r K).Nonempty ∧
        RadiusFourStrict G r K := by
  classical
  let pins (J : Finset V) := J.filter (fun v => Even (G.dist r v))
  let Good (K : Finset V) := G.IsIndepSet (K : Set V) ∧ I.card ≤ K.card ∧
    pins I ⊆ pins K ∧ radius4W G r K ⊆ radius4W G r I ∧ (radius4W G r K).Nonempty
  have hex : ∃ n : ℕ, ∃ K : Finset V, Good K ∧ (radius4W G r K).card = n :=
    ⟨_,I,⟨hI,le_rfl,fun _ h => h,fun _ h => h,hW⟩,rfl⟩
  obtain ⟨K,hK,hmin⟩ := Nat.find_spec hex
  by_cases hstrict : RadiusFourStrict G r K
  · exact Or.inr ⟨K,hK.1,hK.2.1,hK.2.2.1,hK.2.2.2.1,hK.2.2.2.2,hstrict⟩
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
    have hgood : Good K' := ⟨hiK',hic,hK.2.2.1.trans hpin,hsub.trans hK.2.2.2.1,hn⟩
    have hle := Nat.find_min' hex ⟨K',hgood,rfl⟩
    exact False.elim ((Nat.not_le_of_gt (Finset.card_lt_card hproper)) (hmin ▸ hle))

end WOWII180

#print axioms WOWII180.conjecture180_witnesses_before_terminal_exchange
#print axioms WOWII180.radius4_witnesses_or_nonempty_strict
