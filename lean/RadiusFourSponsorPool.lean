/- SPDX-License-Identifier: MIT -/
import RadiusFourParentSponsors

namespace WOWII180
open SimpleGraph

variable {V : Type*} [Fintype V] [Nontrivial V] [DecidableEq V]

/-- Use one safe sponsor for each of its selected labels. The only Hall
problem is on pivots with no neighbor in the expanded reserve. -/
theorem radius4_witnesses_of_sponsor_pool
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I X Y C D : Finset V) (m : V → V)
    (hI : G.IsIndepSet (I : Set V)) (hWn : (radius4W G r I).Nonempty)
    (hstrict : RadiusFourStrict G r I)
    (hX : X ⊆ radius4W G r I) (hY : Y ⊆ radius4W G r I)
    (hiY : G.IsIndepSet (Y : Set V)) (budget : C.card + X.card ≤ Y.card)
    (hC : C ⊆ radius4U G r I) (hD : D ⊆ X)
    (sponsor : ∀ z ∈ D, m z ∈ radius4U G r I ∧ G.Adj (m z) z ∧
      ∀ w ∈ radius4W G r I, G.Adj z w →
        (¬ ∃ c ∈ C, G.Adj c w) → G.Adj (m z) w)
    (cover : ∀ w ∈ radius4W G r I, w ∈ X ∨ ∃ x ∈ X ∪ C, G.Adj x w) :
    let P := D.image m
    let R := X.filter (fun x => ¬ ∃ p ∈ C ∪ P, G.Adj p x)
    (∀ T ⊆ R, T.card ≤ (exchangeParents G (radius4U G r I) T).card) →
    RadiusFourWitnesses G r I := by
  classical
  intro P R hall
  let U := radius4U G r I
  let W := radius4W G r I
  have hP : P ⊆ U := by
    intro p hp
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hp
    exact (sponsor z hz).1
  have own (p : V) (hp : p ∈ P) : ∃ z ∈ D, m z = p := Finset.mem_image.mp hp
  let z (p : V) : V := if hp : p ∈ P then Classical.choose (own p hp) else r
  have hz (p : V) (hp : p ∈ P) : z p ∈ D ∧ m (z p) = p := by
    simpa [z,hp] using Classical.choose_spec (own p hp)
  let Z := P.image z
  let X' := X \ Z
  let C' := C ∪ P
  have hZ : Z ⊆ X := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    exact hD (hz p hp).1
  have zi : Set.InjOn z (P : Set V) := by
    intro p hp q hq e
    exact (hz p hp).2.symm.trans ((congrArg m e).trans (hz q hq).2)
  have hZP : Z.card = P.card := Finset.card_image_of_injOn zi
  have hX' : X' ⊆ X := Finset.sdiff_subset
  have hB : C'.card + X'.card ≤ Y.card := by
    have h₁ := Finset.card_union_le C P
    have h₂ := Finset.card_sdiff_of_subset hZ
    have h₃ := Finset.card_le_card hZ
    change (C ∪ P).card + (X \ Z).card ≤ Y.card
    omega
  have newCover (w : V) (hw : w ∈ W) : w ∈ X' ∨ ∃ p ∈ X' ∪ C', G.Adj p w := by
    by_cases hc : ∃ c ∈ C, G.Adj c w
    · obtain ⟨c,hc,e⟩ := hc
      exact Or.inr ⟨c,Finset.mem_union_right _ (Finset.mem_union_left _ hc),e⟩
    · have repaired (a : V) (ha : a ∈ Z) (e : w = a ∨ G.Adj a w) :
          w ∈ X' ∨ ∃ p ∈ X' ∪ C', G.Adj p w := by
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨hd,he⟩ := hz p hp
        obtain ⟨_,eh,sub⟩ := sponsor (z p) hd
        have ew : G.Adj p w := by
          rw [← he]
          rcases e with rfl | e
          · exact eh
          · exact sub w hw e hc
        exact Or.inr ⟨p,Finset.mem_union_right _ (Finset.mem_union_right _ hp),ew⟩
      rcases cover w hw with h | ⟨x,hx,e⟩
      · by_cases hZ : w ∈ Z
        · exact repaired w hZ (Or.inl rfl)
        · exact Or.inl (Finset.mem_sdiff.mpr ⟨h,hZ⟩)
      · rcases Finset.mem_union.mp hx with h | h
        · by_cases hZ : x ∈ Z
          · exact repaired x hZ (Or.inr e)
          · exact Or.inr ⟨x,Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h,hZ⟩),e⟩
        · exact False.elim (hc ⟨x,h,e⟩)
  obtain ⟨f,fi,hf⟩ := parent_matching_of_hall G R U hall
  have hsub : X'.filter (fun x => ¬ ∃ p ∈ C', G.Adj p x) ⊆ R := by
    intro x hx
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hX' ha,hb⟩
  exact radius4_witnesses_of_mixed_hole_cover G hG r hr I X' Y C'
    hI hWn hstrict (hX'.trans hX) hY hiY hB (Finset.union_subset hC hP) newCover f
    (fi.mono hsub) (fun x hx hn => hf x (hsub (Finset.mem_filter.mpr ⟨hx,hn⟩)))


/-- If the pool takes care of every anchored pivot, strict expansion
from normalization certifies all remaining matching tests. -/
theorem radius4_witnesses_of_sponsors_for_anchored_pivots
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I X Y C D : Finset V) (m : V → V)
    (hI : G.IsIndepSet (I : Set V)) (hWn : (radius4W G r I).Nonempty)
    (hstrict : RadiusFourStrict G r I)
    (hX : X ⊆ radius4W G r I) (hY : Y ⊆ radius4W G r I)
    (hiY : G.IsIndepSet (Y : Set V)) (budget : C.card + X.card ≤ Y.card)
    (hC : C ⊆ radius4U G r I) (hD : D ⊆ X)
    (sponsor : ∀ z ∈ D, m z ∈ radius4U G r I ∧ G.Adj (m z) z ∧
      ∀ w ∈ radius4W G r I, G.Adj z w →
        (¬ ∃ c ∈ C, G.Adj c w) → G.Adj (m z) w)
    (cover : ∀ w ∈ radius4W G r I, w ∈ X ∨ ∃ x ∈ X ∪ C, G.Adj x w) :
    let P := D.image m
    G.IsIndepSet (X : Set V) →
    (∀ x ∈ X, (∃ y ∈ I, G.dist r y = 4 ∧ G.Adj x y) →
      ∃ p ∈ C ∪ P, G.Adj p x) →
    RadiusFourWitnesses G r I := by
  classical
  intro P iX anchored
  refine radius4_witnesses_of_sponsor_pool G hG r hr I X Y C D m
    hI hWn hstrict hX hY hiY budget hC hD sponsor cover ?_
  intro T hT
  by_cases hn : T.Nonempty
  · have sub (x : V) (hx : x ∈ T) : x ∈ X := (Finset.mem_filter.mp (hT hx)).1
    have h := hstrict T (exchangeParents G (radius4U G r I) T) hn
      (fun x hx => hX (sub x hx))
      (fun _ hx _ hy hne e => iX (sub _ hx) (sub _ hy) hne e)
      (fun x hx y hy hd e => (Finset.mem_filter.mp (hT hx)).2
        (anchored x (sub x hx) ⟨y,hy,hd,e⟩))
      (fun _ => Finset.mem_filter)
    exact Nat.le_of_lt h
  · have he : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    simp [he]

/-- In a normalized instance it suffices that each anchored hole has
one parent covering its closed neighborhood among the hard holes.
Unanchored holes require no such parent. -/
theorem radius4_witnesses_of_replaceable_anchored_holes
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I : Finset V)
    (hI : G.IsIndepSet (I : Set V)) (hWn : (radius4W G r I).Nonempty)
    (hstrict : RadiusFourStrict G r I)
    (replace : ∀ x ∈ radius4W G r I, (∃ y ∈ I, G.dist r y = 4 ∧ G.Adj x y) →
      ∃ p ∈ radius4U G r I, G.Adj p x ∧
        ∀ w ∈ radius4W G r I, G.Adj x w → G.Adj p w) :
    RadiusFourWitnesses G r I := by
  classical
  let W := radius4W G r I
  let D0 := W.powerset.filter (fun X : Finset V => G.IsIndepSet (X : Set V))
  have neD : D0.Nonempty :=
    ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by simp),by simp⟩⟩
  obtain ⟨X,hX,hmax⟩ := Finset.exists_max_image D0 Finset.card neD
  obtain ⟨sub,iX⟩ := Finset.mem_filter.mp hX
  have hXW := Finset.mem_powerset.mp sub
  have dom (w : V) (hw : w ∈ W) : w ∈ X ∨ ∃ x ∈ X, G.Adj x w := by
    by_cases h : w ∈ X
    · exact Or.inl h
    · right
      by_contra! hn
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
          · exact iX eA eB hne e
      have mem : insert w X ∈ D0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hw hXW),hi⟩
      have hle := hmax (insert w X) mem
      rw [Finset.card_insert_of_notMem h] at hle
      omega
  let D := X.filter (fun x => ∃ y ∈ I, G.dist r y = 4 ∧ G.Adj x y)
  have hD : D ⊆ X := Finset.filter_subset _ _
  have rep (x : V) (hx : x ∈ D) : ∃ p ∈ radius4U G r I, G.Adj p x ∧
      ∀ w ∈ W, G.Adj x w → G.Adj p w :=
    replace x (hXW (hD hx)) (Finset.mem_filter.mp hx).2
  let m (x : V) : V := if hx : x ∈ D then Classical.choose (rep x hx) else r
  have hm (x : V) (hx : x ∈ D) : m x ∈ radius4U G r I ∧ G.Adj (m x) x ∧
      ∀ w ∈ W, G.Adj x w → G.Adj (m x) w := by
    simpa [m,hx] using Classical.choose_spec (rep x hx)
  refine radius4_witnesses_of_sponsors_for_anchored_pivots G hG r hr I X X ∅ D m
    hI hWn hstrict hXW hXW iX (by simp) (Finset.empty_subset _) hD ?_ ?_ iX ?_
  · intro x hx
    exact ⟨(hm x hx).1,(hm x hx).2.1,fun w hw e _ => (hm x hx).2.2 w hw e⟩
  · intro w hw
    simpa using dom w hw
  · intro x hx hA
    have hd : x ∈ D := Finset.mem_filter.mpr ⟨hx,hA⟩
    exact ⟨m x,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,hd,rfl⟩),(hm x hd).2.1⟩

end WOWII180

#print axioms WOWII180.radius4_witnesses_of_sponsor_pool

#print axioms WOWII180.radius4_witnesses_of_sponsors_for_anchored_pivots

#print axioms WOWII180.radius4_witnesses_of_replaceable_anchored_holes
