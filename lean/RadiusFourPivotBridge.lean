/- SPDX-License-Identifier: MIT -/
import RadiusFourLinkedPivot

namespace WOWII180
open SimpleGraph

variable {V : Type*} [Fintype V] [Nontrivial V] [DecidableEq V]

/-- A pivot can attach through one extra vertex leading to a different
pivot or a retained parent, while dropping its own parent's demand. -/
theorem conjecture180_witnesses_of_dist_le_four_of_extra_pivot_bridge
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I X Y A : Finset V) (x p z : V) (m : V → V)
    (hI : G.IsIndepSet (I : Set V))
    (hY : Y ⊆ radius4W G r I) (hiY : G.IsIndepSet (Y : Set V))
    (hcover : ∀ w ∈ radius4W G r I, w ∈ X ∨ ∃ y ∈ X, G.Adj y w)
    (hcost : X.card + X.card ≤ Y.card + 1)
    (hx : x ∈ X) (hp : p ∈ radius4U G r I) (ep : G.Adj p x)
    (hm : ∀ y ∈ X.erase x, m y ∈ radius4U G r I \ {p} ∧ G.Adj (m y) y)
    (hAc : A.card ≤ 1)
    (hA : ∀ a ∈ A, (∃ y ∈ X.erase x, G.Adj a y) ∨
      (∃ q ∈ (X.erase x).image m, G.Adj q a))
    (hz : z ∈ X.erase x ∪ A) (ez : G.Adj x z) :
    RadiusFourWitnesses G r I := by
  classical
  let U := radius4U G r I
  have hxpos := Finset.card_pos.mpr (show X.Nonempty from ⟨x,hx⟩)
  have hYpos : 0 < Y.card := by omega
  by_cases hLive : (U \ {p}).Nonempty
  swap
  · refine conjecture180_witnesses_of_dist_le_four_of_parent_cover G hG r hr I {p} Y hI
      (by simpa using hp) (by simp) ?_ hY hiY (by simpa using hYpos)
    intro w hw
    obtain ⟨t,ht,et⟩ := (radius4W_has_parent G hG r I hI w hw).2.2
    have e : t = p := by
      by_contra hn
      exact hLive ⟨t,Finset.mem_sdiff.mpr ⟨ht,by simpa using hn⟩⟩
    exact ⟨p,by simp,e ▸ et⟩
  let D := X.erase x
  let P := D.image m
  have hP : P ⊆ U \ {p} := by
    intro t ht
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp ht
    exact (hm y hy).1
  let F := X ∪ A
  have hDF : D ∪ A ⊆ F := Finset.union_subset_union (Finset.erase_subset _ _) (fun _ h => h)
  have reach (v : (F : Set V)) (hv : v.1 ∈ D ∪ A) :
      ∃ y : (F : Set V), (G.induce (F : Set V)).Reachable v y ∧
        ∃ t ∈ radius4Q G r I ∪ radius4J G r I ∪ P, G.Adj t y.1 := by
    rcases Finset.mem_union.mp hv with hd | ha
    · exact ⟨v,Reachable.rfl,m v.1,Finset.mem_union_right _
        (Finset.mem_image_of_mem _ hd),(hm v.1 hd).2⟩
    · rcases hA v.1 ha with ⟨y,hy,e⟩ | ⟨q,hq,e⟩
      · let yf : (F : Set V) := ⟨y,hDF (Finset.mem_union_left _ hy)⟩
        have ee : (G.induce (F : Set V)).Adj v yf := e
        exact ⟨yf,ee.reachable,m y,Finset.mem_union_right _
          (Finset.mem_image_of_mem _ hy),(hm y hy).2⟩
      · exact ⟨v,Reachable.rfl,q,Finset.mem_union_right _ hq,e⟩
  have hcP : P.card ≤ D.card := Finset.card_image_le
  have hcD : D.card = X.card - 1 := Finset.card_erase_of_mem hx
  have hcF : F.card ≤ X.card + A.card := Finset.card_union_le _ _
  refine conjecture180_witnesses_of_dist_le_four_of_repair_or_root_mem
    G hG r hr I {p} P F Y hI (by simpa using hp) hP ?_ (fun _ => hLive) ?_ ?_ hY hiY ?_
  · intro t ht
    obtain rfl := Finset.mem_singleton.mp ht
    exact ⟨x,Finset.mem_union_left _ hx,ep.symm⟩
  · intro y
    by_cases hy : y.1 = x
    · let zf : (F : Set V) := ⟨z,hDF hz⟩
      have e : (G.induce (F : Set V)).Adj y zf := by
        change G.Adj y.1 z
        rw [hy]
        exact ez
      obtain ⟨y,hy',hyA⟩ := reach zf hz
      exact ⟨y,e.reachable.trans hy',hyA⟩
    · have hd : y.1 ∈ D ∪ A := by
        rcases Finset.mem_union.mp y.2 with hyX | hyA
        · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hy,hyX⟩)
        · exact Finset.mem_union_right _ hyA
      exact reach y hd
  · intro w hw
    rcases hcover w hw with hwX | ⟨y,hy,ey⟩
    · exact Or.inl (Finset.mem_union_left _ hwX)
    · exact Or.inr ⟨y,Finset.mem_union_right _ (Finset.mem_union_left _ hy),ey⟩
  · rw [Finset.card_singleton]
    omega

/-- One extra vertex can bridge two pivots, or bridge one pivot to a
third-layer parent of another, for the same twice-minus-one budget. -/
theorem conjecture180_witnesses_of_dist_le_four_of_short_pivot_bridge
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I X Y : Finset V)
    (hI : G.IsIndepSet (I : Set V)) (hX : X ⊆ radius4W G r I)
    (hY : Y ⊆ radius4W G r I) (hiY : G.IsIndepSet (Y : Set V))
    (hcover : ∀ w ∈ radius4W G r I, w ∈ X ∨ ∃ y ∈ X, G.Adj y w)
    (hcost : X.card + X.card ≤ Y.card + 1)
    (hbridge : ∃ x ∈ X, ∃ z ∈ X, x ≠ z ∧ ∃ w, G.Adj x w ∧
      (G.Adj w z ∨ ∃ q ∈ radius4U G r I, G.Adj q z ∧ G.Adj q w)) :
    RadiusFourWitnesses G r I := by
  classical
  let U := radius4U G r I
  by_cases hShared : ∃ a ∈ X, ∃ b ∈ X, a ≠ b ∧ ∃ p ∈ U, G.Adj p a ∧ G.Adj p b
  · exact conjecture180_witnesses_of_dist_le_four_of_non_private_pivot_parents
      G hG r hr I X Y hI hX hY hiY hcover hcost (Or.inl hShared)
  obtain ⟨x,hx,z,hz,hxz,w,ex,hbridge'⟩ := hbridge
  obtain ⟨p,hp,ep⟩ := (radius4W_has_parent G hG r I hI x (hX hx)).2.2
  let D := X.erase x
  have hzD : z ∈ D := Finset.mem_erase.mpr ⟨hxz.symm,hz⟩
  have no (v : V) (hv : v ∈ D) : ¬ G.Adj p v := by
    intro e
    obtain ⟨hne,hv'⟩ := Finset.mem_erase.mp hv
    exact hShared ⟨v,hv',x,hx,hne,p,hp,e,ep⟩
  have hpar (v : V) (hv : v ∈ D) : ∃ t ∈ U \ {p}, G.Adj t v := by
    obtain ⟨t,ht,e⟩ := (radius4W_has_parent G hG r I hI v (hX (Finset.mem_erase.mp hv).2)).2.2
    have hn : t ≠ p := fun h => no v hv (h ▸ e)
    exact ⟨t,Finset.mem_sdiff.mpr ⟨ht,by simpa using hn⟩,e⟩
  let f (v : V) := if h : v ∈ D then Classical.choose (hpar v h) else r
  have hf (v : V) (hv : v ∈ D) : f v ∈ U \ {p} ∧ G.Adj (f v) v := by
    simpa [f,hv] using Classical.choose_spec (hpar v hv)
  have finish (m : V → V) (hm : ∀ v ∈ D, m v ∈ U \ {p} ∧ G.Adj (m v) v)
      (ha : G.Adj w z ∨ ∃ q ∈ D.image m, G.Adj q w) : RadiusFourWitnesses G r I := by
    refine conjecture180_witnesses_of_dist_le_four_of_extra_pivot_bridge G hG r hr I X Y {w}
      x p w m hI hY hiY hcover hcost hx hp ep hm (by simp) ?_
      (Finset.mem_union_right _ (by simp)) ex
    intro a ha'
    obtain rfl := Finset.mem_singleton.mp ha'
    exact ha.imp (fun e => ⟨z,hzD,e⟩) id
  rcases hbridge' with e | ⟨q,hq,eq,ew⟩
  · exact finish f hf (Or.inl e)
  · have hn : q ≠ p := fun h => no z hzD (h ▸ eq)
    let m (v : V) := if v = z then q else f v
    refine finish m ?_ (Or.inr ⟨q,Finset.mem_image.mpr ⟨z,hzD,by simp [m]⟩,ew⟩)
    intro v hv
    by_cases h : v = z
    · subst v
      simpa [m,hn] using And.intro hq eq
    · simpa [m,h] using hf v hv

end WOWII180
#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_extra_pivot_bridge
#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_short_pivot_bridge
