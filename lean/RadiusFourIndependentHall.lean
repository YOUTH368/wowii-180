/- SPDX-License-Identifier: MIT -/
import RadiusFourMixedCover

namespace WOWII180
open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Any third-layer neighbor of a hard hole is a hard parent.
Hence the parent labels of surviving holes are independent of the
choice of the independent set used for the hard-hole definition. -/
theorem radius4_parent_of_hole_of_dist_three
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) (I : Finset V)
    {p w : V} (hw : w ∈ radius4W G r I) (hp : G.dist r p = 3) (e : G.Adj p w) :
    p ∈ radius4U G r I := by
  classical
  have hW : ¬ ∃ q ∈ radius4Q G r I ∪ radius4J G r I, G.Adj q w := by
    exact (show G.dist r w = 4 ∧ _ from by simpa [radius4W] using hw).2
  have hI : p ∈ I := by
    by_contra h
    have hq : p ∈ radius4Q G r I := by simp [radius4Q,hp,h]
    exact hW ⟨p,Finset.mem_union_left _ hq,e⟩
  have hno : ¬ ∃ q ∈ radius4Q G r I, G.Adj p q := by
    intro he
    have hj : p ∈ radius4J G r I := by simp [radius4J,hI,hp,he]
    exact hW ⟨p,Finset.mem_union_right _ hj,e⟩
  simpa only [radius4U,Finset.mem_filter] using And.intro hI (And.intro hp hno)

theorem radius4_parent_layer_three
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) (I : Finset V)
    {p : V} (hp : p ∈ radius4U G r I) : G.dist r p = 3 := by
  classical
  exact (show p ∈ I ∧ G.dist r p = 3 ∧ _ from by simpa [radius4U] using hp).2.1

variable [Nontrivial V]

/-- Hall on the independent subsets of the original hard holes
survives pin-preserving normalization. A maximum independent set of
the surviving holes then serves as a matched dominating set. -/
theorem conjecture180_witnesses_of_dist_le_four_of_independent_parent_hall
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I : Finset V)
    (hI : G.IsIndepSet (I : Set V)) (hWn : (radius4W G r I).Nonempty)
    (hHall : ∀ H ⊆ radius4W G r I, G.IsIndepSet (H : Set V) →
      H.card ≤ ((radius4U G r I).filter (fun p => ∃ w ∈ H, G.Adj p w)).card) :
    RadiusFourWitnesses G r I := by
  classical
  rcases radius4_witnesses_or_nonempty_strict G hG r hr I hI hWn with
    h | ⟨K,hi,hk,hpin,hs,hn,hstr⟩
  · exact h
  let W := radius4W G r K
  let cand := W.powerset.filter (fun X : Finset V => G.IsIndepSet (X : Set V))
  have hc : cand.Nonempty :=
    ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by simp),by simp⟩⟩
  obtain ⟨X,hX,hmax⟩ := Finset.exists_max_image cand Finset.card hc
  obtain ⟨hxw,hix⟩ := Finset.mem_filter.mp hX
  have hXW := Finset.mem_powerset.mp hxw
  have hdom : ∀ w ∈ W, w ∈ X ∨ ∃ x ∈ X, G.Adj x w := by
    intro w hw
    by_cases h : w ∈ X
    · exact Or.inl h
    · right
      by_contra! hn
      have hs : insert w X ⊆ W := Finset.insert_subset hw hXW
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
  obtain ⟨m,hmi,hm⟩ := parent_matching_of_hall G X (radius4U G r K) (by
    intro H hHX
    have hHW : H ⊆ radius4W G r K := hHX.trans hXW
    have he : (radius4U G r I).filter (fun p => ∃ w ∈ H, G.Adj p w) =
        (radius4U G r K).filter (fun p => ∃ w ∈ H, G.Adj p w) := by
      ext p
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hp,w,hw,e⟩
        exact ⟨radius4_parent_of_hole_of_dist_three G r K (hHW hw)
          (radius4_parent_layer_three G r I hp) e,w,hw,e⟩
      · rintro ⟨hp,w,hw,e⟩
        exact ⟨radius4_parent_of_hole_of_dist_three G r I (hs (hHW hw))
          (radius4_parent_layer_three G r K hp) e,w,hw,e⟩
    rw [← he]
    exact hHall H (hHW.trans hs) (fun _ a _ b hne e => hix (hHX a) (hHX b) hne e))
  obtain ⟨B,T,dec,hp,hb,hle,ht,hbnd⟩ := radius4_witnesses_of_matched_dominating_holes
    G hG r hr K X X hi hn hstr hXW hXW hix le_rfl hdom m hmi hm
  exact ⟨B,T,dec,hpin.trans hp,hb,hle,ht,(Nat.add_le_add_right (Nat.add_le_add_left hk 1) _).trans hbnd⟩

/-- If each hard parent's hole neighborhood is a clique, choosing one
parent per independent hole always gives distinct labels. -/
theorem conjecture180_witnesses_of_dist_le_four_of_parent_neighborhood_cliques
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I : Finset V)
    (hI : G.IsIndepSet (I : Set V)) (hWn : (radius4W G r I).Nonempty)
    (hCl : ∀ p ∈ radius4U G r I, ∀ x ∈ radius4W G r I, ∀ y ∈ radius4W G r I,
      x ≠ y → G.Adj p x → G.Adj p y → G.Adj x y) :
    RadiusFourWitnesses G r I := by
  classical
  refine conjecture180_witnesses_of_dist_le_four_of_independent_parent_hall G hG r hr I hI hWn ?_
  intro H hHW hiH
  have hex (x : V) (hx : x ∈ H) : ∃ p ∈ radius4U G r I, G.Adj p x :=
    (radius4W_has_parent G hG r I hI x (hHW hx)).2.2
  let m (x : V) := if h : x ∈ H then Classical.choose (hex x h) else r
  have hm (x : V) (hx : x ∈ H) : m x ∈ radius4U G r I ∧ G.Adj (m x) x := by
    simpa [m,hx] using Classical.choose_spec (hex x hx)
  have hinj : Set.InjOn m (H : Set V) := by
    intro x hx y hy heq
    by_contra hd
    exact hiH hx hy hd (hCl (m x) (hm x hx).1 x (hHW hx) y (hHW hy) hd
      (hm x hx).2 (heq.symm ▸ (hm y hy).2))
  have hsub : H.image m ⊆ (radius4U G r I).filter (fun p => ∃ w ∈ H, G.Adj p w) := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_filter.mpr ⟨(hm x hx).1,x,hx,(hm x hx).2⟩
  simpa only [Finset.card_image_of_injOn hinj] using Finset.card_le_card hsub

end WOWII180

#print axioms WOWII180.radius4_parent_of_hole_of_dist_three
#print axioms WOWII180.radius4_parent_layer_three
#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_independent_parent_hall
#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_parent_neighborhood_cliques
