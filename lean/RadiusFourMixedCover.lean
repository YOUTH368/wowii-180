/- SPDX-License-Identifier: MIT -/
import RadiusFourSmallIndependence

namespace WOWII180
open SimpleGraph

variable {V : Type*} [Fintype V] [Nontrivial V] [DecidableEq V]

/-- A mixed cover in a normalized radius-four instance: reserve any named
parents, and match only the pivots not adjacent to a reserved parent.
The independent witness pays for the pivots plus the reserved labels. -/
theorem radius4_witnesses_of_mixed_hole_cover
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I X Y C : Finset V)
    (hI : G.IsIndepSet (I : Set V)) (hWn : (radius4W G r I).Nonempty)
    (hstrict : RadiusFourStrict G r I)
    (hX : X ⊆ radius4W G r I) (hY : Y ⊆ radius4W G r I)
    (hiY : G.IsIndepSet (Y : Set V)) (hcard : C.card + X.card ≤ Y.card)
    (hC : C ⊆ radius4U G r I)
    (hCover : ∀ w ∈ radius4W G r I, w ∈ X ∨ ∃ x ∈ X ∪ C, G.Adj x w)
    (m : V → V)
    (hinj : Set.InjOn m (X.filter (fun x => ¬ ∃ c ∈ C, G.Adj c x) : Set V))
    (hm : ∀ x ∈ X, (¬ ∃ c ∈ C, G.Adj c x) →
      m x ∈ radius4U G r I ∧ G.Adj (m x) x) :
    RadiusFourWitnesses G r I := by
  classical
  let U := radius4U G r I
  let Xf := X.filter (fun x => ¬ ∃ c ∈ C, G.Adj c x)
  let L := U.filter (fun p => ∃ x ∈ Xf, G.Adj p x)
  have hXf : Xf ⊆ X := Finset.filter_subset _ _
  let no (x : V) := ∀ u ∈ I, G.dist r u = 4 → ¬ G.Adj x u
  let X0 := Xf.filter no
  have hX0 : X0 ⊆ Xf := Finset.filter_subset _ _
  have hL : L ⊆ U := Finset.filter_subset _ _
  have hm' (x : V) (hx : x ∈ Xf) : m x ∈ L ∧ G.Adj (m x) x := by
    obtain ⟨hp,e⟩ := hm x (hXf hx) (Finset.mem_filter.mp hx).2
    exact ⟨Finset.mem_filter.mpr ⟨hp,x,hx,e⟩,e⟩
  have hCL : Disjoint C L := Finset.disjoint_left.mpr (by
    intro p hp hl
    obtain ⟨_,x,hx,e⟩ := Finset.mem_filter.mp hl
    exact (Finset.mem_filter.mp hx).2 ⟨p,hp,e⟩)
  have hDirect (x : V) (hx : x ∈ X \ Xf) : ∃ p ∈ C, G.Adj p x := by
    by_contra h
    obtain ⟨hxX,hxF⟩ := Finset.mem_sdiff.mp hx
    exact hxF (Finset.mem_filter.mpr ⟨hxX,h⟩)
  have hHall (H : Finset V) (hn : H.Nonempty) (hH : H ⊆ X0)
      (hi : G.IsIndepSet (H : Set V)) :
      H.card < (L.filter (fun p => ∃ x ∈ H, G.Adj p x)).card := by
    refine hstrict H _ hn (hH.trans (hX0.trans (hXf.trans hX))) hi
      (fun v hv => (Finset.mem_filter.mp (hH hv)).2) ?_
    intro p
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hp,v,hv,e⟩
      exact ⟨hL hp,v,hv,e⟩
    · rintro ⟨hp,v,hv,e⟩
      exact ⟨Finset.mem_filter.mpr ⟨hp,v,hX0 (hH hv),e⟩,v,hv,e⟩
  obtain ⟨f,d,hf,hd,he,hb⟩ := parent_hall_depth_with_internal_roots
    G Xf X0 L hX0 m hinj hm' hHall
  have hAnch (v : V) (hv : v ∈ Xf) (hn : v ∉ X0) :
      ∃ a, G.Adj v a ∧ ∃ q ∈ radius4Q G r I ∪ radius4J G r I, G.Adj q a := by
    have hd : ¬ no v := fun h => hn (Finset.mem_filter.mpr ⟨hv,h⟩)
    dsimp [no] at hd
    push Not at hd
    obtain ⟨a,ha,ha₄,e⟩ := hd
    obtain ⟨q,eq,hq⟩ := exists_previous_layer G hG r a (by omega)
    have hq3 : G.dist r q = 3 := by omega
    have hqI : q ∉ I := fun h => hI h ha eq.ne eq
    have hqQ : q ∈ radius4Q G r I := by simp [radius4Q,hq3,hqI]
    exact ⟨a,e,q,Finset.mem_union_left _ hqQ,eq⟩
  let a (v : V) := if h : v ∈ Xf ∧ v ∉ X0 then Classical.choose (hAnch v h.1 h.2) else r
  have ha (v : V) (hv : v ∈ Xf) (hn : v ∉ X0) :
      G.Adj v (a v) ∧ ∃ q ∈ radius4Q G r I ∪ radius4J G r I, G.Adj q (a v) := by
    have hh : v ∈ Xf ∧ v ∉ X0 := ⟨hv,hn⟩
    simpa [a,hh] using Classical.choose_spec (hAnch v hv hn)
  refine conjecture180_witnesses_of_dist_le_four_of_mixed_root_forest
    G hG r hr I X Xf Y L C (Xf \ X0) hI hY hiY hcard hXf
    hL hC hCL hWn hDirect hCover ?_
    m f a d hinj hm' hf hd he (fun x hx _ hk => ha x hx (Finset.mem_sdiff.mp hk).2) ?_
  · intro p hp
    obtain ⟨_,v,hv,e⟩ := Finset.mem_filter.mp hp
    exact ⟨v,hXf hv,e.symm⟩
  · intro x hx hd' hk
    have hx0 : x ∈ X0 := by
      by_contra hn
      exact hk (Finset.mem_sdiff.mpr ⟨hx,hn⟩)
    obtain ⟨y,hy,hdy,e⟩ := hb x hx hd' hx0
    exact ⟨y,hX0 hy,hdy,e⟩

/-- An independent dominating set of unanchored holes in a normalized
instance always has a finite Hall matching. -/
theorem radius4_witnesses_of_independent_unanchored_domination
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I X : Finset V)
    (hI : G.IsIndepSet (I : Set V)) (hWn : (radius4W G r I).Nonempty)
    (hstrict : RadiusFourStrict G r I)
    (hX : X ⊆ radius4W G r I) (hiX : G.IsIndepSet (X : Set V))
    (hNo : ∀ x ∈ X, ∀ u ∈ I, G.dist r u = 4 → ¬ G.Adj x u)
    (hCover : ∀ w ∈ radius4W G r I, w ∈ X ∨ ∃ x ∈ X, G.Adj x w) :
    RadiusFourWitnesses G r I := by
  classical
  have hWeak (H : Finset V) (hH : H ⊆ X) :
      H.card ≤ ((radius4U G r I).filter (fun p => ∃ x ∈ H, G.Adj p x)).card := by
    by_cases hn : H.Nonempty
    · exact (hstrict H _ hn (hH.trans hX) (hiX.mono hH)
        (fun x hx => hNo x (hH hx)) (fun _ => Finset.mem_filter)).le
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
  obtain ⟨m,hi,hm⟩ := parent_matching_of_hall G X (radius4U G r I) hWeak
  exact radius4_witnesses_of_matched_dominating_holes G hG r hr I X X hI hWn hstrict
    hX hX hiX le_rfl hCover m hi hm

/-- In particular, any normalized instance with no anchored hard holes
satisfies the fixed-root estimate, for arbitrary hard-hole adjacency. -/
theorem radius4_witnesses_of_normalized_unanchored_holes
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I : Finset V)
    (hI : G.IsIndepSet (I : Set V)) (hWn : (radius4W G r I).Nonempty)
    (hstrict : RadiusFourStrict G r I)
    (hNo : ∀ x ∈ radius4W G r I, ∀ u ∈ I, G.dist r u = 4 → ¬ G.Adj x u) :
    RadiusFourWitnesses G r I := by
  classical
  let W := radius4W G r I
  let cand := W.powerset.filter (fun X : Finset V => G.IsIndepSet (X : Set V))
  have hc : cand.Nonempty :=
    ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by simp),by simp⟩⟩
  obtain ⟨X,hX,hmax⟩ := Finset.exists_max_image cand Finset.card hc
  obtain ⟨hxw,hix⟩ := Finset.mem_filter.mp hX
  have hXW := Finset.mem_powerset.mp hxw
  refine radius4_witnesses_of_independent_unanchored_domination G hG r hr I X hI hWn hstrict
    hXW hix (fun x hx => hNo x (hXW hx)) ?_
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

end WOWII180

#print axioms WOWII180.radius4_witnesses_of_mixed_hole_cover

#print axioms WOWII180.radius4_witnesses_of_independent_unanchored_domination
#print axioms WOWII180.radius4_witnesses_of_normalized_unanchored_holes
