/- SPDX-License-Identifier: MIT -/
import RadiusFourForest

namespace WOWII180
open SimpleGraph

/-- A matched depth-zero pivot can be anchored externally or by an edge to a
positive-depth pivot. The latter already attaches under either color choice,
so extending the repair set needs no extra vertex for an internal anchor. -/
theorem parent_mixed_root_forest_repair {V : Type*}
    [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : V) (I X L K : Finset V)
    (m f a : V → V) (d : V → ℕ)
    (hinj : Set.InjOn m (X : Set V))
    (hm : ∀ x ∈ X, m x ∈ L ∧ G.Adj (m x) x)
    (hf : ∀ p ∈ L, 0 < d p → f p ∈ L)
    (hd : ∀ p, 0 < d p → d (f p) + 1 = d p)
    (he : ∀ x ∈ X, 0 < d (m x) → G.Adj (f (m x)) x)
    (ha : ∀ x ∈ X, d (m x) = 0 → x ∈ K →
      G.Adj x (a x) ∧ ∃ q ∈ radius4Q G r I ∪ radius4J G r I, G.Adj q (a x))
    (hb : ∀ x ∈ X, d (m x) = 0 → x ∉ K →
      ∃ y ∈ X, 0 < d (m y) ∧ G.Adj x y) :
    ∃ P O F : Finset V, P ∪ O = L ∧ Disjoint P O ∧ X ⊆ F ∧
      F.card ≤ X.card + X.card ∧ P.card + F.card ≤ O.card + X.card ∧
      ∀ y : (F : Set V), ∃ x : (F : Set V),
        (G.induce (F : Set V)).Reachable y x ∧
          ∃ z ∈ radius4Q G r I ∪ radius4J G r I ∪ P, G.Adj z x.1 := by
  classical
  obtain ⟨P,O,hPO,hdis,hbudget,hside⟩ := parent_forest_orientation L f d hf hd
  let S := X.filter (fun x => m x ∈ O ∧ d (m x) = 0 ∧ x ∈ K)
  let F := X ∪ S.image a
  let Z := radius4Q G r I ∪ radius4J G r I ∪ P
  have hXF : X ⊆ F := Finset.subset_union_left
  have hS : S.card ≤ (O.filter (fun p => d p = 0)).card := by
    have hsub : S.image m ⊆ O.filter (fun p => d p = 0) := by
      intro p hp
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2.1,(Finset.mem_filter.mp hx).2.2.1⟩
    have hj : Set.InjOn m (S : Set V) := by
      intro x hx y hy hxy
      exact hinj (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy
    simpa only [Finset.card_image_of_injOn hj] using Finset.card_le_card hsub
  have hFcard : F.card ≤ X.card + S.card :=
    (Finset.card_union_le X _).trans (Nat.add_le_add_left Finset.card_image_le _)
  have hAnchor (x : V) (hx : x ∈ S) : a x ∈ F ∧ ∃ z ∈ Z, G.Adj z (a x) := by
    obtain ⟨hx,_,hz,hk⟩ := Finset.mem_filter.mp hx
    obtain ⟨q,hq,eq⟩ := (ha x hx hz hk).2
    refine ⟨Finset.mem_union_right X (Finset.mem_image.mpr ⟨x,
      Finset.mem_filter.mpr ⟨hx,by assumption,hz,hk⟩,rfl⟩),q,
      Finset.mem_union_left P hq,eq⟩
  have posAttach (y : V) (hy : y ∈ X) (hd' : 0 < d (m y)) :
      ∃ p ∈ P, G.Adj p y := by
    obtain ⟨hmL,hmE⟩ := hm y hy
    rcases Finset.mem_union.mp (show m y ∈ P ∪ O from hPO.symm ▸ hmL) with hp | ho
    · exact ⟨m y,hp,hmE⟩
    · have hfL := hf _ hmL hd'
      have hn : f (m y) ∉ O := fun h =>
        (Finset.disjoint_left.mp hdis) ((hside _ hmL hd').mpr h) ho
      have hp : f (m y) ∈ P :=
        (Finset.mem_union.mp (show f (m y) ∈ P ∪ O from hPO.symm ▸ hfL)).resolve_right hn
      exact ⟨f (m y),hp,he y hy hd'⟩
  have attach : ∀ y : (F : Set V), ∃ x : (F : Set V),
      (G.induce (F : Set V)).Reachable y x ∧ ∃ z ∈ Z, G.Adj z x.1 := by
    intro y
    rcases Finset.mem_union.mp y.2 with hy | ha'
    · obtain ⟨hmL, hmE⟩ := hm y.1 hy
      rcases Finset.mem_union.mp (show m y.1 ∈ P ∪ O from hPO.symm ▸ hmL) with hp | ho
      · exact ⟨y,Reachable.rfl,m y.1,Finset.mem_union_right _ hp,hmE⟩
      · by_cases hz : d (m y.1) = 0
        · by_cases hk : y.1 ∈ K
          · have hs : y.1 ∈ S := Finset.mem_filter.mpr ⟨hy,ho,hz,hk⟩
            obtain ⟨haf,haZ⟩ := hAnchor y.1 hs
            have e : (G.induce (F : Set V)).Adj y ⟨a y.1,haf⟩ := (ha y.1 hy hz hk).1
            exact ⟨⟨a y.1,haf⟩,e.reachable,haZ⟩
          · obtain ⟨v,hv,hdv,eyv⟩ := hb y.1 hy hz hk
            obtain ⟨p,hp,epv⟩ := posAttach v hv hdv
            let vv : (F : Set V) := ⟨v,hXF hv⟩
            have e : (G.induce (F : Set V)).Adj y vv := eyv
            exact ⟨vv,e.reachable,p,Finset.mem_union_right _ hp,epv⟩
        · obtain ⟨p,hp,e⟩ := posAttach y.1 hy (Nat.pos_of_ne_zero hz)
          exact ⟨y,Reachable.rfl,p,Finset.mem_union_right _ hp,e⟩
    · obtain ⟨x,hx,hxy⟩ := Finset.mem_image.mp ha'
      obtain ⟨_,hz⟩ := hAnchor x hx
      exact ⟨y,Reachable.rfl,by simpa only [hxy] using hz⟩
  have hScard : S.card ≤ X.card := Finset.card_le_card (Finset.filter_subset _ _)
  exact ⟨P,O,F,hPO,hdis,hXF,by omega,by omega,attach⟩

/-- Combine internally and externally anchored matched pivots with an
optional set of retained parents. Parents retained in advance can attach
the other pivots directly and also cover hard holes. -/
theorem conjecture180_witnesses_of_dist_le_four_of_mixed_root_forest
    {V : Type*} [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I X Xf Y L C K : Finset V)
    (hI : G.IsIndepSet (I : Set V))
    (hY : Y ⊆ radius4W G r I) (hiY : G.IsIndepSet (Y : Set V))
    (hcard : C.card + X.card ≤ Y.card) (hXf : Xf ⊆ X)
    (hL : L ⊆ radius4U G r I) (hC : C ⊆ radius4U G r I) (hCL : Disjoint C L)
    (hWn : (radius4W G r I).Nonempty)
    (hDirect : ∀ x ∈ X \ Xf, ∃ c ∈ C, G.Adj c x)
    (hCover : ∀ w ∈ radius4W G r I, w ∈ X ∨ ∃ v ∈ X ∪ C, G.Adj v w)
    (hParent : ∀ p ∈ L, ∃ x ∈ X, G.Adj x p)
    (m f a : V → V) (d : V → ℕ)
    (hinj : Set.InjOn m (Xf : Set V))
    (hm : ∀ x ∈ Xf, m x ∈ L ∧ G.Adj (m x) x)
    (hf : ∀ p ∈ L, 0 < d p → f p ∈ L)
    (hd : ∀ p, 0 < d p → d (f p) + 1 = d p)
    (he : ∀ x ∈ Xf, 0 < d (m x) → G.Adj (f (m x)) x)
    (ha : ∀ x ∈ Xf, d (m x) = 0 → x ∈ K →
      G.Adj x (a x) ∧ ∃ q ∈ radius4Q G r I ∪ radius4J G r I, G.Adj q (a x))
    (hb : ∀ x ∈ Xf, d (m x) = 0 → x ∉ K →
      ∃ y ∈ Xf, 0 < d (m y) ∧ G.Adj x y) :
    ∃ (B : Finset V) (T : SimpleGraph V) (_ : DecidableRel T.Adj),
      I.filter (fun v => Even (G.dist r v)) ⊆ B ∧
      (G.induce (B : Set V)).IsBipartite ∧ T ≤ G ∧ T.IsTree ∧
      1 + I.card + (Finset.univ.filter (fun v => Even (G.dist r v))).card ≤
        (Finset.univ.filter (fun v => T.degree v = 1)).card + B.card := by
  classical
  obtain ⟨P,O,F0,hPO,hdis,hXf0,hF0,hcost,attach0⟩ :=
    parent_mixed_root_forest_repair G r I Xf L K m f a d hinj hm hf hd he ha hb
  have hpL : P ⊆ L := fun _ h => hPO ▸ Finset.mem_union_left O h
  have hoL : O ⊆ L := fun _ h => hPO ▸ Finset.mem_union_right P h
  let F := F0 ∪ (X \ Xf)
  let PC := C ∪ P
  let Z := radius4Q G r I ∪ radius4J G r I ∪ PC
  have hXF : X ⊆ F := by
    intro x hx
    by_cases h : x ∈ Xf
    · exact Finset.mem_union_left _ (hXf0 h)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx,h⟩)
  let ι : G.induce (F0 : Set V) →g G.induce (F : Set V) :=
    ⟨fun x => ⟨x.1,Finset.mem_union_left _ x.2⟩,fun e => e⟩
  have attach : ∀ y : (F : Set V), ∃ x : (F : Set V),
      (G.induce (F : Set V)).Reachable y x ∧ ∃ z ∈ Z, G.Adj z x.1 := by
    intro y
    rcases Finset.mem_union.mp y.2 with hy | hy
    · have ey : ι ⟨y.1,hy⟩ = y := Subtype.ext rfl
      obtain ⟨x,hx,z,hz,e⟩ := attach0 ⟨y.1,hy⟩
      refine ⟨ι x,ey ▸ hx.map ι,z,?_,e⟩
      rcases Finset.mem_union.mp hz with hz | hz
      · exact Finset.mem_union_left PC hz
      · exact Finset.mem_union_right _ (Finset.mem_union_right C hz)
    · obtain ⟨c,hc,e⟩ := hDirect y.1 hy
      exact ⟨y,Reachable.rfl,c,Finset.mem_union_right _ (Finset.mem_union_left P hc),e⟩
  have hOU := hoL.trans hL
  have hp : PC ⊆ radius4U G r I \ O := by
    intro p hp
    rcases Finset.mem_union.mp hp with hc | hp
    · exact Finset.mem_sdiff.mpr ⟨hC hc,fun ho => (Finset.disjoint_left.mp hCL) hc (hoL ho)⟩
    · exact Finset.mem_sdiff.mpr ⟨hL (hpL hp),fun ho => (Finset.disjoint_left.mp hdis) hp ho⟩
  have ho : ∀ o ∈ O, ∃ x ∈ F, G.Adj x o := by
    intro o ho
    obtain ⟨x,hx,e⟩ := hParent o (hoL ho)
    exact ⟨x,hXF hx,e⟩
  have hw : ∀ w ∈ radius4W G r I, w ∈ F ∨ ∃ z ∈ Z ∪ F, G.Adj z w := by
    intro w hw
    rcases hCover w hw with h | ⟨x,hx,e⟩
    · exact Or.inl (hXF h)
    · rcases Finset.mem_union.mp hx with hx | hc
      · exact Or.inr ⟨x,Finset.mem_union_right _ (hXF hx),e⟩
      · exact Or.inr ⟨x,Finset.mem_union_left F
          (Finset.mem_union_right _ (Finset.mem_union_left P hc)),e⟩
  have hpc := Finset.card_union_le C P
  change PC.card ≤ C.card + P.card at hpc
  have hFc := Finset.card_union_le F0 (X \ Xf)
  change F.card ≤ F0.card + (X \ Xf).card at hFc
  have hparts := Finset.card_sdiff_add_card_eq_card hXf
  have hnet : PC.card + F.card ≤ Y.card + O.card := by omega
  by_cases hLive : r ∉ I → (radius4U G r I \ O).Nonempty
  · exact conjecture180_witnesses_of_dist_le_four_of_repair_or_root_mem G hG r hr I O PC F Y
      hI hOU hp ho hLive attach hw hY hiY hnet
  push Not at hLive
  obtain ⟨hri,hn⟩ := hLive
  have hUO : radius4U G r I ⊆ O := by
    intro u hu
    by_contra h
    have hx := Finset.mem_sdiff.mpr ⟨hu,h⟩
    simp [hn] at hx
  have heq := Finset.Subset.antisymm hOU hUO
  have hWcover : ∀ w ∈ radius4W G r I, ∃ p ∈ radius4U G r I, G.Adj p w :=
    fun w hw => (radius4W_has_parent G hG r I hI w hw).2.2
  by_cases hsmall : (radius4U G r I).card ≤ Y.card
  · obtain ⟨w,hw⟩ := hWn
    obtain ⟨p,hp,_⟩ := hWcover w hw
    exact conjecture180_witnesses_of_dist_le_four_of_parent_cover G hG r hr I
      (radius4U G r I) Y hI (Finset.Subset.refl _) ⟨p,hp⟩ hWcover hY hiY hsmall
  · have hPC0 : PC.card = 0 := by
      have he : PC = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
        intro u hu
        exact (Finset.mem_sdiff.mp (hp hu)).2 (hUO (Finset.mem_sdiff.mp (hp hu)).1))
      simp [he]
    have hstrict : PC.card + F.card < Y.card + O.card := by
      rw [← heq] at hsmall
      omega
    exact conjecture180_witnesses_of_dist_le_four_of_strict_repair G hG r hr I O PC F Y
      hI hri hOU hp ho attach hw hY hiY hstrict

end WOWII180

#print axioms WOWII180.parent_mixed_root_forest_repair

#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_mixed_root_forest
