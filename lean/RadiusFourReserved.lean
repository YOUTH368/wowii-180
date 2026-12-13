/- SPDX-License-Identifier: MIT -/
import RadiusFourHall

namespace WOWII180
open SimpleGraph

/-- Reserve some hard parents in advance and run a forest only on the
remaining pivot demands. The reserved parents can also cover hard holes. -/
theorem conjecture180_witnesses_of_dist_le_four_of_parent_forest_with_reserved_parents
    {V : Type*} [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I X Xf Y L C : Finset V)
    (hI : G.IsIndepSet (I : Set V))
    (hY : Y ⊆ radius4W G r I) (hiY : G.IsIndepSet (Y : Set V))
    (hcard : C.card + X.card ≤ Y.card)
    (hL : L ⊆ radius4U G r I)
    (hC : C ⊆ radius4U G r I) (hCn : C.Nonempty) (hCL : Disjoint C L)
    (hDirect : ∀ x ∈ X \ Xf, ∃ c ∈ C, G.Adj c x)
    (hCover : ∀ w ∈ radius4W G r I, w ∈ X ∨ ∃ v ∈ X ∪ C, G.Adj v w)
    (hParent : ∀ p ∈ L, ∃ x ∈ X, G.Adj x p)
    (m f a : V → V) (d : V → ℕ)
    (hinj : Set.InjOn m (Xf : Set V))
    (hm : ∀ x ∈ Xf, m x ∈ L ∧ G.Adj (m x) x)
    (hf : ∀ p ∈ L, 0 < d p → f p ∈ L)
    (hd : ∀ p, 0 < d p → d (f p) + 1 = d p)
    (he : ∀ x ∈ Xf, 0 < d (m x) → G.Adj (f (m x)) x)
    (ha : ∀ x ∈ Xf, d (m x) = 0 →
      G.Adj x (a x) ∧ ∃ q ∈ radius4Q G r I ∪ radius4J G r I, G.Adj q (a x)) :
    ∃ (B : Finset V) (T : SimpleGraph V) (_ : DecidableRel T.Adj),
      I.filter (fun v => Even (G.dist r v)) ⊆ B ∧
      (G.induce (B : Set V)).IsBipartite ∧ T ≤ G ∧ T.IsTree ∧
      1 + I.card + (Finset.univ.filter (fun v => Even (G.dist r v))).card ≤
        (Finset.univ.filter (fun v => T.degree v = 1)).card + B.card := by
  classical
  obtain ⟨P,O,hPO,hdis,hbudget,hside⟩ := parent_forest_orientation L f d hf hd
  have hpL : P ⊆ L := fun _ h => hPO ▸ Finset.mem_union_left O h
  have hoL : O ⊆ L := fun _ h => hPO ▸ Finset.mem_union_right P h
  let S := Xf.filter (fun x => m x ∈ O ∧ d (m x) = 0)
  let F := X ∪ S.image a
  let PC := C ∪ P
  let Z := radius4Q G r I ∪ radius4J G r I ∪ PC
  have hXF : X ⊆ F := Finset.subset_union_left
  have hS : S.card ≤ (O.filter (fun p => d p = 0)).card := by
    have hsub : S.image m ⊆ O.filter (fun p => d p = 0) := by
      intro p hp
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_filter.mpr (Finset.mem_filter.mp hx).2
    have hj : Set.InjOn m (S : Set V) := by
      intro x hx y hy hxy
      exact hinj (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy
    simpa only [Finset.card_image_of_injOn hj] using Finset.card_le_card hsub
  have hFcard : F.card ≤ X.card + S.card :=
    (Finset.card_union_le X _).trans (Nat.add_le_add_left Finset.card_image_le _)
  have hAnchor (x : V) (hx : x ∈ S) : a x ∈ F ∧ ∃ z ∈ Z, G.Adj z (a x) := by
    obtain ⟨hx,_,hz⟩ := Finset.mem_filter.mp hx
    obtain ⟨q,hq,eq⟩ := (ha x hx hz).2
    refine ⟨Finset.mem_union_right X (Finset.mem_image.mpr ⟨x,
      Finset.mem_filter.mpr ⟨hx,by assumption,hz⟩,rfl⟩),q,
      Finset.mem_union_left PC hq,eq⟩
  have attach : ∀ y : (F : Set V), ∃ x : (F : Set V),
      (G.induce (F : Set V)).Reachable y x ∧ ∃ z ∈ Z, G.Adj z x.1 := by
    intro y
    rcases Finset.mem_union.mp y.2 with hy | ha'
    · by_cases hfin : y.1 ∈ Xf
      · obtain ⟨hmL,hmE⟩ := hm y.1 hfin
        rcases Finset.mem_union.mp (show m y.1 ∈ P ∪ O from hPO.symm ▸ hmL) with hp | ho
        · exact ⟨y,SimpleGraph.Reachable.rfl,m y.1,Finset.mem_union_right _ (Finset.mem_union_right C hp),hmE⟩
        · by_cases hz : d (m y.1) = 0
          · have hs : y.1 ∈ S := Finset.mem_filter.mpr ⟨hfin,ho,hz⟩
            obtain ⟨haf,haZ⟩ := hAnchor y.1 hs
            have e : (G.induce (F : Set V)).Adj y ⟨a y.1,haf⟩ := (ha y.1 hfin hz).1
            exact ⟨⟨a y.1,haf⟩,e.reachable,haZ⟩
          · have hd' : 0 < d (m y.1) := Nat.pos_of_ne_zero hz
            have hfL := hf _ hmL hd'
            have hno : f (m y.1) ∉ O := fun h =>
              (Finset.disjoint_left.mp hdis) ((hside _ hmL hd').mpr h) ho
            have hp : f (m y.1) ∈ P :=
              (Finset.mem_union.mp (show f (m y.1) ∈ P ∪ O from hPO.symm ▸ hfL)).resolve_right hno
            exact ⟨y,SimpleGraph.Reachable.rfl,_,Finset.mem_union_right _ (Finset.mem_union_right C hp),he y.1 hfin hd'⟩
      · obtain ⟨c,hc,e⟩ := hDirect y.1 (Finset.mem_sdiff.mpr ⟨hy,hfin⟩)
        exact ⟨y,Reachable.rfl,c,Finset.mem_union_right _ (Finset.mem_union_left P hc),e⟩
    · obtain ⟨x,hx,hxy⟩ := Finset.mem_image.mp ha'
      obtain ⟨_,hz⟩ := hAnchor x hx
      exact ⟨y,SimpleGraph.Reachable.rfl,by simpa only [hxy] using hz⟩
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
  have hnet : PC.card + F.card ≤ Y.card + O.card := by omega
  have hLive : r ∉ I → (radius4U G r I \ O).Nonempty := by
    intro _
    obtain ⟨c,hc⟩ := hCn
    exact ⟨c,hp (Finset.mem_union_left P hc)⟩
  exact conjecture180_witnesses_of_dist_le_four_of_repair_or_root_mem G hG r hr I O PC F Y
    hI hOU hp ho hLive attach hw hY hiY hnet

/-- Hall conditions need only hold on pivots not handled by the reserved parents. -/
theorem conjecture180_witnesses_of_dist_le_four_of_parent_hall_with_reserved_parents
    {V : Type*} [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I X Xf X0 Y L C : Finset V)
    (hI : G.IsIndepSet (I : Set V))
    (hY : Y ⊆ radius4W G r I) (hiY : G.IsIndepSet (Y : Set V))
    (hcard : C.card + X.card ≤ Y.card) (hX0 : X0 ⊆ Xf)
    (hL : L ⊆ radius4U G r I)
    (hC : C ⊆ radius4U G r I) (hCn : C.Nonempty) (hCL : Disjoint C L)
    (hDirect : ∀ x ∈ X \ Xf, ∃ c ∈ C, G.Adj c x)
    (hCover : ∀ w ∈ radius4W G r I, w ∈ X ∨ ∃ v ∈ X ∪ C, G.Adj v w)
    (hParent : ∀ p ∈ L, ∃ x ∈ X, G.Adj x p)
    (a : V → V)
    (hWeak : ∀ H : Finset V, H ⊆ Xf →
      H.card ≤ (L.filter (fun p => ∃ x ∈ H, G.Adj p x)).card)
    (ha : ∀ x ∈ Xf, x ∉ X0 →
      G.Adj x (a x) ∧ ∃ q ∈ radius4Q G r I ∪ radius4J G r I, G.Adj q (a x))
    (hHall : ∀ H : Finset V, H.Nonempty → H ⊆ X0 →
      H.card < (L.filter (fun p => ∃ x ∈ H, G.Adj p x)).card) :
    ∃ (B : Finset V) (T : SimpleGraph V) (_ : DecidableRel T.Adj),
      I.filter (fun v => Even (G.dist r v)) ⊆ B ∧
      (G.induce (B : Set V)).IsBipartite ∧ T ≤ G ∧ T.IsTree ∧
      1 + I.card + (Finset.univ.filter (fun v => Even (G.dist r v))).card ≤
        (Finset.univ.filter (fun v => T.degree v = 1)).card + B.card := by
  obtain ⟨m,hinj,hm⟩ := parent_matching_of_hall G Xf L hWeak
  obtain ⟨f,d,hf,hd,he,hzero⟩ := parent_hall_depth G Xf X0 L hX0 m hinj hm hHall
  exact conjecture180_witnesses_of_dist_le_four_of_parent_forest_with_reserved_parents
    G hG r hr I X Xf Y L C hI hY hiY hcard hL hC hCn hCL hDirect hCover hParent
    m f a d hinj hm hf hd he (fun x hx h => ha x hx (hzero x hx h))


/-- A maximum Hall-deficiency set identifies the neighbors to reserve.
The untouched indices satisfy ordinary Hall after those labels are removed. -/
theorem exists_hall_reservation {K V : Type*} [DecidableEq K] [DecidableEq V]
    (cs : Finset K) (N : K → Finset V) :
    ∃ S : Finset K, S ⊆ cs ∧ (S.biUnion N).card + (cs \ S).card ≤ cs.card ∧
      ∀ T : Finset K, T ⊆ cs \ S →
        T.card ≤ ((T.biUnion N) \ (S.biUnion N)).card := by
  classical
  let score (S : Finset K) : ℤ := (S.card : ℤ) - (S.biUnion N).card
  have hp : cs.powerset.Nonempty :=
    ⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  obtain ⟨S,hS,hmax⟩ := Finset.exists_max_image cs.powerset score hp
  have hS' := Finset.mem_powerset.mp hS
  have hz := hmax ∅ (Finset.mem_powerset.mpr (Finset.empty_subset cs))
  simp [score] at hz
  have hcs := Finset.card_sdiff_add_card_eq_card hS'
  refine ⟨S,hS',by omega,?_⟩
  intro T hT
  have hd : Disjoint S T := Finset.disjoint_left.mpr (by
    intro j hj ht
    exact (Finset.mem_sdiff.mp (hT ht)).2 hj)
  have hc : (S ∪ T).card = S.card + T.card := Finset.card_union_of_disjoint hd
  have hst : S ∪ T ⊆ cs := Finset.union_subset hS' (hT.trans Finset.sdiff_subset)
  have hN : (S ∪ T).biUnion N = (S.biUnion N) ∪ (T.biUnion N) := by
    ext v
    simp only [Finset.mem_biUnion,Finset.mem_union]
    aesop
  have hNs : S.biUnion N ⊆ (S.biUnion N) ∪ (T.biUnion N) := Finset.subset_union_left
  have hNu := Finset.card_sdiff_add_card_eq_card hNs
  have hsimp : ((S.biUnion N) ∪ (T.biUnion N)) \ (S.biUnion N) =
      (T.biUnion N) \ (S.biUnion N) := by
    ext v
    simp only [Finset.mem_sdiff,Finset.mem_union]
    tauto
  rw [hsimp] at hNu
  have h := hmax (S ∪ T) (Finset.mem_powerset.mpr hst)
  change ((S ∪ T).card : ℤ) - ((S ∪ T).biUnion N).card ≤
    (S.card : ℤ) - (S.biUnion N).card at h
  rw [hc,hN] at h
  omega

end WOWII180

#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_parent_forest_with_reserved_parents

#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_parent_hall_with_reserved_parents

#print axioms WOWII180.exists_hall_reservation
