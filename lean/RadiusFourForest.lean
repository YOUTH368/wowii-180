/-
SPDX-License-Identifier: MIT
Finite budget accounting for the rooted parent-forest repair.
-/
import RadiusFourReduction

namespace WOWII180

/-- For one bipartite tree, keep the root side if it is no larger.
Otherwise one unit of slack pays for an external anchor at the root. -/
theorem parent_forest_side_exists {V : Type*} [DecidableEq V]
    (A B : Finset V) (r : V) (hr : r ∈ A) :
    ∃ (P O : Finset V), ((P = A ∧ O = B) ∨ (P = B ∧ O = A)) ∧
      P.card + (if r ∈ P then 0 else 1) ≤ O.card := by
  classical
  by_cases h : A.card ≤ B.card
  · exact ⟨A,B,Or.inl ⟨rfl,rfl⟩,by simpa [hr] using h⟩
  · refine ⟨B,A,Or.inr ⟨rfl,rfl⟩,?_⟩
    split <;> omega

/-- Sum local forest budgets to bound the union of retained parents and
the distinct anchors. The omitted parent sets must be disjoint, so no
saved predecessor is counted twice. -/
theorem parent_forest_aggregate {C V : Type*} [DecidableEq V]
    (cs : Finset C) (P O F : C → Finset V)
    (hO : (cs : Set C).PairwiseDisjoint O)
    (hc : ∀ j ∈ cs, (P j).card + (F j).card ≤ (O j).card) :
    (cs.biUnion P).card + (cs.biUnion F).card ≤ (cs.biUnion O).card := by
  classical
  have hp := Finset.card_biUnion_le (s := cs) (t := P)
  have hf := Finset.card_biUnion_le (s := cs) (t := F)
  rw [Finset.card_biUnion hO]
  exact (Nat.add_le_add hp hf).trans (by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hc)

/-- A descending parent map can be grouped by its terminal root, with
opposite colors along the selected edges, without building a graph object. -/
theorem parent_forest_depth_partition {V : Type*}
    (f : V → V) (d : V → ℕ)
    (hstep : ∀ v, 0 < d v → d (f v) + 1 = d v) :
    ∃ root : V → V, (∀ v, d (root v) = 0) ∧ (∀ v, d v = 0 → root v = v) ∧
      ∀ v, 0 < d v → root (f v) = root v ∧ (Even (d (f v)) ↔ ¬ Even (d v)) := by
  let root := fun v => f^[d v] v
  have hsame (v : V) (h : 0 < d v) : root (f v) = root v := by
    change f^[d (f v)] (f v) = f^[d v] v
    rw [← hstep v h, Function.iterate_succ_apply]
  have hzero (v : V) (h : d v = 0) : root v = v := by simp [root,h]
  have halt (n : ℕ) : ∀ v, d v = n → d (root v) = 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v hv
      by_cases h : d v = 0
      · rwa [hzero v h]
      have hp : 0 < d v := by omega
      have hs := hstep v hp
      rw [← hsame v hp]
      exact ih (d (f v)) (by omega) (f v) rfl
  refine ⟨root,fun v => halt (d v) v rfl,hzero,?_⟩
  intro v hv
  refine ⟨hsame v hv,?_⟩
  rw [← hstep v hv]
  simp [Nat.even_add_one]

/-- Orient all parent trees independently. The retained and omitted
sets partition the parent labels; the omitted roots are counted as
possible external anchors. -/
theorem parent_forest_orientation {V : Type*} [DecidableEq V]
    (L : Finset V) (f : V → V) (d : V → ℕ)
    (hL : ∀ v ∈ L, 0 < d v → f v ∈ L)
    (hstep : ∀ v, 0 < d v → d (f v) + 1 = d v) :
    ∃ P O : Finset V, P ∪ O = L ∧ Disjoint P O ∧
      P.card + (O.filter (fun v => d v = 0)).card ≤ O.card ∧
      ∀ v ∈ L, 0 < d v → (v ∈ P ↔ f v ∈ O) := by
  classical
  obtain ⟨root, hzero, hfix, hs⟩ := parent_forest_depth_partition f d hstep
  have hroot (n : ℕ) : ∀ v ∈ L, d v = n → root v ∈ L := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v hv he
      by_cases hz : d v = 0
      · simpa only [hfix v hz] using hv
      have hp : 0 < d v := by omega
      rw [← (hs v hp).1]
      have hlt := hstep v hp
      exact ih _ (by omega) (f v) (hL v hv hp) rfl
  let J := L.filter (fun v => d v = 0)
  let A := fun j => L.filter (fun v => root v = j ∧ Even (d v))
  let B := fun j => L.filter (fun v => root v = j ∧ ¬ Even (d v))
  let p := fun j => if (A j).card ≤ (B j).card then A j else B j
  let o := fun j => if (A j).card ≤ (B j).card then B j else A j
  let P := J.biUnion p
  let O := J.biUnion o
  have hp (v : V) : v ∈ P ↔
      v ∈ L ∧ (Even (d v) ↔ (A (root v)).card ≤ (B (root v)).card) := by
    have hJ : v ∈ L → root v ∈ J := fun hv => Finset.mem_filter.mpr ⟨hroot _ v hv rfl,hzero v⟩
    simp only [P,Finset.mem_biUnion,p]
    constructor
    · rintro ⟨j,_,hj⟩
      split at hj <;> simp only [A,B,Finset.mem_filter] at hj
      · exact ⟨hj.1,iff_of_true hj.2.2 (hj.2.1.symm ▸ (by assumption))⟩
      · exact ⟨hj.1,iff_of_false hj.2.2 (hj.2.1.symm ▸ (by assumption))⟩
    · rintro ⟨hv,he⟩
      refine ⟨root v,hJ hv,?_⟩
      split
      · rename_i hj
        exact Finset.mem_filter.mpr ⟨hv,rfl,he.mpr hj⟩
      · rename_i hj
        exact Finset.mem_filter.mpr ⟨hv,rfl,fun h => hj (he.mp h)⟩
  have ho (v : V) : v ∈ O ↔
      v ∈ L ∧ ¬ (Even (d v) ↔ (A (root v)).card ≤ (B (root v)).card) := by
    have hJ : v ∈ L → root v ∈ J := fun hv => Finset.mem_filter.mpr ⟨hroot _ v hv rfl,hzero v⟩
    simp only [O,Finset.mem_biUnion,o]
    constructor
    · rintro ⟨j,_,hj⟩
      split at hj <;> simp only [A,B,Finset.mem_filter] at hj
      · have h : (A (root v)).card ≤ (B (root v)).card := hj.2.1.symm ▸ (by assumption)
        exact ⟨hj.1,fun he => hj.2.2 (he.mpr h)⟩
      · have h : ¬ (A (root v)).card ≤ (B (root v)).card := hj.2.1.symm ▸ (by assumption)
        exact ⟨hj.1,fun he => h (he.mp hj.2.2)⟩
    · rintro ⟨hv,he⟩
      refine ⟨root v,hJ hv,?_⟩
      split
      · rename_i hj
        exact Finset.mem_filter.mpr ⟨hv,rfl,fun h => he (iff_of_true h hj)⟩
      · rename_i hj
        exact Finset.mem_filter.mpr ⟨hv,rfl,by by_contra! h; exact he (iff_of_false h hj)⟩
  have hD : (J : Set V).PairwiseDisjoint o := by
    intro j _ k _ hne
    apply Finset.disjoint_left.mpr
    intro v hv hw
    have get (s : V) (h : v ∈ o s) : root v = s := by
      dsimp [o] at h
      split at h <;> simp only [A,B,Finset.mem_filter] at h <;> exact h.2.1
    exact hne ((get j hv).symm.trans (get k hw))
  let F := fun j => (o j).filter (fun v => d v = 0)
  have hcount : ∀ j ∈ J, (p j).card + (F j).card ≤ (o j).card := by
    intro j _
    have hBnone : (B j).filter (fun v => d v = 0) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v hv
      obtain ⟨hB,hzv⟩ := Finset.mem_filter.mp hv
      exact (Finset.mem_filter.mp hB).2.2 (by simp [hzv])
    have hAone : ((A j).filter (fun v => d v = 0)).card ≤ 1 := by
      have hsub : (A j).filter (fun v => d v = 0) ⊆ {j} := by
        intro v hv
        obtain ⟨hA,hzv⟩ := Finset.mem_filter.mp hv
        exact Finset.mem_singleton.mpr ((hfix v hzv).symm.trans (Finset.mem_filter.mp hA).2.1)
      simpa using Finset.card_le_card hsub
    by_cases hh : (A j).card ≤ (B j).card
    · simp [p,o,F,hh,hBnone]
    · simp only [p,o,F,if_neg hh]
      omega
  have hFold : J.biUnion F = O.filter (fun v => d v = 0) := by
    ext v
    simp only [F,O,Finset.mem_filter,Finset.mem_biUnion]
    constructor
    · rintro ⟨j,hj,ho,he⟩
      exact ⟨⟨j,hj,ho⟩,he⟩
    · rintro ⟨⟨j,hj,ho⟩,he⟩
      exact ⟨j,hj,ho,he⟩
  have hbudget := parent_forest_aggregate J p o F hD hcount
  rw [hFold] at hbudget
  refine ⟨P,O,?_,?_,hbudget,?_⟩
  · ext v
    simp only [Finset.mem_union,hp,ho]
    tauto
  · apply Finset.disjoint_left.mpr
    intro v hv hw
    exact ((ho v).mp hw).2 ((hp v).mp hv).2
  · intro v hv h
    obtain ⟨he,hh⟩ := hs v h
    rw [hp,ho,he,hh]
    have hv' := hL v hv h
    tauto



/-- A strict repair saving pays for the final unit without a live demand
when the root is outside the independent set. -/
theorem conjecture180_witnesses_of_dist_le_four_of_strict_repair
    {V : Type*} [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I O P F Y : Finset V)
    (hI : G.IsIndepSet (I : Set V)) (hri : r ∉ I)
    (hOU : O ⊆ radius4U G r I)
    (hP : P ⊆ radius4U G r I \ O)
    (hO : ∀ u ∈ O, ∃ f ∈ F, G.Adj f u)
    (hF : ∀ y : (F : Set V), ∃ x : (F : Set V),
      (G.induce (F : Set V)).Reachable y x ∧
        ∃ z ∈ radius4Q G r I ∪ radius4J G r I ∪ P, G.Adj z x.1)
    (hW : ∀ w ∈ radius4W G r I, w ∈ F ∨
        ∃ z ∈ radius4Q G r I ∪ radius4J G r I ∪ P ∪ F, G.Adj z w)
    (hY : Y ⊆ radius4W G r I) (hiY : G.IsIndepSet (Y : Set V))
    (hnet : P.card + F.card < Y.card + O.card) :
    ∃ (B : Finset V) (T : SimpleGraph V) (_ : DecidableRel T.Adj),
      I.filter (fun v => Even (G.dist r v)) ⊆ B ∧
      (G.induce (B : Set V)).IsBipartite ∧ T ≤ G ∧ T.IsTree ∧
      1 + I.card + (Finset.univ.filter (fun v => Even (G.dist r v))).card ≤
        (Finset.univ.filter (fun v => T.degree v = 1)).card + B.card := by
  classical
  let Q := radius4Q G r I
  let U := radius4U G r I \ O
  obtain ⟨R,hRQ,hiR,hR⟩ := exists_independent_component_representatives G Q
  have hDemand (v : V) (hv : v ∈ R ∪ U) : G.dist r v = 3 := by
    rcases Finset.mem_union.mp hv with h | h
    · have hm : G.dist r v = 3 ∧ v ∉ I := by simpa [Q,radius4Q] using hRQ h
      exact hm.1
    · have hm : v ∈ I ∧ G.dist r v = 3 ∧ ¬ ∃ q ∈ Q, G.Adj v q := by
        simpa only [radius4U,Q,Finset.mem_filter] using (Finset.mem_sdiff.mp h).1
      exact hm.2.1
  obtain ⟨T,hTle,hTd,hTcov⟩ := exists_predecessor_cover G hG r _ hDemand
  have hTcard := hTle.trans (Finset.card_union_le R U)
  obtain ⟨D,hD,hcost⟩ := radius_four_standard_budget G hG r hr I O P R T F
    hP hO hR hTd hTcov hF hW 1 (Or.inl rfl)
  have his : G.IsIndepSet (({r} : Finset V) : Set V) := by
    intro v hv w hw hne
    exact (hne ((Finset.mem_singleton.mp hv).trans (Finset.mem_singleton.mp hw).symm)).elim
  obtain ⟨B,hBI,hB,hBcard⟩ := radius4_bipartite_of_low_extension G hG r
    I R Y {r} hI hRQ hiR hY hiY his
    (by intro v hv; obtain rfl := Finset.mem_singleton.mp hv; exact ⟨hri,by simp⟩)
    (by intro v hv _ _ hd; obtain rfl := Finset.mem_singleton.mp hv; simp at hd)
  have hu := Finset.card_sdiff_add_card_eq_card hOU
  have hju := radius4J_add_radius4U_card G r I
  change T.card ≤ R.card + (radius4U G r I \ O).card at hTcard
  simp only [Finset.card_singleton] at hBcard
  exact radius_four_witnesses_of_budget G hG r I hI D B (R.card + Y.card)
    hD hB ((Finset.filter_subset _ _).trans hBI) (by omega) (by omega)

/-- Mixed predecessor forests give a pinned radius-four certificate when
their pivots dominate a nonempty set of hard holes.
Matched labels of positive depth use their forest successor as an alternative;
those of depth zero have an external anchor. -/
theorem conjecture180_witnesses_of_dist_le_four_of_parent_forest
    {V : Type*} [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I X Y L : Finset V)
    (hI : G.IsIndepSet (I : Set V))
    (hY : Y ⊆ radius4W G r I) (hiY : G.IsIndepSet (Y : Set V))
    (hcard : X.card ≤ Y.card)
    (hL : L ⊆ radius4U G r I)
    (hWn : (radius4W G r I).Nonempty)
    (hCover : ∀ w ∈ radius4W G r I, w ∈ X ∨ ∃ x ∈ X, G.Adj x w)
    (hParent : ∀ p ∈ L, ∃ x ∈ X, G.Adj x p)
    (m f a : V → V) (d : V → ℕ)
    (hinj : Set.InjOn m (X : Set V))
    (hm : ∀ x ∈ X, m x ∈ L ∧ G.Adj (m x) x)
    (hf : ∀ p ∈ L, 0 < d p → f p ∈ L)
    (hd : ∀ p, 0 < d p → d (f p) + 1 = d p)
    (he : ∀ x ∈ X, 0 < d (m x) → G.Adj (f (m x)) x)
    (ha : ∀ x ∈ X, d (m x) = 0 →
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
  let S := X.filter (fun x => m x ∈ O ∧ d (m x) = 0)
  let F := X ∪ S.image a
  let Z := radius4Q G r I ∪ radius4J G r I ∪ P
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
      Finset.mem_union_left P hq,eq⟩
  have attach : ∀ y : (F : Set V), ∃ x : (F : Set V),
      (G.induce (F : Set V)).Reachable y x ∧ ∃ z ∈ Z, G.Adj z x.1 := by
    intro y
    rcases Finset.mem_union.mp y.2 with hy | ha'
    · obtain ⟨hmL,hmE⟩ := hm y.1 hy
      rcases Finset.mem_union.mp (show m y.1 ∈ P ∪ O from hPO.symm ▸ hmL) with hp | ho
      · exact ⟨y,SimpleGraph.Reachable.rfl,m y.1,Finset.mem_union_right _ hp,hmE⟩
      · by_cases hz : d (m y.1) = 0
        · have hs : y.1 ∈ S := Finset.mem_filter.mpr ⟨hy,ho,hz⟩
          obtain ⟨haf,haZ⟩ := hAnchor y.1 hs
          have e : (G.induce (F : Set V)).Adj y ⟨a y.1,haf⟩ := (ha y.1 hy hz).1
          exact ⟨⟨a y.1,haf⟩,e.reachable,haZ⟩
        · have hd' : 0 < d (m y.1) := Nat.pos_of_ne_zero hz
          have hfL := hf _ hmL hd'
          have hno : f (m y.1) ∉ O := fun h =>
            (Finset.disjoint_left.mp hdis) ((hside _ hmL hd').mpr h) ho
          have hp : f (m y.1) ∈ P :=
            (Finset.mem_union.mp (show f (m y.1) ∈ P ∪ O from hPO.symm ▸ hfL)).resolve_right hno
          exact ⟨y,SimpleGraph.Reachable.rfl,_,Finset.mem_union_right _ hp,he y.1 hy hd'⟩
    · obtain ⟨x,hx,hxy⟩ := Finset.mem_image.mp ha'
      obtain ⟨_,hz⟩ := hAnchor x hx
      exact ⟨y,SimpleGraph.Reachable.rfl,by simpa only [hxy] using hz⟩
  have hOU := hoL.trans hL
  have hp : P ⊆ radius4U G r I \ O := by
    intro p hp
    exact Finset.mem_sdiff.mpr ⟨hL (hpL hp),fun ho => (Finset.disjoint_left.mp hdis) hp ho⟩
  have ho : ∀ o ∈ O, ∃ x ∈ F, G.Adj x o := by
    intro o ho
    obtain ⟨x,hx,e⟩ := hParent o (hoL ho)
    exact ⟨x,hXF hx,e⟩
  have hw : ∀ w ∈ radius4W G r I, w ∈ F ∨ ∃ z ∈ Z ∪ F, G.Adj z w := by
    intro w hw
    rcases hCover w hw with h | ⟨x,hx,e⟩
    · exact Or.inl (hXF h)
    · exact Or.inr ⟨x,Finset.mem_union_right _ (hXF hx),e⟩
  have hnet : P.card + F.card ≤ Y.card + O.card := by omega
  by_cases hlive : r ∉ I → (radius4U G r I \ O).Nonempty
  · exact conjecture180_witnesses_of_dist_le_four_of_repair_or_root_mem G hG r hr I O P F Y
      hI hOU hp ho hlive attach hw hY hiY hnet
  push Not at hlive
  obtain ⟨hri,hn⟩ := hlive
  have hUO : radius4U G r I ⊆ O := by
    intro u hu
    by_contra h
    have hx : u ∈ radius4U G r I \ O := Finset.mem_sdiff.mpr ⟨hu,h⟩
    simp [hn] at hx
  have heq := Finset.Subset.antisymm hOU hUO
  have hWcover : ∀ w ∈ radius4W G r I, ∃ p ∈ radius4U G r I, G.Adj p w := by
    intro w hw
    have h := radius4W_has_parent G hG r I hI w hw
    exact h.2.2
  by_cases hsmall : (radius4U G r I).card ≤ Y.card
  · obtain ⟨w,hw⟩ := hWn
    obtain ⟨p,hp,_⟩ := hWcover w hw
    exact conjecture180_witnesses_of_dist_le_four_of_parent_cover G hG r hr I
      (radius4U G r I) Y hI (Finset.Subset.refl _) ⟨p,hp⟩ hWcover hY hiY hsmall
  · have hP0 : P.card = 0 := by
      have hp0 : P = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p h
        obtain ⟨hu,hn⟩ := Finset.mem_sdiff.mp (hp h)
        exact hn (hUO hu)
      simp [hp0]
    have hScard : S.card ≤ X.card := Finset.card_le_card (Finset.filter_subset _ _)
    have hstrict : P.card + F.card < Y.card + O.card := by
      rw [← heq] at hsmall
      omega
    exact conjecture180_witnesses_of_dist_le_four_of_strict_repair G hG r hr I O P F Y
      hI hri hOU hp ho attach hw hY hiY hstrict

end WOWII180

#print axioms WOWII180.parent_forest_side_exists
#print axioms WOWII180.parent_forest_aggregate
#print axioms WOWII180.parent_forest_depth_partition

#print axioms WOWII180.parent_forest_orientation

#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_parent_forest

#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_strict_repair
