/- SPDX-License-Identifier: MIT -/
import RadiusFourCliqueParts
set_option maxHeartbeats 1600000
namespace WOWII180
open SimpleGraph
variable {V : Type*}

/-- A maximal signed Hall deficiency gives independent remaining labels
and disjoint matchings covering precisely the two complementary sides. -/
theorem bipartite_independent_transversal_matching [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hAB : Disjoint A B) (hiA : G.IsIndepSet (A : Set V))
    (hiB : G.IsIndepSet (B : Set V)) :
    ∃ Y : Finset V, Y ⊆ A ∪ B ∧ G.IsIndepSet (Y : Set V) ∧
      ∃ m : V → V, Set.InjOn m (((A ∪ B) \ Y : Finset V) : Set V) ∧
      ∀ x ∈ (A ∪ B) \ Y, m x ∈ Y ∧ G.Adj x (m x) := by
  classical
  let N (S : Finset V) := B.filter (fun v => ∃ x ∈ S, G.Adj x v)
  let deficit (S : Finset V) : ℤ := (S.card : ℤ) - (N S).card
  obtain ⟨S,hSA,hmax⟩ := Finset.exists_max_image A.powerset deficit
    (show A.powerset.Nonempty from ⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset _)⟩)
  have hs : S ⊆ A := Finset.mem_powerset.mp hSA
  let C := N S
  have hc : C ⊆ B := Finset.filter_subset _ _
  let L := A \ S
  let R := B \ C
  let Y := S ∪ R
  let nf (x : V) := R.filter (G.Adj x)
  let ng (p : V) := S.filter (fun x => G.Adj x p)
  have hForward (T : Finset V) (ht : T ⊆ L) : T.card ≤ (T.biUnion nf).card := by
    have hST : S ∪ T ⊆ A := Finset.union_subset hs (ht.trans Finset.sdiff_subset)
    have dis : Disjoint S T := Finset.disjoint_left.mpr (fun _ hS hT => (Finset.mem_sdiff.mp (ht hT)).2 hS)
    have he : N (S ∪ T) = C ∪ N T := by
      ext p
      simp only [N,C,Finset.mem_filter,Finset.mem_union]
      constructor
      · rintro ⟨hp,x,hx,e⟩
        exact hx.elim (fun h => Or.inl ⟨hp,x,h,e⟩) (fun h => Or.inr ⟨hp,x,h,e⟩)
      · rintro (⟨hp,x,hx,e⟩ | ⟨hp,x,hx,e⟩)
        · exact ⟨hp,x,Or.inl hx,e⟩
        · exact ⟨hp,x,Or.inr hx,e⟩
    have hf : T.biUnion nf = (C ∪ N T) \ C := by
      ext p
      simp only [Finset.mem_biUnion,nf,N,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_union,R]
      constructor
      · rintro ⟨x,hx,⟨hp,hpc⟩,e⟩
        exact ⟨Or.inr ⟨hp,x,hx,e⟩,hpc⟩
      · rintro ⟨h,hpc⟩
        obtain ⟨hp,x,hx,e⟩ := h.resolve_left hpc
        exact ⟨x,hx,⟨hp,hpc⟩,e⟩
    have hm := hmax (S ∪ T) (Finset.mem_powerset.mpr hST)
    change ((S ∪ T).card : ℤ) - (N (S ∪ T)).card ≤ (S.card : ℤ) - C.card at hm
    rw [Finset.card_union_of_disjoint dis,he] at hm
    have hb := Finset.card_sdiff_add_card_eq_card (show C ⊆ C ∪ N T from Finset.subset_union_left)
    rw [hf]
    omega
  have hBack (T : Finset V) (ht : T ⊆ C) : T.card ≤ (T.biUnion ng).card := by
    let F := T.biUnion ng
    have hfs : F ⊆ S := by
      intro x hx
      obtain ⟨p,_,h⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_filter.mp h).1
    have hN : N (S \ F) ⊆ C \ T := by
      intro p hp
      obtain ⟨hpb,x,hx,e⟩ := Finset.mem_filter.mp hp
      obtain ⟨hxS,hxF⟩ := Finset.mem_sdiff.mp hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hpb,x,hxS,e⟩,?_⟩
      intro hpT
      exact hxF (Finset.mem_biUnion.mpr ⟨p,hpT,Finset.mem_filter.mpr ⟨hxS,e⟩⟩)
    have hm := hmax (S \ F) (Finset.mem_powerset.mpr (Finset.sdiff_subset.trans hs))
    change ((S \ F).card : ℤ) - (N (S \ F)).card ≤ (S.card : ℤ) - C.card at hm
    have hcN := Finset.card_le_card hN
    have hsF := Finset.card_sdiff_add_card_eq_card hfs
    have hcT := Finset.card_sdiff_add_card_eq_card ht
    change T.card ≤ F.card
    omega
  obtain ⟨f,hf,hmf⟩ := vertex_matching_of_family L nf hForward
  obtain ⟨g,hg,hmg⟩ := vertex_matching_of_family C ng hBack
  have hd (x : V) (hx : x ∈ (A ∪ B) \ Y) : x ∈ L ∨ x ∈ C := by
    obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp hx
    rcases Finset.mem_union.mp hx with ha | hb
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨ha,fun hs => hn (Finset.mem_union_left _ hs)⟩)
    · exact Or.inr (by
        by_contra hnc
        exact hn (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hb,hnc⟩)))
  have hnA (x : V) (hc' : x ∈ C) : x ∉ A :=
    fun ha => (Finset.disjoint_left.mp hAB) ha (hc hc')
  let m (x : V) := if x ∈ A then f x else g x
  have hYS : Y ⊆ A ∪ B := Finset.union_subset (hs.trans Finset.subset_union_left)
    (Finset.sdiff_subset.trans Finset.subset_union_right)
  have hiY : G.IsIndepSet (Y : Set V) := by
    have no (a b : V) (ha : a ∈ S) (hb : b ∈ R) : ¬ G.Adj a b := by
      intro e
      obtain ⟨hbB,hbC⟩ := Finset.mem_sdiff.mp hb
      exact hbC (Finset.mem_filter.mpr ⟨hbB,a,ha,e⟩)
    intro x hx y hy he e
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · exact hiA (hs hx) (hs hy) he e
    · exact no x y hx hy e
    · exact no y x hy hx e.symm
    · exact hiB (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1 he e
  refine ⟨Y,hYS,hiY,m,?_,?_⟩
  · intro x hx y hy he
    rcases hd x hx with hxl | hxc <;> rcases hd y hy with hyl | hyc
    · exact hf hxl hyl (by simpa [m,(Finset.mem_sdiff.mp hxl).1,(Finset.mem_sdiff.mp hyl).1] using he)
    · have e : f x = g y := by simpa [m,(Finset.mem_sdiff.mp hxl).1,hnA y hyc] using he
      have hr := (Finset.mem_filter.mp (hmf x hxl)).1
      have hS := (Finset.mem_filter.mp (hmg y hyc)).1
      exact ((Finset.disjoint_left.mp hAB) (hs hS) (Finset.mem_sdiff.mp (e ▸ hr)).1).elim
    · have e : g x = f y := by simpa [m,hnA x hxc,(Finset.mem_sdiff.mp hyl).1] using he
      have hS := (Finset.mem_filter.mp (hmg x hxc)).1
      have hr := (Finset.mem_filter.mp (hmf y hyl)).1
      exact ((Finset.disjoint_left.mp hAB) (hs hS) (Finset.mem_sdiff.mp (e.symm ▸ hr)).1).elim
    · exact hg hxc hyc (by simpa [m,hnA x hxc,hnA y hyc] using he)
  · intro x hx
    rcases hd x hx with h | h
    · obtain ⟨hr,e⟩ := Finset.mem_filter.mp (hmf x h)
      have he : m x = f x := by simp [m,(Finset.mem_sdiff.mp h).1]
      rw [he]
      exact ⟨Finset.mem_union_right S hr,e⟩
    · obtain ⟨hs',e⟩ := Finset.mem_filter.mp (hmg x h)
      have he : m x = g x := by simp [m,hnA x h]
      rw [he]
      exact ⟨Finset.mem_union_left R hs',e.symm⟩


/-- Every finite bipartite vertex set has a tight clique partition consisting
of matching edges and singletons, indexed by an independent transversal. -/
theorem bipartite_tight_clique_partition [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hAB : Disjoint A B) (hiA : G.IsIndepSet (A : Set V)) (hiB : G.IsIndepSet (B : Set V)) :
    ∃ (Y : Finset V) (D : V → Finset V), Y ⊆ A ∪ B ∧ G.IsIndepSet (Y : Set V) ∧
      Y.biUnion D = A ∪ B ∧ (Y : Set V).PairwiseDisjoint D ∧
      ∀ j ∈ Y, G.IsClique (D j : Set V) := by
  classical
  let W := A ∪ B
  obtain ⟨Y,hY,hiY,m,hmInj,hm⟩ :=
    bipartite_independent_transversal_matching G A B hAB hiA hiB
  let D (j : V) := insert j ((W \ Y).filter (fun v => m v = j))
  let idx (v : V) := if v ∈ Y then v else m v
  have hIdx (v j : V) (hv : v ∈ D j) (hj : j ∈ Y) : idx v = j := by
    rcases Finset.mem_insert.mp hv with e | hv
    · simp [idx,e,hj]
    · obtain ⟨hv,e⟩ := Finset.mem_filter.mp hv
      simp [idx,(Finset.mem_sdiff.mp hv).2,e]
  refine ⟨Y,D,hY,hiY,?_,?_,?_⟩
  · ext v
    constructor
    · intro hv
      obtain ⟨j,hj,hv⟩ := Finset.mem_biUnion.mp hv
      rcases Finset.mem_insert.mp hv with e | hv
      · exact e.symm ▸ hY hj
      · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1
    · intro hv
      by_cases h : v ∈ Y
      · exact Finset.mem_biUnion.mpr ⟨v,h,Finset.mem_insert_self _ _⟩
      · have h' : v ∈ W \ Y := Finset.mem_sdiff.mpr ⟨hv,h⟩
        exact Finset.mem_biUnion.mpr ⟨m v,(hm v h').1,Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨h',rfl⟩)⟩
  · intro j hj k hk hne
    exact Finset.disjoint_left.mpr (fun v hv hw => hne ((hIdx v j hv hj).symm.trans (hIdx v k hw hk)))
  · intro j _ x hx y hy hne
    rcases Finset.mem_insert.mp hx with rfl | hx <;> rcases Finset.mem_insert.mp hy with rfl | hy
    · exact (hne rfl).elim
    · obtain ⟨hy,e⟩ := Finset.mem_filter.mp hy
      exact e ▸ (hm y hy).2.symm
    · obtain ⟨hx,e⟩ := Finset.mem_filter.mp hx
      exact e ▸ (hm x hx).2
    · obtain ⟨hx,ex⟩ := Finset.mem_filter.mp hx
      obtain ⟨hy,ey⟩ := Finset.mem_filter.mp hy
      exact (hne (hmInj hx hy (ex.trans ey.symm))).elim

/-- Fourth-layer hard holes may form any nonempty bipartite graph, provided
the hard holes without a neighbor in the pinned fourth layer are independent. -/
theorem conjecture180_witnesses_of_dist_le_four_of_bipartite_holes
    [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I A B : Finset V)
    (hI : G.IsIndepSet (I : Set V)) (hWn : (radius4W G r I).Nonempty)
    (hpart : A ∪ B = radius4W G r I)
    (hAB : Disjoint A B) (hiA : G.IsIndepSet (A : Set V)) (hiB : G.IsIndepSet (B : Set V))
    (hi0 : ∀ x ∈ radius4W G r I, ∀ y ∈ radius4W G r I,
      (∀ u ∈ I, G.dist r u = 4 → ¬ G.Adj x u) →
      (∀ u ∈ I, G.dist r u = 4 → ¬ G.Adj y u) → ¬ G.Adj x y) :
    RadiusFourWitnesses G r I := by
  classical
  rcases radius4_witnesses_or_nonempty_strict G hG r hr I hI hWn with h | ⟨K,hi,hk,hpin,hs,hn,hstr⟩
  · exact h
  let W := radius4W G r K
  let A' := A ∩ W
  let B' := B ∩ W
  have hW : A' ∪ B' = W := by
    ext x
    simp only [A',B',Finset.mem_union,Finset.mem_inter]
    constructor
    · exact fun h => h.elim And.right And.right
    · intro h
      have hx : x ∈ A ∪ B := hpart.symm ▸ hs h
      exact (Finset.mem_union.mp hx).elim (fun h' => Or.inl ⟨h',h⟩) (fun h' => Or.inr ⟨h',h⟩)
  have hAd : A' ⊆ A := Finset.inter_subset_left
  have hBd : B' ⊆ B := Finset.inter_subset_left
  obtain ⟨Y,D,hY,hiY,hYD,hsep,hcl⟩ := bipartite_tight_clique_partition G A' B'
    (hAB.mono hAd hBd) (hiA.mono hAd) (hiB.mono hBd)
  have hDW : Y.biUnion D = W := hYD.trans hW
  have hYW : Y ⊆ W := hW ▸ hY
  have hCross (j : V) (hj : j ∈ Y) (k : V) (hk' : k ∈ Y) (_ : j ≠ k)
      (x : V) (hx : x ∈ D j) (y : V) (hy : y ∈ D k)
      (hx0 : ∀ u ∈ K, G.dist r u = 4 → ¬ G.Adj x u)
      (hy0 : ∀ u ∈ K, G.dist r u = 4 → ¬ G.Adj y u) : ¬ G.Adj x y := by
    have hxw : x ∈ W := hDW ▸ Finset.mem_biUnion.mpr ⟨j,hj,hx⟩
    have hyw : y ∈ W := hDW ▸ Finset.mem_biUnion.mpr ⟨k,hk',hy⟩
    have hK4 (u : V) (hu : u ∈ I) (hu4 : G.dist r u = 4) : u ∈ K :=
      (Finset.mem_filter.mp (hpin (Finset.mem_filter.mpr ⟨hu,by rw [hu4]; decide⟩))).1
    exact hi0 x (hs hxw) y (hs hyw) (fun u hu h4 => hx0 u (hK4 u hu h4) h4)
      (fun u hu h4 => hy0 u (hK4 u hu h4) h4)
  obtain ⟨B',T,dec,hp,hb,hle,ht,hbnd⟩ :=
    radius4_witnesses_of_strict_clique_partition G hG r hr K Y hi hn hstr
      Y D hYW hiY le_rfl hDW hsep hcl hCross
  exact ⟨B',T,dec,hpin.trans hp,hb,hle,ht,(Nat.add_le_add_right (Nat.add_le_add_left hk 1) _).trans hbnd⟩


/-- The same fourth-layer theorem stated using Mathlib bipartiteness directly. -/
theorem conjecture180_witnesses_of_dist_le_four_of_bipartite_holes_of_isBipartite
    [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I : Finset V)
    (hI : G.IsIndepSet (I : Set V)) (hWn : (radius4W G r I).Nonempty)
    (hb : (G.induce (radius4W G r I : Set V)).IsBipartite)
    (hi0 : ∀ x ∈ radius4W G r I, ∀ y ∈ radius4W G r I,
      (∀ u ∈ I, G.dist r u = 4 → ¬ G.Adj x u) →
      (∀ u ∈ I, G.dist r u = 4 → ¬ G.Adj y u) → ¬ G.Adj x y) :
    RadiusFourWitnesses G r I := by
  classical
  let W := radius4W G r I
  obtain ⟨c,hc⟩ := hb
  let side (k : Fin 2) := W.filter (fun v => ∃ hv : v ∈ W, c ⟨v,hv⟩ = k)
  have hi (k : Fin 2) : G.IsIndepSet (side k : Set V) := by
    intro x hx y hy _ e
    obtain ⟨_,hxw,hxc⟩ := Finset.mem_filter.mp hx
    obtain ⟨_,hyw,hyc⟩ := Finset.mem_filter.mp hy
    exact (hc (show (G.induce (W : Set V)).Adj ⟨x,hxw⟩ ⟨y,hyw⟩ from e)) (hxc.trans hyc.symm)
  have hpart : side 0 ∪ side 1 = W := by
    ext x
    constructor
    · intro hx
      exact (Finset.mem_union.mp hx).elim (fun h => (Finset.mem_filter.mp h).1)
        (fun h => (Finset.mem_filter.mp h).1)
    · intro hx
      have h : c ⟨x,hx⟩ = 0 ∨ c ⟨x,hx⟩ = 1 := by
        have hfin : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
        exact hfin _
      exact (Finset.mem_union.mpr (h.imp
        (fun he => Finset.mem_filter.mpr ⟨hx,hx,he⟩)
        (fun he => Finset.mem_filter.mpr ⟨hx,hx,he⟩)))
  have hd : Disjoint (side 0) (side 1) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨_,_,h0⟩ := Finset.mem_filter.mp hx
    obtain ⟨_,_,h1⟩ := Finset.mem_filter.mp hy
    exact (by decide : (0 : Fin 2) ≠ 1) (h0.symm.trans h1)
  exact conjecture180_witnesses_of_dist_le_four_of_bipartite_holes G hG r hr I
    (side 0) (side 1) hI hWn hpart hd (hi 0) (hi 1) hi0

/-- A nonempty bipartite hard-hole graph suffices, with no restriction
on how the unanchored holes are adjacent. -/
theorem conjecture180_witnesses_of_dist_le_four_of_any_bipartite_holes
    [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I A B : Finset V)
    (hI : G.IsIndepSet (I : Set V)) (hWn : (radius4W G r I).Nonempty)
    (hpart : A ∪ B = radius4W G r I)
    (hAB : Disjoint A B) (hiA : G.IsIndepSet (A : Set V)) (hiB : G.IsIndepSet (B : Set V)) :
    RadiusFourWitnesses G r I := by
  classical
  rcases radius4_witnesses_or_nonempty_strict G hG r hr I hI hWn with h | ⟨K,hi,hk,hpin,hs,hn,hstr⟩
  · exact h
  let W := radius4W G r K
  let A' := A ∩ W
  let B' := B ∩ W
  have hW : A' ∪ B' = W := by
    ext x
    simp only [A',B',Finset.mem_union,Finset.mem_inter]
    constructor
    · exact fun h => h.elim And.right And.right
    · intro h
      have hx : x ∈ A ∪ B := hpart.symm ▸ hs h
      exact (Finset.mem_union.mp hx).elim (fun h' => Or.inl ⟨h',h⟩) (fun h' => Or.inr ⟨h',h⟩)
  have hAd : A' ⊆ A := Finset.inter_subset_left
  have hBd : B' ⊆ B := Finset.inter_subset_left
  obtain ⟨Y,D,hY,hiY,hYD,hsep,hcl⟩ := bipartite_tight_clique_partition G A' B'
    (hAB.mono hAd hBd) (hiA.mono hAd) (hiB.mono hBd)
  have hDW : Y.biUnion D = W := hYD.trans hW
  have hYW : Y ⊆ W := hW ▸ hY
  obtain ⟨B',T,dec,hp,hb,hle,ht,hbnd⟩ :=
    radius4_witnesses_of_tight_clique_partition G hG r hr K Y hi hn hstr
      Y D hYW hiY le_rfl hDW hsep hcl
  exact ⟨B',T,dec,hpin.trans hp,hb,hle,ht,(Nat.add_le_add_right (Nat.add_le_add_left hk 1) _).trans hbnd⟩


/-- The same fourth-layer theorem stated using Mathlib bipartiteness directly. -/
theorem conjecture180_witnesses_of_dist_le_four_of_any_bipartite_holes_of_isBipartite
    [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I : Finset V)
    (hI : G.IsIndepSet (I : Set V)) (hWn : (radius4W G r I).Nonempty)
    (hb : (G.induce (radius4W G r I : Set V)).IsBipartite) :
    RadiusFourWitnesses G r I := by
  classical
  let W := radius4W G r I
  obtain ⟨c,hc⟩ := hb
  let side (k : Fin 2) := W.filter (fun v => ∃ hv : v ∈ W, c ⟨v,hv⟩ = k)
  have hi (k : Fin 2) : G.IsIndepSet (side k : Set V) := by
    intro x hx y hy _ e
    obtain ⟨_,hxw,hxc⟩ := Finset.mem_filter.mp hx
    obtain ⟨_,hyw,hyc⟩ := Finset.mem_filter.mp hy
    exact (hc (show (G.induce (W : Set V)).Adj ⟨x,hxw⟩ ⟨y,hyw⟩ from e)) (hxc.trans hyc.symm)
  have hpart : side 0 ∪ side 1 = W := by
    ext x
    constructor
    · intro hx
      exact (Finset.mem_union.mp hx).elim (fun h => (Finset.mem_filter.mp h).1)
        (fun h => (Finset.mem_filter.mp h).1)
    · intro hx
      have h : c ⟨x,hx⟩ = 0 ∨ c ⟨x,hx⟩ = 1 := by
        have hfin : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
        exact hfin _
      exact (Finset.mem_union.mpr (h.imp
        (fun he => Finset.mem_filter.mpr ⟨hx,hx,he⟩)
        (fun he => Finset.mem_filter.mpr ⟨hx,hx,he⟩)))
  have hd : Disjoint (side 0) (side 1) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨_,_,h0⟩ := Finset.mem_filter.mp hx
    obtain ⟨_,_,h1⟩ := Finset.mem_filter.mp hy
    exact (by decide : (0 : Fin 2) ≠ 1) (h0.symm.trans h1)
  exact conjecture180_witnesses_of_dist_le_four_of_any_bipartite_holes G hG r hr I
    (side 0) (side 1) hI hWn hpart hd (hi 0) (hi 1)


end WOWII180

#print axioms WOWII180.bipartite_independent_transversal_matching

#print axioms WOWII180.bipartite_tight_clique_partition
#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_bipartite_holes

#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_bipartite_holes_of_isBipartite

#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_any_bipartite_holes_of_isBipartite
