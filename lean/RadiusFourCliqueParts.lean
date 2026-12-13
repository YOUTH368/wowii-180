/- SPDX-License-Identifier: MIT -/
import RadiusFourNormalize
import RadiusFourMixedRoots
import RadiusFourTerminalSelection
set_option maxHeartbeats 1600000
namespace WOWII180
open SimpleGraph
variable {V : Type*}

/-- A finite Hall family restricted to a finset of indices. -/
theorem vertex_matching_of_family {K : Type*} [DecidableEq K] [DecidableEq V]
    [Nonempty V] (J : Finset K) (N : K → Finset V)
    (hN : ∀ S : Finset K, S ⊆ J → S.card ≤ (S.biUnion N).card) :
    ∃ m : K → V, Set.InjOn m (J : Set K) ∧ ∀ j ∈ J, m j ∈ N j := by
  classical
  let F (j : (J : Set K)) : Finset V := N j.1
  have hh (S : Finset (J : Set K)) : S.card ≤ (S.biUnion F).card := by
    let T := S.image Subtype.val
    have ht : T ⊆ J := by
      intro j hj
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hj
      exact k.2
    have htcard : T.card = S.card := Finset.card_image_of_injective _ Subtype.val_injective
    have he : T.biUnion N = S.biUnion F := by
      ext v
      constructor
      · intro hv
        obtain ⟨j,hj,hv⟩ := Finset.mem_biUnion.mp hv
        obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
        exact Finset.mem_biUnion.mpr ⟨k,hk,hv⟩
      · intro hv
        obtain ⟨k,hk,hv⟩ := Finset.mem_biUnion.mp hv
        exact Finset.mem_biUnion.mpr ⟨k.1,Finset.mem_image_of_mem _ hk,hv⟩
    rw [← htcard,← he]
    exact hN T ht
  obtain ⟨m,hinj,hm⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective F).mp hh
  let f (j : K) : V := if hj : j ∈ J then m ⟨j,hj⟩ else Classical.choice (inferInstance : Nonempty V)
  refine ⟨f,?_,?_⟩
  · intro j hj k hk he
    change j ∈ J at hj
    change k ∈ J at hk
    have hf : m ⟨j,hj⟩ = m ⟨k,hk⟩ := by simpa [f,hj,hk] using he
    exact congrArg Subtype.val (hinj hf)
  · intro j hj
    simpa [F,f,hj] using hm ⟨j,hj⟩


/-- A tight clique partition suffices under strict expansion on independent
unanchored sets. Parts may share parents and have arbitrary edges between them. -/
theorem radius4_witnesses_of_tight_clique_partition {K : Type*}
    [DecidableEq K] [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I Y : Finset V) (hI : G.IsIndepSet (I : Set V))
    (hWn : (radius4W G r I).Nonempty) (hs : RadiusFourStrict G r I)
    (J : Finset K) (D : K → Finset V)
    (hY : Y ⊆ radius4W G r I) (hiY : G.IsIndepSet (Y : Set V)) (hJ : J.card ≤ Y.card)
    (hpart : J.biUnion D = radius4W G r I)
    (hsep : (J : Set K).PairwiseDisjoint D)
    (hcl : ∀ j ∈ J, G.IsClique (D j : Set V))
    : RadiusFourWitnesses G r I := by
  classical
  let U := radius4U G r I
  let W := radius4W G r I
  have hpartW : J.biUnion D = W := hpart
  let N (j : K) := U.filter (fun p => ∃ x ∈ D j, G.Adj p x)
  let no (x : V) : Prop := ∀ u ∈ I, G.dist r u = 4 → ¬ G.Adj x u
  obtain ⟨S,hSJ,hbudget,hHall⟩ := exists_hall_reservation J N
  let C := S.biUnion N
  let A := J \ S
  have hCU : C ⊆ U := fun p hp => by
    obtain ⟨j,_,hh⟩ := Finset.mem_biUnion.mp hp
    exact (Finset.mem_filter.mp hh).1
  obtain ⟨m,hmInj,hm⟩ := vertex_matching_of_family A (fun j => N j \ C) (by
    intro H hH
    have hc := hHall H hH
    have hh : H.biUnion (fun j => N j \ C) = (H.biUnion N) \ C := by
      ext p
      simp only [Finset.mem_biUnion,Finset.mem_sdiff]
      constructor
      · rintro ⟨j,hj,hp,hc⟩
        exact ⟨⟨j,hj,hp⟩,hc⟩
      · rintro ⟨⟨j,hj,hp⟩,hc⟩
        exact ⟨j,hj,hp,hc⟩
    rwa [hh])
  let ok (j : K) : Prop := ∃ p ∈ C, p ∈ N j
  have hx (j : K) (hj : j ∈ A) : ∃ x ∈ D j,
      (ok j → ∃ p ∈ C, G.Adj p x) ∧ (¬ ok j → G.Adj (m j) x) := by
    by_cases hk : ok j
    · obtain ⟨p,hpC,hpN⟩ := hk
      obtain ⟨_,x,hx,e⟩ := Finset.mem_filter.mp hpN
      exact ⟨x,hx,fun _ => ⟨p,hpC,e⟩,fun hn => (hn ⟨p,hpC,hpN⟩).elim⟩
    · obtain ⟨hp,_⟩ := Finset.mem_sdiff.mp (hm j hj)
      obtain ⟨_,x,hx,e⟩ := Finset.mem_filter.mp hp
      exact ⟨x,hx,fun hh => (hk hh).elim,fun _ => e⟩
  let x (j : K) : V := if hj : j ∈ A then Classical.choose (hx j hj) else r
  have hxJ (j : K) (hj : j ∈ A) : x j ∈ D j ∧
      (ok j → ∃ p ∈ C, G.Adj p (x j)) ∧ (¬ ok j → G.Adj (m j) (x j)) := by
    simpa [x,hj] using Classical.choose_spec (hx j hj)
  have hxinj : Set.InjOn x (A : Set K) := by
    intro j hj k hk he
    by_contra hn
    exact (Finset.disjoint_left.mp (hsep (Finset.mem_sdiff.mp hj).1
      (Finset.mem_sdiff.mp hk).1 hn)) ((hxJ j hj).1) (he.symm ▸ (hxJ k hk).1)
  let X := A.image x
  let F := A.filter (fun j => ¬ ok j)
  let Xf := F.image x
  let X0 := Xf.filter no
  let L := U.filter (fun p => p ∉ C ∧ ∃ v ∈ Xf, G.Adj p v)
  have hCard : C.card + X.card ≤ Y.card := by
    exact (Nat.add_le_add_left Finset.card_image_le _).trans (hbudget.trans hJ)
  have hXF : Xf ⊆ X := Finset.image_subset_image (Finset.filter_subset _ _)
  have hXW : X ⊆ W := by
    intro v hv
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
    exact hpartW ▸ Finset.mem_biUnion.mpr ⟨j,(Finset.mem_sdiff.mp hj).1,(hxJ j hj).1⟩
  have hnoC (v : V) (hv : v ∈ Xf) (p : V) (hp : p ∈ C) : ¬ G.Adj p v := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hjA,hjNo⟩ := Finset.mem_filter.mp hj
    exact fun e => hjNo ⟨p,hp,Finset.mem_filter.mpr ⟨hCU hp,x j,(hxJ j hjA).1,e⟩⟩
  have hDirect (v : V) (hv : v ∈ X \ Xf) : ∃ p ∈ C, G.Adj p v := by
    obtain ⟨hv,hn⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
    apply (hxJ j hj).2.1
    by_contra h
    exact hn (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hj,h⟩))
  have hCover (w : V) (hw : w ∈ W) : w ∈ X ∨ ∃ p ∈ X ∪ C, G.Adj p w := by
    obtain ⟨j,hj,hwj⟩ := Finset.mem_biUnion.mp (hpartW.symm ▸ hw)
    by_cases hs' : j ∈ S
    · obtain ⟨p,hp,e⟩ := (radius4W_has_parent G hG r I hI w hw).2.2
      exact Or.inr ⟨p,Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,hs',
        Finset.mem_filter.mpr ⟨hp,w,hwj,e⟩⟩),e⟩
    · have hjA : j ∈ A := Finset.mem_sdiff.mpr ⟨hj,hs'⟩
      have hv : x j ∈ X := Finset.mem_image_of_mem _ hjA
      by_cases h : x j = w
      · exact Or.inl (h ▸ hv)
      · exact Or.inr ⟨x j,Finset.mem_union_left _ hv,hcl j hj (hxJ j hjA).1 hwj h⟩
  have hHall2 (H : Finset V) (hn : H.Nonempty) (hH : H ⊆ X0)
      (hind : G.IsIndepSet (H : Set V)) :
      H.card < (L.filter (fun p => ∃ v ∈ H, G.Adj p v)).card := by
    have hHF : H ⊆ Xf := fun _ h => (Finset.mem_filter.mp (hH h)).1
    have hno (v : V) (hv : v ∈ H) : no v := (Finset.mem_filter.mp (hH hv)).2
    refine hs H _ hn (hHF.trans (hXF.trans hXW)) hind (fun v hv => hno v hv) ?_
    intro p
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hp,v,hv,e⟩
      exact ⟨(Finset.mem_filter.mp hp).1,v,hv,e⟩
    · rintro ⟨hp,v,hv,e⟩
      exact ⟨Finset.mem_filter.mpr ⟨hp,fun hc => hnoC v (hHF hv) p hc e,v,hHF hv,e⟩,v,hv,e⟩
  have hWeak (H : Finset V) (hH : H ⊆ Xf) :
      H.card ≤ (L.filter (fun p => ∃ v ∈ H, G.Adj p v)).card := by
    let JH := F.filter (fun j => x j ∈ H)
    have hJH (j : K) (hj : j ∈ JH) : j ∈ A := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1
    have hImage : JH.image x = H := by
      ext v
      constructor
      · intro hv
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
        exact (Finset.mem_filter.mp hj).2
      · intro hv
        obtain ⟨j,hj,he⟩ := Finset.mem_image.mp (hH hv)
        exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨hj,he.symm ▸ hv⟩,he⟩
    have hsub : JH.image m ⊆ L.filter (fun p => ∃ v ∈ H, G.Adj p v) := by
      intro p hp
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hjF,hjH⟩ := Finset.mem_filter.mp hj
      obtain ⟨hjA,hjNo⟩ := Finset.mem_filter.mp hjF
      obtain ⟨hpN,hpC⟩ := Finset.mem_sdiff.mp (hm j hjA)
      have e := (hxJ j hjA).2.2 hjNo
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hpN).1,hpC,x j,Finset.mem_image_of_mem _ hjF,e⟩,x j,hjH,e⟩
    have hiX : Set.InjOn x (JH : Set K) := fun j hj k hk he =>
      hxinj (hJH j hj) (hJH k hk) he
    have hiM : Set.InjOn m (JH : Set K) := fun j hj k hk he =>
      hmInj (hJH j hj) (hJH k hk) he
    calc
      H.card = JH.card := by rw [← hImage, Finset.card_image_of_injOn hiX]
      _ = (JH.image m).card := (Finset.card_image_of_injOn hiM).symm
      _ ≤ _ := Finset.card_le_card hsub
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
  let a (v : V) : V := if h : v ∈ Xf ∧ v ∉ X0 then Classical.choose (hAnch v h.1 h.2) else r
  have ha (v : V) (hv : v ∈ Xf) (hn : v ∉ X0) :
      G.Adj v (a v) ∧ ∃ q ∈ radius4Q G r I ∪ radius4J G r I, G.Adj q (a v) := by
    have hh : v ∈ Xf ∧ v ∉ X0 := ⟨hv,hn⟩
    simpa [a,hh] using Classical.choose_spec (hAnch v hv hn)
  have hL : L ⊆ U := Finset.filter_subset _ _
  have hParent (p : V) (hp : p ∈ L) : ∃ v ∈ Xf, G.Adj v p := by
    obtain ⟨v,hv,e⟩ := (Finset.mem_filter.mp hp).2.2
    exact ⟨v,hv,e.symm⟩
  have hsepCL : Disjoint C L := Finset.disjoint_left.mpr
    (fun _ hc hl => (Finset.mem_filter.mp hl).2.1 hc)
  obtain ⟨g,hginj,hg⟩ := parent_matching_of_hall G Xf L hWeak
  obtain ⟨f,d,hf,hd,he,hab⟩ := parent_hall_depth_with_internal_roots G
    Xf X0 L (Finset.filter_subset _ _) g hginj hg hHall2
  refine conjecture180_witnesses_of_dist_le_four_of_mixed_root_forest
    G hG r hr I X Xf Y L C (Xf \ X0) hI hY hiY hCard hXF hL hCU hsepCL hWn
    hDirect hCover (fun p hp => by obtain ⟨v,hv,e⟩ := hParent p hp; exact ⟨v,hXF hv,e⟩)
    g f a d hginj hg hf hd he (fun x hx _ hk => ha x hx (Finset.mem_sdiff.mp hk).2) ?_
  intro x hx hd' hk
  have hx0 : x ∈ X0 := by
    by_contra hn
    exact hk (Finset.mem_sdiff.mpr ⟨hx,hn⟩)
  obtain ⟨y,hy,hdv,eadj⟩ := hab x hx hd' hx0
  exact ⟨y,Finset.filter_subset _ _ hy,hdv,eadj⟩

theorem radius4_witnesses_of_strict_clique_partition {K : Type*}
    [DecidableEq K] [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I Y : Finset V) (hI : G.IsIndepSet (I : Set V))
    (hWn : (radius4W G r I).Nonempty) (hs : RadiusFourStrict G r I)
    (J : Finset K) (D : K → Finset V)
    (hY : Y ⊆ radius4W G r I) (hiY : G.IsIndepSet (Y : Set V)) (hJ : J.card ≤ Y.card)
    (hpart : J.biUnion D = radius4W G r I)
    (hsep : (J : Set K).PairwiseDisjoint D)
    (hcl : ∀ j ∈ J, G.IsClique (D j : Set V))
    (_hcross : ∀ j ∈ J, ∀ k ∈ J, j ≠ k → ∀ x ∈ D j, ∀ y ∈ D k,
      (∀ u ∈ I, G.dist r u = 4 → ¬ G.Adj x u) →
      (∀ u ∈ I, G.dist r u = 4 → ¬ G.Adj y u) → ¬ G.Adj x y) :
    RadiusFourWitnesses G r I :=
  radius4_witnesses_of_tight_clique_partition
    G hG r hr I Y hI hWn hs J D hY hiY hJ hpart hsep hcl


/-- A nonempty fourth-layer hard-hole graph that is a union of disjoint
cliques gives the pinned inequality, with arbitrary shared third-layer parents. -/
theorem conjecture180_witnesses_of_dist_le_four_of_cluster_holes
    [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I : Finset V)
    (hI : G.IsIndepSet (I : Set V)) (hWn : (radius4W G r I).Nonempty)
    (hCluster : ∀ x ∈ radius4W G r I, ∀ y ∈ radius4W G r I,
      ∀ z ∈ radius4W G r I, G.Adj x y → G.Adj y z → x = z ∨ G.Adj x z) :
    RadiusFourWitnesses G r I := by
  classical
  rcases radius4_witnesses_or_nonempty_strict G hG r hr I hI hWn with h | ⟨K,hi,hk,hp,hs,hn,hstr⟩
  · exact h
  let W := radius4W G r K
  let R (x y : V) : Prop := x = y ∨ G.Adj x y
  have hSymm (x y : V) (h : R x y) : R y x := h.elim (fun h => Or.inl h.symm) (fun e => Or.inr e.symm)
  have hTrans (x y z : V) (hx : x ∈ W) (hy : y ∈ W) (hz : z ∈ W)
      (hxy : R x y) (hyz : R y z) : R x z := by
    rcases hxy with rfl | hxy
    · exact hyz
    · rcases hyz with rfl | hyz
      · exact Or.inr hxy
      · exact hCluster x (hs hx) y (hs hy) z (hs hz) hxy hyz
  have hReach (x y : (W : Set V)) (h : (G.induce (W : Set V)).Reachable x y) : R x.1 y.1 := by
    rw [reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact Or.inl rfl
    | @tail y z h e ih => exact hTrans x.1 y.1 z.1 x.2 y.2 z.2 ih (Or.inr e)
  obtain ⟨J,hJW,hiJ,hJ⟩ := exists_independent_component_representatives G W
  let D (j : V) := W.filter (R j)
  have hpart : J.biUnion D = W := by
    ext w
    constructor
    · intro hw
      obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hw
      exact (Finset.mem_filter.mp hj).1
    · intro hw
      obtain ⟨j,hj,e⟩ := hJ ⟨w,hw⟩
      exact Finset.mem_biUnion.mpr ⟨j.1,hj,Finset.mem_filter.mpr ⟨hw,hSymm _ _ (hReach _ _ e)⟩⟩
  have hd (j : V) (hj : j ∈ J) (k : V) (hk : k ∈ J) (hne : j ≠ k)
      (x y : V) (hx : x ∈ D j) (hy : y ∈ D k) : ¬ R x y := by
    intro e
    obtain ⟨hxw,hjx⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyw,hky⟩ := Finset.mem_filter.mp hy
    have hjy : R j y := hTrans j x y (hJW hj) hxw hyw hjx e
    have hjk : R j k := hTrans j y k (hJW hj) hyw (hJW hk) hjy (hSymm k y hky)
    exact hjk.elim hne (hiJ hj hk hne)
  have hsep : (J : Set V).PairwiseDisjoint D := by
    intro j hj k hk hne
    exact Finset.disjoint_left.mpr (fun x hx hy => hd j hj k hk hne x x hx hy (Or.inl rfl))
  have hcl (j : V) (hj : j ∈ J) : G.IsClique (D j : Set V) := by
    intro x hx y hy hne
    obtain ⟨hxw,hjx⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyw,hjy⟩ := Finset.mem_filter.mp hy
    exact (hTrans x j y hxw (hJW hj) hyw (hSymm j x hjx) hjy).resolve_left hne
  have result := radius4_witnesses_of_strict_clique_partition G hG r hr K J hi hn hstr
    J D hJW hiJ le_rfl hpart hsep hcl
    (fun j hj k hk hn x hx y hy _ _ e => hd j hj k hk hn x y hx hy (Or.inr e))
  obtain ⟨B,T,dec,hp',hb,hle,ht,hbound⟩ := result
  exact ⟨B,T,dec,hp.trans hp',hb,hle,ht,(Nat.add_le_add_right (Nat.add_le_add_left hk 1) _).trans hbound⟩

/-- A hereditary tight clique cover of the initial hard-hole graph is
enough, since normalization can only shrink the hard-hole vertex set.
The witness for tightness is an independent set in the same subset. -/
theorem conjecture180_witnesses_of_dist_le_four_of_hereditary_tight_clique_cover
    [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I : Finset V)
    (hI : G.IsIndepSet (I : Set V)) (hWn : (radius4W G r I).Nonempty)
    (hHer : ∀ W' : Finset V, W' ⊆ radius4W G r I → W'.Nonempty →
      ∃ (J Y : Finset V) (D : V → Finset V), Y ⊆ W' ∧ G.IsIndepSet (Y : Set V) ∧
        J.card ≤ Y.card ∧ J.biUnion D = W' ∧ (J : Set V).PairwiseDisjoint D ∧
          ∀ j ∈ J, G.IsClique (D j : Set V)) :
    RadiusFourWitnesses G r I := by
  rcases radius4_witnesses_or_nonempty_strict G hG r hr I hI hWn with h | ⟨K,hi,hk,hpin,hs,hn,hstr⟩
  · exact h
  obtain ⟨J,Y,D,hY,hiY,hJ,hpart,hsep,hcl⟩ := hHer _ hs hn
  obtain ⟨B,T,dec,hp,hb,hle,ht,hbnd⟩ := radius4_witnesses_of_tight_clique_partition
    G hG r hr K Y hi hn hstr J D hY hiY hJ hpart hsep hcl
  exact ⟨B,T,dec,hpin.trans hp,hb,hle,ht,(Nat.add_le_add_right (Nat.add_le_add_left hk 1) _).trans hbnd⟩

end WOWII180

#print axioms WOWII180.vertex_matching_of_family
#print axioms WOWII180.radius4_witnesses_of_strict_clique_partition

#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_cluster_holes

#print axioms WOWII180.radius4_witnesses_of_tight_clique_partition

#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_hereditary_tight_clique_cover
