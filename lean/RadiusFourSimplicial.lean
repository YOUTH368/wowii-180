/- SPDX-License-Identifier: MIT -/
import RadiusFourCliqueParts
set_option maxHeartbeats 1600000
namespace WOWII180
open SimpleGraph
variable {V : Type*}

/-- The neighbors of v within T induce a clique. -/
def radius4SimplicialOn (G : SimpleGraph V) (T : Finset V) (v : V) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, x ≠ y → G.Adj v x → G.Adj v y → G.Adj x y

/-- Closed-neighborhood removal at simplicial vertices
produces a clique partition indexed by an independent set; marked vertices
in different parts are nonadjacent. -/
theorem simplicial_clique_partition_with_marked [DecidableEq V]
    (G : SimpleGraph V) (W : Finset V) (marked : V → Prop)
    (hHer : ∀ T : Finset V, T ⊆ W → T.Nonempty →
      ∃ v ∈ T, radius4SimplicialOn G T v)
    (hMark : ∀ v ∈ W, marked v → radius4SimplicialOn G W v) :
    ∃ (Y : Finset V) (D : V → Finset V), Y ⊆ W ∧ G.IsIndepSet (Y : Set V) ∧
      Y.biUnion D = W ∧ (Y : Set V).PairwiseDisjoint D ∧
      (∀ j ∈ Y, G.IsClique (D j : Set V)) ∧
      (∀ j ∈ Y, ∀ k ∈ Y, j ≠ k → ∀ x ∈ D j, ∀ y ∈ D k,
        marked x → marked y → ¬ G.Adj x y) := by
  classical
  have aux (n : ℕ) : ∀ T : Finset V, T ⊆ W → T.card = n →
      ∃ (Y : Finset V) (D : V → Finset V), Y ⊆ T ∧ G.IsIndepSet (Y : Set V) ∧
        Y.biUnion D = T ∧ (Y : Set V).PairwiseDisjoint D ∧
        (∀ j ∈ Y, G.IsClique (D j : Set V)) ∧
        (∀ j ∈ Y, ∀ k ∈ Y, j ≠ k → ∀ x ∈ D j, ∀ y ∈ D k,
          marked x → marked y → ¬ G.Adj x y) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro T hTW hn
      by_cases he : T = ∅
      · subst T
        refine ⟨∅,fun _ => ∅,by simp,?_,by simp,?_,by simp,by simp⟩
        · simp
        · simp [Set.PairwiseDisjoint]
      have ht : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
      obtain ⟨v,hv,hvs⟩ := hHer T hTW ht
      let B := T.filter (fun x => x = v ∨ G.Adj v x)
      let T' := T \ B
      have hvB : v ∈ B := Finset.mem_filter.mpr ⟨hv,Or.inl rfl⟩
      have hBS : B ⊆ T := Finset.filter_subset _ _
      have hT'S : T' ⊆ T := Finset.sdiff_subset
      have hvT' : v ∉ T' := fun h => (Finset.mem_sdiff.mp h).2 hvB
      have hlt : T'.card < n := by
        rw [← hn]
        apply Finset.card_lt_card
        exact Finset.ssubset_iff_subset_ne.mpr ⟨hT'S,fun eq => hvT' (eq.symm ▸ hv)⟩
      obtain ⟨Y,D,hYT,hiY,hDT,hd,hcl,hcross⟩ := ih T'.card hlt T' (hT'S.trans hTW) rfl
      have hvY : v ∉ Y := fun h => hvT' (hYT h)
      let Y' := insert v Y
      let E (j : V) := if j = v then B else D j
      have hDis (j : V) (hj : j ∈ Y) : Disjoint B (D j) := by
        apply Finset.disjoint_left.mpr
        intro x hxB hxD
        have hx : x ∈ T' := hDT ▸ Finset.mem_biUnion.mpr ⟨j,hj,hxD⟩
        exact (Finset.mem_sdiff.mp hx).2 hxB
      have hclB : G.IsClique (B : Set V) := by
        intro x hx y hy hne
        obtain ⟨hxT,hx⟩ := Finset.mem_filter.mp hx
        obtain ⟨hyT,hy⟩ := Finset.mem_filter.mp hy
        rcases hx with rfl | ex <;> rcases hy with rfl | ey
        · exact (hne rfl).elim
        · exact ey
        · exact ex.symm
        · exact hvs x hxT y hyT hne ex ey
      have hBCross (x y : V) (hx : x ∈ B) (hy : y ∈ T')
          (hmx : marked x) : ¬ G.Adj x y := by
        obtain ⟨hxT,hx⟩ := Finset.mem_filter.mp hx
        obtain ⟨hyT,hyB⟩ := Finset.mem_sdiff.mp hy
        intro e
        have hev : y ≠ v := fun h => hvT' (h ▸ hy)
        have hnv : ¬ G.Adj v y := fun e => hyB (Finset.mem_filter.mpr ⟨hyT,Or.inr e⟩)
        rcases hx with rfl | ex
        · exact hnv e
        · exact hnv (hMark x (hTW hxT) hmx v (hTW hv) y (hTW hyT) hev.symm ex.symm e)
      have hET (j : V) (hj : j ∈ Y) : E j = D j := by
        have hne : j ≠ v := fun h => hvY (h ▸ hj)
        exact if_neg hne
      refine ⟨Y',E,?_,?_,?_,?_,?_,?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hv
        · exact hT'S (hYT hx)
      · intro x hx y hy hne e
        have hx' : x = v ∨ x ∈ Y := Finset.mem_insert.mp hx
        have hy' : y = v ∨ y ∈ Y := Finset.mem_insert.mp hy
        rcases hx' with ex | hx' <;> rcases hy' with ey | hy'
        · exact hne (ex.trans ey.symm)
        · subst x
          exact (Finset.mem_sdiff.mp (hYT hy')).2 (Finset.mem_filter.mpr ⟨hT'S (hYT hy'),Or.inr e⟩)
        · subst y
          exact (Finset.mem_sdiff.mp (hYT hx')).2 (Finset.mem_filter.mpr ⟨hT'S (hYT hx'),Or.inr e.symm⟩)
        · exact hiY hx' hy' hne e
      · ext x
        constructor
        · intro hx
          obtain ⟨j,hj,hx⟩ := Finset.mem_biUnion.mp hx
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact hBS (by simpa [E] using hx)
          · rw [hET j hj] at hx
            exact hT'S (hDT ▸ Finset.mem_biUnion.mpr ⟨j,hj,hx⟩)
        · intro hx
          by_cases hxb : x ∈ B
          · exact Finset.mem_biUnion.mpr ⟨v,Finset.mem_insert_self _ _,by simpa [E]⟩
          · have hx' : x ∈ T' := Finset.mem_sdiff.mpr ⟨hx,hxb⟩
            obtain ⟨j,hj,hxD⟩ := Finset.mem_biUnion.mp (hDT.symm ▸ hx')
            exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_insert_of_mem hj,by rwa [hET j hj]⟩
      · intro j hj k hk hne
        change Disjoint (E j) (E k)
        have hj' : j = v ∨ j ∈ Y := Finset.mem_insert.mp hj
        have hk' : k = v ∨ k ∈ Y := Finset.mem_insert.mp hk
        have hvE : E v = B := by simp [E]
        rcases hj' with ej | hj' <;> rcases hk' with ek | hk'
        · exact (hne (ej.trans ek.symm)).elim
        · rw [ej,hvE,hET k hk']
          exact hDis k hk'
        · rw [ek,hvE,hET j hj']
          exact (hDis j hj').symm
        · rw [hET j hj',hET k hk']
          exact hd hj' hk' hne
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simpa [E] using hclB
        · rw [hET j hj]
          exact hcl j hj
      · intro j hj k hk hne x hx y hy hmx hmy
        have hj' : j = v ∨ j ∈ Y := Finset.mem_insert.mp hj
        have hk' : k = v ∨ k ∈ Y := Finset.mem_insert.mp hk
        have hvE : E v = B := by simp [E]
        rcases hj' with ej | hj' <;> rcases hk' with ek | hk'
        · exact (hne (ej.trans ek.symm)).elim
        · rw [ej,hvE] at hx
          rw [hET k hk'] at hy
          exact hBCross x y hx (hDT ▸ Finset.mem_biUnion.mpr ⟨k,hk',hy⟩) hmx
        · rw [ek,hvE] at hy
          rw [hET j hj'] at hx
          exact fun e => hBCross y x hy
            (hDT ▸ Finset.mem_biUnion.mpr ⟨j,hj',hx⟩) hmy e.symm
        · rw [hET j hj'] at hx
          rw [hET k hk'] at hy
          exact hcross j hj' k hk' hne x hx y hy hmx hmy
  exact aux W.card W (Finset.Subset.refl _) rfl


/-- The chordal hard-hole case, expressed by the hereditary existence of
simplicial vertices, when every unanchored hard hole is simplicial. -/
theorem conjecture180_witnesses_of_dist_le_four_of_simplicial_holes
    [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I : Finset V)
    (hI : G.IsIndepSet (I : Set V)) (hWn : (radius4W G r I).Nonempty)
    (hHer : ∀ T : Finset V, T ⊆ radius4W G r I → T.Nonempty →
      ∃ v ∈ T, radius4SimplicialOn G T v)
    (hMark : ∀ v ∈ radius4W G r I, (∀ u ∈ I, G.dist r u = 4 → ¬ G.Adj v u) →
      radius4SimplicialOn G (radius4W G r I) v) :
    RadiusFourWitnesses G r I := by
  classical
  rcases radius4_witnesses_or_nonempty_strict G hG r hr I hI hWn with h | ⟨K,hi,hk,hpin,hs,hn,hstr⟩
  · exact h
  let W := radius4W G r K
  let no (v : V) := ∀ u ∈ K, G.dist r u = 4 → ¬ G.Adj v u
  have marks (v : V) (hv : v ∈ W) (hno : no v) : radius4SimplicialOn G W v := by
    have hx : ∀ u ∈ I, G.dist r u = 4 → ¬ G.Adj v u := by
      intro u hu hu₄
      have h₄ : Even (G.dist r u) := by rw [hu₄]; decide
      exact hno u (Finset.mem_filter.mp (hpin (Finset.mem_filter.mpr ⟨hu,h₄⟩))).1 hu₄
    intro x hxw y hyw hn ex ey
    exact hMark v (hs hv) hx x (hs hxw) y (hs hyw) hn ex ey
  obtain ⟨Y,D,hY,hiY,hYD,hsep,hcl,hcross⟩ := simplicial_clique_partition_with_marked G W no
    (fun T hT hTn => hHer T (hT.trans hs) hTn) marks
  obtain ⟨B,T,dec,hp,hb,hle,ht,hbnd⟩ := radius4_witnesses_of_strict_clique_partition
    G hG r hr K Y hi hn hstr Y D hY hiY le_rfl hYD hsep hcl hcross
  exact ⟨B,T,dec,hpin.trans hp,hb,hle,ht,(Nat.add_le_add_right (Nat.add_le_add_left hk 1) _).trans hbnd⟩

/-- The chordal hard-hole case, expressed by the hereditary existence of
simplicial vertices, with no restriction on unanchored holes. -/
theorem conjecture180_witnesses_of_dist_le_four_of_chordal_holes
    [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I : Finset V)
    (hI : G.IsIndepSet (I : Set V)) (hWn : (radius4W G r I).Nonempty)
    (hHer : ∀ T : Finset V, T ⊆ radius4W G r I → T.Nonempty →
      ∃ v ∈ T, radius4SimplicialOn G T v) :
    RadiusFourWitnesses G r I := by
  classical
  rcases radius4_witnesses_or_nonempty_strict G hG r hr I hI hWn with h | ⟨K,hi,hk,hpin,hs,hn,hstr⟩
  · exact h
  let W := radius4W G r K
  obtain ⟨Y,D,hY,hiY,hYD,hsep,hcl,_⟩ := simplicial_clique_partition_with_marked G W
    (fun _ => False) (fun T hT hTn => hHer T (hT.trans hs) hTn)
    (fun _ _ h => h.elim)
  obtain ⟨B,T,dec,hp,hb,hle,ht,hbnd⟩ := radius4_witnesses_of_tight_clique_partition
    G hG r hr K Y hi hn hstr Y D hY hiY le_rfl hYD hsep hcl
  exact ⟨B,T,dec,hpin.trans hp,hb,hle,ht,(Nat.add_le_add_right (Nat.add_le_add_left hk 1) _).trans hbnd⟩


end WOWII180

#print axioms WOWII180.simplicial_clique_partition_with_marked

#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_simplicial_holes

#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_chordal_holes
