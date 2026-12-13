/- SPDX-License-Identifier: MIT -/
import RadiusFourForest

namespace WOWII180
open SimpleGraph

variable {V : Type*}

/-- With one optional exceptional label on the second side, choose a low-cost
retained set meeting every demand that both candidate sides meet. A unit can
only be needed when the first side is larger by exactly one. -/
theorem parent_block_one_exception [DecidableEq V]
    (A B E : Finset V) (hAB : Disjoint A B) (hE : E ⊆ A) (hEc : E.card ≤ 1) :
    ∃ P : Finset V, P ⊆ A ∪ B ∧ (P = A ∨ P = B ∪ E) ∧
      P.card ≤ ((A ∪ B) \ P).card + (if A.card = B.card + 1 then E.card else 0) := by
  classical
  have hU := Finset.card_union_of_disjoint hAB
  by_cases hab : A.card ≤ B.card
  · have hsub : A ⊆ A ∪ B := Finset.subset_union_left
    have hC := Finset.card_sdiff_add_card_eq_card hsub
    exact ⟨A,hsub,Or.inl rfl,by omega⟩
  · have hsub : B ∪ E ⊆ A ∪ B := Finset.union_subset
      Finset.subset_union_right (hE.trans Finset.subset_union_left)
    have hC := Finset.card_sdiff_add_card_eq_card hsub
    have hB := Finset.card_union_le B E
    refine ⟨B ∪ E,hsub,Or.inr rfl,?_⟩
    split <;> omega

/-- If every pivot can attach to either candidate side of the active parents,
one optional extra label handles a closing edge. Taking E empty recovers the
zero-extra-cost case, including an alternating even cycle of parent pairs. -/
theorem conjecture180_witnesses_of_dist_le_four_of_parent_block
    [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I X Y A B E : Finset V)
    (hI : G.IsIndepSet (I : Set V))
    (hY : Y ⊆ radius4W G r I) (hiY : G.IsIndepSet (Y : Set V))
    (hAB : Disjoint A B) (hE : E ⊆ A) (hEc : E.card ≤ 1)
    (hPar : A ∪ B ⊆ radius4U G r I)
    (hXn : X.Nonempty)
    (hCover : ∀ w ∈ radius4W G r I, w ∈ X ∨ ∃ x ∈ X, G.Adj x w)
    (hDemand : ∀ p ∈ A ∪ B, ∃ x ∈ X, G.Adj x p)
    (hA : ∀ x ∈ X, ∃ p ∈ A, G.Adj p x)
    (hB : ∀ x ∈ X, ∃ p ∈ B ∪ E, G.Adj p x)
    (hBudget : X.card + (if A.card = B.card + 1 then E.card else 0) ≤ Y.card) :
    ∃ (B : Finset V) (T : SimpleGraph V) (_ : DecidableRel T.Adj),
      I.filter (fun v => Even (G.dist r v)) ⊆ B ∧
      (G.induce (B : Set V)).IsBipartite ∧ T ≤ G ∧ T.IsTree ∧
      1 + I.card + (Finset.univ.filter (fun v => Even (G.dist r v))).card ≤
        (Finset.univ.filter (fun v => T.degree v = 1)).card + B.card := by
  classical
  obtain ⟨P,hPL,hside,hC⟩ := parent_block_one_exception A B E hAB hE hEc
  let O := (A ∪ B) \ P
  have hOU : O ⊆ radius4U G r I := Finset.sdiff_subset.trans hPar
  have hPO : P ⊆ radius4U G r I \ O := by
    intro p hp
    exact Finset.mem_sdiff.mpr ⟨hPar (hPL hp),fun ho => (Finset.mem_sdiff.mp ho).2 hp⟩
  have hAttach (x : V) (hx : x ∈ X) : ∃ p ∈ P, G.Adj p x := by
    rcases hside with h | h
    · rw [h]
      exact hA x hx
    · rw [h]
      exact hB x hx
  have hLive : r ∉ I → (radius4U G r I \ O).Nonempty := by
    intro _
    obtain ⟨x,hx⟩ := hXn
    obtain ⟨p,hp,_⟩ := hAttach x hx
    exact ⟨p,hPO hp⟩
  have hO : ∀ u ∈ O, ∃ x ∈ X, G.Adj x u :=
    fun u hu => hDemand u (Finset.mem_sdiff.mp hu).1
  have hF : ∀ y : (X : Set V), ∃ x : (X : Set V),
      (G.induce (X : Set V)).Reachable y x ∧
        ∃ z ∈ radius4Q G r I ∪ radius4J G r I ∪ P, G.Adj z x.1 := by
    intro y
    obtain ⟨p,hp,e⟩ := hAttach y.1 y.2
    exact ⟨y,Reachable.rfl,p,Finset.mem_union_right _ hp,e⟩
  have hW : ∀ w ∈ radius4W G r I, w ∈ X ∨
        ∃ z ∈ radius4Q G r I ∪ radius4J G r I ∪ P ∪ X, G.Adj z w := by
    intro w hw
    rcases hCover w hw with h | ⟨x,hx,e⟩
    · exact Or.inl h
    · exact Or.inr ⟨x,Finset.mem_union_right _ hx,e⟩
  change P.card ≤ O.card + (if A.card = B.card + 1 then E.card else 0) at hC
  exact conjecture180_witnesses_of_dist_le_four_of_repair_or_root_mem G hG r hr I O P X Y
    hI hOU hPO hO hLive hF hW hY hiY (by omega)


/-- Choose covers in disjoint active parent blocks. The surcharge is summed
only over the blocks in which a one-point exception can actually cost one. -/
theorem parent_blocks_one_exception {K : Type*} [DecidableEq V]
    (cs : Finset K) (A B E : K → Finset V)
    (hSep : (cs : Set K).PairwiseDisjoint (fun j => A j ∪ B j))
    (hAB : ∀ j ∈ cs, Disjoint (A j) (B j))
    (hE : ∀ j ∈ cs, E j ⊆ A j) (hEc : ∀ j ∈ cs, (E j).card ≤ 1) :
    ∃ P O : Finset V, P ⊆ cs.biUnion (fun j => A j ∪ B j) ∧
      O ⊆ cs.biUnion (fun j => A j ∪ B j) ∧ Disjoint P O ∧
      (∀ j ∈ cs, A j ⊆ P ∨ B j ∪ E j ⊆ P) ∧
      P.card ≤ O.card + ∑ j ∈ cs, (if (A j).card = (B j).card + 1 then (E j).card else 0) := by
  classical
  have localCover (j : K) (hj : j ∈ cs) := parent_block_one_exception
    (A j) (B j) (E j) (hAB j hj) (hE j hj) (hEc j hj)
  choose p hsub hchoice hcard using localCover
  let Pj (j : K) : Finset V := if hj : j ∈ cs then p j hj else ∅
  let Oj (j : K) : Finset V := (A j ∪ B j) \ Pj j
  have hsubP (j : K) (hj : j ∈ cs) : Pj j ⊆ A j ∪ B j := by
    simpa [Pj,hj] using hsub j hj
  have hsubO (j : K) : Oj j ⊆ A j ∪ B j := Finset.sdiff_subset
  let P := cs.biUnion Pj
  let O := cs.biUnion Oj
  have hUnion (C : K → Finset V) (h : ∀ j ∈ cs, C j ⊆ A j ∪ B j) :
      cs.biUnion C ⊆ cs.biUnion (fun j => A j ∪ B j) := by
    intro x hx
    obtain ⟨j,hj,hx⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨j,hj,h j hj hx⟩
  have hdO : (cs : Set K).PairwiseDisjoint Oj := by
    intro j hj k hk hne
    exact (hSep hj hk hne).mono (hsubO j) (hsubO k)
  refine ⟨P,O,hUnion _ hsubP,hUnion _ (fun j _ => hsubO j),?_,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro x hp ho
    obtain ⟨j,hj,hp⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨k,hk,ho⟩ := Finset.mem_biUnion.mp ho
    by_cases he : j = k
    · subst k
      exact (Finset.mem_sdiff.mp ho).2 hp
    · exact Finset.disjoint_left.mp (hSep hj hk he) (hsubP j hj hp) (hsubO k ho)
  · intro j hj
    have h : Pj j ⊆ P := fun _ hx => Finset.mem_biUnion.mpr ⟨j,hj,hx⟩
    have hc : Pj j = A j ∨ Pj j = B j ∪ E j := by simpa [Pj,hj] using hchoice j hj
    rcases hc with he | he
    · exact Or.inl (he ▸ h)
    · exact Or.inr (he ▸ h)
  · have hp := Finset.card_biUnion_le (s := cs) (t := Pj)
    change P.card ≤ _
    rw [show O = cs.biUnion Oj from rfl,Finset.card_biUnion hdO,← Finset.sum_add_distrib]
    refine hp.trans (Finset.sum_le_sum fun j hj => ?_)
    simpa [Pj,Oj,hj] using hcard j hj
/-- Parent choices need only attach a pivot's connected component,
not every pivot individually. A closing pivot can therefore reach a
covered pivot without paying for an additional parent. -/
theorem conjecture180_witnesses_of_dist_le_four_of_connected_parent_blocks
    {K : Type*} [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I X Y : Finset V)
    (cs : Finset K) (A B E : K → Finset V)
    (hI : G.IsIndepSet (I : Set V))
    (hY : Y ⊆ radius4W G r I) (hiY : G.IsIndepSet (Y : Set V))
    (hSep : (cs : Set K).PairwiseDisjoint (fun j => A j ∪ B j))
    (hAB : ∀ j ∈ cs, Disjoint (A j) (B j))
    (hE : ∀ j ∈ cs, E j ⊆ A j) (hEc : ∀ j ∈ cs, (E j).card ≤ 1)
    (hPar : cs.biUnion (fun j => A j ∪ B j) ⊆ radius4U G r I)
    (hXn : X.Nonempty)
    (hCover : ∀ w ∈ radius4W G r I, w ∈ X ∨ ∃ x ∈ X, G.Adj x w)
    (hDemand : ∀ p ∈ cs.biUnion (fun j => A j ∪ B j), ∃ x ∈ X, G.Adj x p)
    (hSides : ∀ x : (X : Set V), ∃ j ∈ cs,
      (∃ y : (X : Set V), (G.induce (X : Set V)).Reachable x y ∧
        ∃ p ∈ A j, G.Adj p y.1) ∧
      (∃ y : (X : Set V), (G.induce (X : Set V)).Reachable x y ∧
        ∃ p ∈ B j ∪ E j, G.Adj p y.1))
    (hBudget : X.card + ∑ j ∈ cs,
      (if (A j).card = (B j).card + 1 then (E j).card else 0) ≤ Y.card) :
    ∃ (B : Finset V) (T : SimpleGraph V) (_ : DecidableRel T.Adj),
      I.filter (fun v => Even (G.dist r v)) ⊆ B ∧
      (G.induce (B : Set V)).IsBipartite ∧ T ≤ G ∧ T.IsTree ∧
      1 + I.card + (Finset.univ.filter (fun v => Even (G.dist r v))).card ≤
        (Finset.univ.filter (fun v => T.degree v = 1)).card + B.card := by
  classical
  obtain ⟨P,O,hPL,hOL,hPO,hside,hC⟩ := parent_blocks_one_exception
    cs A B E hSep hAB hE hEc
  have hOU : O ⊆ radius4U G r I := hOL.trans hPar
  have hPO' : P ⊆ radius4U G r I \ O := by
    intro p hp
    exact Finset.mem_sdiff.mpr ⟨hPar (hPL hp),fun ho => (Finset.disjoint_left.mp hPO) hp ho⟩
  have hAttach (x : (X : Set V)) : ∃ y : (X : Set V),
      (G.induce (X : Set V)).Reachable x y ∧ ∃ p ∈ P, G.Adj p y.1 := by
    obtain ⟨j,hj,ha,hb⟩ := hSides x
    rcases hside j hj with h | h
    · obtain ⟨y,hr,p,hp,e⟩ := ha
      exact ⟨y,hr,p,h hp,e⟩
    · obtain ⟨y,hr,p,hp,e⟩ := hb
      exact ⟨y,hr,p,h hp,e⟩
  have hLive : r ∉ I → (radius4U G r I \ O).Nonempty := by
    intro _
    obtain ⟨x,hx⟩ := hXn
    obtain ⟨_,_,p,hp,_⟩ := hAttach ⟨x,hx⟩
    exact ⟨p,hPO' hp⟩
  have hO : ∀ u ∈ O, ∃ x ∈ X, G.Adj x u :=
    fun u hu => hDemand u (hOL hu)
  have hF : ∀ y : (X : Set V), ∃ x : (X : Set V),
      (G.induce (X : Set V)).Reachable y x ∧
        ∃ z ∈ radius4Q G r I ∪ radius4J G r I ∪ P, G.Adj z x.1 := by
    intro y
    obtain ⟨x,hr,p,hp,e⟩ := hAttach y
    exact ⟨x,hr,p,Finset.mem_union_right _ hp,e⟩
  have hW : ∀ w ∈ radius4W G r I, w ∈ X ∨
        ∃ z ∈ radius4Q G r I ∪ radius4J G r I ∪ P ∪ X, G.Adj z w := by
    intro w hw
    rcases hCover w hw with h | ⟨x,hx,e⟩
    · exact Or.inl h
    · exact Or.inr ⟨x,Finset.mem_union_right _ hx,e⟩
  exact conjecture180_witnesses_of_dist_le_four_of_repair_or_root_mem G hG r hr I O P X Y
    hI hOU hPO' hO hLive hF hW hY hiY (by omega)


/-- The block criterion combines disjoint alternating parent blocks, with
one optional closing label per block. -/
theorem conjecture180_witnesses_of_dist_le_four_of_parent_blocks
    {K : Type*} [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I X Y : Finset V)
    (cs : Finset K) (A B E : K → Finset V)
    (hI : G.IsIndepSet (I : Set V))
    (hY : Y ⊆ radius4W G r I) (hiY : G.IsIndepSet (Y : Set V))
    (hSep : (cs : Set K).PairwiseDisjoint (fun j => A j ∪ B j))
    (hAB : ∀ j ∈ cs, Disjoint (A j) (B j))
    (hE : ∀ j ∈ cs, E j ⊆ A j) (hEc : ∀ j ∈ cs, (E j).card ≤ 1)
    (hPar : cs.biUnion (fun j => A j ∪ B j) ⊆ radius4U G r I)
    (hXn : X.Nonempty)
    (hCover : ∀ w ∈ radius4W G r I, w ∈ X ∨ ∃ x ∈ X, G.Adj x w)
    (hDemand : ∀ p ∈ cs.biUnion (fun j => A j ∪ B j), ∃ x ∈ X, G.Adj x p)
    (hSides : ∀ x ∈ X, ∃ j ∈ cs,
      (∃ p ∈ A j, G.Adj p x) ∧ (∃ p ∈ B j ∪ E j, G.Adj p x))
    (hBudget : X.card + ∑ j ∈ cs,
      (if (A j).card = (B j).card + 1 then (E j).card else 0) ≤ Y.card) :
    ∃ (B : Finset V) (T : SimpleGraph V) (_ : DecidableRel T.Adj),
      I.filter (fun v => Even (G.dist r v)) ⊆ B ∧
      (G.induce (B : Set V)).IsBipartite ∧ T ≤ G ∧ T.IsTree ∧
      1 + I.card + (Finset.univ.filter (fun v => Even (G.dist r v))).card ≤
        (Finset.univ.filter (fun v => T.degree v = 1)).card + B.card := by
  apply conjecture180_witnesses_of_dist_le_four_of_connected_parent_blocks
    G hG r hr I X Y cs A B E hI hY hiY hSep hAB hE hEc hPar hXn hCover hDemand
    _ hBudget
  intro x
  obtain ⟨j,hj,ha,hb⟩ := hSides x.1 x.2
  exact ⟨j,hj,⟨x,Reachable.rfl,ha⟩,⟨x,Reachable.rfl,hb⟩⟩


/-- An alternating odd parent cycle needs no extra parent if its
closing pivot is adjacent to a different pivot in the repair set. This
certificate also allows any two sides of unequal size with the same
cover properties. -/
theorem conjecture180_witnesses_of_dist_le_four_of_connected_closing_pivot
    [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I X Y A B : Finset V)
    (hI : G.IsIndepSet (I : Set V))
    (hY : Y ⊆ radius4W G r I) (hiY : G.IsIndepSet (Y : Set V))
    (hAB : Disjoint A B) (hPar : A ∪ B ⊆ radius4U G r I)
    (hCover : ∀ w ∈ radius4W G r I, w ∈ X ∨ ∃ x ∈ X, G.Adj x w)
    (hDemand : ∀ p ∈ A ∪ B, ∃ x ∈ X, G.Adj x p)
    (c : V) (hc : c ∈ X) (d : V) (hd : d ∈ X) (e : G.Adj c d)
    (hA : ∀ x ∈ X, ∃ p ∈ A, G.Adj p x)
    (hB : ∀ x ∈ X, x ≠ c → ∃ p ∈ B, G.Adj p x)
    (hBudget : X.card ≤ Y.card) :
    ∃ (B : Finset V) (T : SimpleGraph V) (_ : DecidableRel T.Adj),
      I.filter (fun v => Even (G.dist r v)) ⊆ B ∧
      (G.induce (B : Set V)).IsBipartite ∧ T ≤ G ∧ T.IsTree ∧
      1 + I.card + (Finset.univ.filter (fun v => Even (G.dist r v))).card ≤
        (Finset.univ.filter (fun v => T.degree v = 1)).card + B.card := by
  classical
  refine conjecture180_witnesses_of_dist_le_four_of_connected_parent_blocks
    G hG r hr I X Y ({()} : Finset Unit) (fun _ => A) (fun _ => B) (fun _ => ∅)
    hI hY hiY ?_ (fun _ _ => hAB) (by simp) (by simp)
    (by simpa using hPar) ⟨c,hc⟩ hCover (by simpa using hDemand) ?_ ?_
  · intro j _ k _ hne
    exact (hne (Subsingleton.elim j k)).elim
  · intro x
    refine ⟨(), by simp, ⟨x, Reachable.rfl, hA x.1 x.2⟩, ?_⟩
    by_cases he : x.1 = c
    · let y : (X : Set V) := ⟨d, hd⟩
      have ea : (G.induce (X : Set V)).Adj x y := by
        change G.Adj x.1 d
        simpa only [he] using e
      exact ⟨y, ea.reachable, by simpa using hB d hd e.ne.symm⟩
    · exact ⟨x, Reachable.rfl, by simpa using hB x.1 x.2 he⟩
  · simpa using hBudget

end WOWII180

#print axioms WOWII180.parent_block_one_exception
#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_parent_block

#print axioms WOWII180.parent_blocks_one_exception
#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_parent_blocks

#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_connected_parent_blocks

#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_connected_closing_pivot
