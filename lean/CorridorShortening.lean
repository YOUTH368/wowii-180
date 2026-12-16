/- SPDX-License-Identifier: MIT -/
import CorridorSetTransport

namespace WOWII180
open SimpleGraph

variable {V W : Type*} [Fintype V] [Fintype W]

/-- Relabel a spanning tree without changing its number of leaves. -/
theorem iso_spanning_tree_transport {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (T : SimpleGraph V) [DecidableRel T.Adj]
    (hle : T ≤ G) (hT : T.IsTree) :
    ∃ (T' : SimpleGraph W) (_ : DecidableRel T'.Adj), T' ≤ H ∧ T'.IsTree ∧
      ((Finset.univ : Finset W).filter (fun w => T'.degree w = 1)).card =
      ((Finset.univ : Finset V).filter (fun w => T.degree w = 1)).card := by
  classical
  let T' := T.comap e.symm.toEquiv
  let dec : DecidableRel T'.Adj := Classical.decRel _
  let g : T ≃g T' := (SimpleGraph.Iso.comap e.symm.toEquiv T).symm
  have hd (x : V) : T.degree x = T'.degree (g x) := by
    rw [← T.card_neighborSet_eq_degree, ← T'.card_neighborSet_eq_degree]
    exact Fintype.card_congr (g.mapNeighborSet x)
  have hle' : T' ≤ H := by
    intro x y h
    change T.Adj (e.symm x) (e.symm y) at h
    exact e.symm.map_rel_iff.mp (hle h)
  refine ⟨T',dec,hle',g.isTree_iff.mp hT,?_⟩
  symm
  apply Finset.card_bij (fun x _ => g x)
  · intro x hx
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and,← hd x] using hx
  · intro x _ y _ h
    exact g.injective h
  · intro y hy
    obtain ⟨x,rfl⟩ := g.surjective y
    refine ⟨x,?_,rfl⟩
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and,← hd x] using hy

/-- A two-step corridor extension never loses attainable spanning-tree leaves. -/
theorem corridor_spanning_tree_lift_two (G : SimpleGraph V) (u v : V) (n : ℕ)
    (huv : u ≠ v) (T : SimpleGraph (V ⊕ Fin (n+1))) [DecidableRel T.Adj]
    (hle : T ≤ corridor G u v n) (hT : T.IsTree) :
    ∃ (S : SimpleGraph (V ⊕ Fin (n+2+1))) (_ : DecidableRel S.Adj),
      S ≤ corridor G u v (n+2) ∧ S.IsTree ∧
      ((Finset.univ : Finset (V ⊕ Fin (n+1))).filter (fun w => T.degree w = 1)).card ≤
      ((Finset.univ : Finset (V ⊕ Fin (n+2+1))).filter (fun w => S.degree w = 1)).card := by
  classical
  have hEdge : (corridor G u v n).Adj (.inl u) (.inr ⟨0,by omega⟩) :=
    Or.inl ⟨rfl,rfl⟩
  obtain ⟨T',dec,hT'le,hT'tree,hL⟩ := twiceSplit_spanning_tree_leaf_lift
    (corridor G u v n) _ _ hEdge T hle hT
  obtain ⟨S,decS,hSle,hStree,hSL⟩ :=
    @iso_spanning_tree_transport _ _ _ _ _ _ (corridorSplitIso G u v n huv) T' dec hT'le hT'tree
  exact ⟨S,decS,hSle,hStree,by omega⟩

theorem corridor_spanning_tree_lift_four (G : SimpleGraph V) (u v : V) (n : ℕ)
    (huv : u ≠ v) (T : SimpleGraph (V ⊕ Fin (n+1))) [DecidableRel T.Adj]
    (hle : T ≤ corridor G u v n) (hT : T.IsTree) :
    ∃ (S : SimpleGraph (V ⊕ Fin (n+4+1))) (_ : DecidableRel S.Adj),
      S ≤ corridor G u v (n+4) ∧ S.IsTree ∧
      ((Finset.univ : Finset (V ⊕ Fin (n+1))).filter (fun w => T.degree w = 1)).card ≤
      ((Finset.univ : Finset (V ⊕ Fin (n+4+1))).filter (fun w => S.degree w = 1)).card := by
  obtain ⟨T',dec,hT'le,hT'tree,hL⟩ := corridor_spanning_tree_lift_two G u v n huv T hle hT
  obtain ⟨S,decS,hSle,hStree,hSL⟩ :=
    @corridor_spanning_tree_lift_two _ _ G u v (n+2) huv T' dec hT'le hT'tree
  exact ⟨S,decS,hSle,hStree,hL.trans hSL⟩

/-- Full fixed-root witness transfer for long-corridor extension by four.
This is stronger than transfer of the maximum-parameter inequality. -/
theorem corridor_subdivisionWitnesses_grow_four (G : SimpleGraph V) (u v : V) (n : ℕ)
    (hG : G.Connected) (huv : u ≠ v) (hd : G.dist u v ≤ n)
    (hshort : subdivisionWitnesses (corridor G u v n)) :
    subdivisionWitnesses (corridor G u v (n+4)) := by
  classical
  intro b J hJ
  obtain ⟨a,ha⟩ := corridor_match_new_root G u v n hG hd b
  obtain ⟨I,hI,hIcard⟩ := corridor_indep_pullback_four G u v n huv J hJ
  obtain ⟨B,T,dec,hB,hTle,hT,hbudget⟩ := hshort a I hI
  obtain ⟨D,hD,hDcard⟩ := corridor_bipartite_lift_four G u v n huv B hB
  obtain ⟨S,decS,hSle,hS,hL⟩ :=
    @corridor_spanning_tree_lift_four _ _ G u v n huv T dec hTle hT
  have hEven (m : ℕ) (r : V ⊕ Fin (m+1)) :
      ((Finset.univ : Finset (V ⊕ Fin (m+1))).filter
        (fun w => Even ((corridor G u v m).dist r w))).card =
      corridorEvenCount G u v m r := by
    unfold corridorEvenCount
    congr 1
    ext w
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Nat.even_iff]
  refine ⟨D,S,decS,hD,hSle,hS,?_⟩
  rw [hEven] at hbudget
  rw [hEven,ha,hDcard]
  omega

end WOWII180

#print axioms WOWII180.corridor_spanning_tree_lift_four
#print axioms WOWII180.corridor_subdivisionWitnesses_grow_four
