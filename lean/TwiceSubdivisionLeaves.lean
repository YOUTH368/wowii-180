/- SPDX-License-Identifier: MIT -/
import TwiceSubdivisionDomination

namespace WOWII180
open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- In a connected graph of order at least three, the nonleaves are a
connected dominating set. This applies in particular to a tree. -/
theorem connected_dominating_nonleaves
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (hN : 3 ≤ Fintype.card V) :
    IsConnectedDominating G
      ((Finset.univ.filter (fun x => G.degree x ≠ 1) : Finset V) : Set V) := by
  classical
  let D := Finset.univ.filter (fun x => G.degree x ≠ 1)
  have mem (x : V) : x ∈ D ↔ G.degree x ≠ 1 := by simp [D]
  have unique_neighbor (x : V) (hx : G.degree x = 1) (a b : V)
      (ha : G.Adj x a) (hb : G.Adj x b) : a = b := by
    obtain ⟨z,_,hz⟩ := degree_eq_one_iff_existsUnique_adj.mp hx
    exact (hz _ ha).trans (hz _ hb).symm
  have no_pair (x y : V) (e : G.Adj x y) (hx : G.degree x = 1)
      (hy : G.degree y = 1) : False := by
    have inv : ∀ {a b : V} (p : G.Walk a b), (a = x ∨ a = y) → (b = x ∨ b = y) := by
      intro a b p
      induction p with
      | nil => exact id
      | cons f _ ih =>
        rintro (h | h)
        · exact ih (Or.inr (unique_neighbor x hx _ y (h ▸ f) e))
        · exact ih (Or.inl (unique_neighbor y hy _ x (h ▸ f) e.symm))
    have hsub : (Finset.univ : Finset V) ⊆ {x,y} := by
      intro z _
      obtain ⟨p⟩ := hG x z
      simpa using inv p (Or.inl rfl)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_univ,Finset.card_pair e.ne] at hc
    omega
  have dom : ∀ x : V, x ∈ (D : Set V) ∨ ∃ y ∈ (D : Set V), G.Adj y x := by
    intro x
    by_cases hx : G.degree x = 1
    · obtain ⟨y,e,_⟩ := degree_eq_one_iff_existsUnique_adj.mp hx
      exact Or.inr ⟨y,(mem y).mpr (fun hy => no_pair x y e hx hy),e.symm⟩
    · exact Or.inl ((mem x).mpr hx)
  have hNonempty : Nonempty (D : Set V) := by
    obtain ⟨x⟩ := hG.nonempty
    rcases dom x with hx | ⟨y,hy,_⟩
    · exact ⟨⟨x,hx⟩⟩
    · exact ⟨⟨y,hy⟩⟩
  let _ : Nonempty (D : Set V) := hNonempty
  refine ⟨SimpleGraph.Connected.mk (hG.preconnected.induce_of_degree_eq_one ?_),dom⟩
  intro x hx a ha b hb
  have hdeg : G.degree x = 1 := by
    by_contra h
    exact hx ((mem x).mpr h)
  exact unique_neighbor x hdeg a b ha hb

/-- Every old spanning-tree leaf bound survives twice-subdividing an
actual edge, including when the old graph has just two vertices. -/
theorem twiceSplit_spanning_tree_leaf_lift
    (G : SimpleGraph V) (u v : V) (e : G.Adj u v)
    (T : SimpleGraph V) [DecidableRel T.Adj] (hle : T ≤ G) (hT : T.IsTree) :
    ∃ (T' : SimpleGraph (V ⊕ Bool)) (_ : DecidableRel T'.Adj),
      T' ≤ twiceSplit G u v ∧ T'.IsTree ∧
      ((Finset.univ : Finset V).filter (fun w => T.degree w = 1)).card ≤
        ((Finset.univ : Finset (V ⊕ Bool)).filter (fun w => T'.degree w = 1)).card := by
  classical
  let A := (Finset.univ : Finset V).filter (fun x => T.degree x = 1)
  change ∃ (T' : SimpleGraph (V ⊕ Bool)) (_ : DecidableRel T'.Adj), T' ≤ twiceSplit G u v ∧
    T'.IsTree ∧ A.card ≤ (Finset.univ.filter (fun w => T'.degree w = 1)).card
  by_cases hN : 3 ≤ Fintype.card V
  · let D := Finset.univ.filter (fun x => T.degree x ≠ 1)
    have hd := connected_dominating_nonleaves T hT.1 hN
    change IsConnectedDominating T (D : Set V) at hd
    have hD : IsConnectedDominating G (D : Set V) :=
      ⟨hd.1.mono (fun _ _ e => hle e),fun x => (hd.2 x).imp id
        (fun ⟨y,hy,e⟩ => ⟨y,hy,hle e⟩)⟩
    obtain ⟨T',dec,hT',ht',hL⟩ := twiceSplit_leaves_of_connected_dominating G u v D hD
    have hDS : D = Finset.univ \ A := by ext x; simp [D,A]
    have hCard : D.card = Fintype.card V - A.card := by
      rw [hDS,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]
    have hA : A.card ≤ Fintype.card V := by simpa using Finset.card_le_univ A
    exact ⟨T',dec,hT',ht',by omega⟩
  · have hle2 : Fintype.card V ≤ 2 := by omega
    have cover : (Finset.univ : Finset V) = {u,v} := by
      symm
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rwa [Finset.card_univ,Finset.card_pair e.ne]
    have hUV (x : V) : x = u ∨ x = v := by
      have hx := Finset.mem_univ x
      rw [cover] at hx
      simpa using hx
    let H := twiceSplit G u v
    let D : Finset (V ⊕ Bool) := (∅ : Finset V).disjSum (Finset.univ : Finset Bool)
    have hflag (b : Bool) : Sum.inr b ∈ D := by simp [D]
    let a : (D : Set (V ⊕ Bool)) := ⟨.inr false,hflag false⟩
    let b : (D : Set (V ⊕ Bool)) := ⟨.inr true,hflag true⟩
    have ab : (H.induce (D : Set (V ⊕ Bool))).Adj a b := by change false ≠ true; decide
    have : Nonempty (D : Set (V ⊕ Bool)) := ⟨a⟩
    have picks (x : (D : Set (V ⊕ Bool))) : x = a ∨ x = b := by
      obtain ⟨x,hx⟩ := x
      cases x with
      | inl x => simp [D] at hx
      | inr c => cases c <;> simp [a,b]
    have hD : IsConnectedDominating H (D : Set (V ⊕ Bool)) := by
      refine ⟨SimpleGraph.Connected.mk (fun x y => ?_),?_⟩
      · rcases picks x with rfl | rfl <;> rcases picks y with rfl | rfl
        · exact Reachable.rfl
        · exact ab.reachable
        · exact ab.symm.reachable
        · exact Reachable.rfl
      · rintro (x | c)
        · rcases hUV x with rfl | rfl
          · exact Or.inr ⟨.inr false,hflag false,by rfl⟩
          · exact Or.inr ⟨.inr true,hflag true,by rfl⟩
        · exact Or.inl (hflag c)
    obtain ⟨T',dec,hT',ht',hL⟩ := spanning_tree_leaf_card_ge_compl H D hD
    have hd : D.card = 2 := by simp [D]
    rw [Fintype.card_sum,Fintype.card_bool,hd] at hL
    have hA := Finset.card_le_univ A
    exact ⟨T',dec,hT',ht',by omega⟩


/-- With spanning-tree transport supplied by the subdivision theorem,
only distance parity is needed for the fixed-root #180 transfer. -/
theorem twiceSplit_transfer_of_parity
    (G : SimpleGraph V) (u v : V) (e : G.Adj u v)
    (hG : subdivisionWitnesses G) (p : V ⊕ Bool → V)
    (hOld : ∀ r x, Even ((twiceSplit G u v).dist r (Sum.inl x)) ↔ Even (G.dist (p r) x))
    (hNew : ∀ r, ∃ b : Bool, ∀ c, Even ((twiceSplit G u v).dist r (Sum.inr c)) ↔ c = b) :
    subdivisionWitnesses (twiceSplit G u v) :=
  twiceSplit_transfer_of_parity_and_trees G u v e hG p hOld hNew
    (twiceSplit_spanning_tree_leaf_lift G u v e)

end WOWII180

#print axioms WOWII180.connected_dominating_nonleaves
#print axioms WOWII180.twiceSplit_spanning_tree_leaf_lift
#print axioms WOWII180.twiceSplit_transfer_of_parity
