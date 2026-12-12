/-
SPDX-License-Identifier: MIT
Connected domination and spanning-tree leaves in WOWII #180.
-/
import Section50
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace WOWII180

open SimpleGraph

variable {V : Type*}

/-- A connected dominating set can be made the core of a connected
spanning subgraph, with a unique chosen neighbor for every other vertex. -/
theorem connected_leaf_core_subgraph (G : SimpleGraph V) {S : Set V}
    (hS : IsConnectedDominating G S) :
    ∃ (H : SimpleGraph V) (f : V → V), H ≤ G ∧ H.Connected ∧
      ∀ v ∉ S, H.Adj v (f v) ∧ ∀ u, H.Adj v u → u = f v := by
  classical
  have choose (v : V) (hv : v ∉ S) : ∃ u ∈ S, G.Adj v u := by
    obtain ⟨u, hu, e⟩ := (hS.2 v).resolve_left hv
    exact ⟨u, hu, e.symm⟩
  let f (v : V) := if hv : v ∉ S then (choose v hv).choose else v
  have hf (v : V) (hv : v ∉ S) : f v ∈ S ∧ G.Adj v (f v) := by
    simpa only [f, dif_pos hv] using (choose v hv).choose_spec
  let H : SimpleGraph V := {
    Adj := fun a b => G.Adj a b ∧
      ((a ∈ S ∧ b ∈ S) ∨ (a ∉ S ∧ b = f a) ∨ (b ∉ S ∧ a = f b))
    symm := ⟨by
      intro a b h
      refine ⟨h.1.symm, ?_⟩
      rcases h.2 with h' | h' | h'
      · exact Or.inl h'.symm
      · exact Or.inr (Or.inr h')
      · exact Or.inr (Or.inl h')⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have hEdge (v : V) (hv : v ∉ S) : H.Adj v (f v) :=
    ⟨(hf v hv).2, Or.inr (Or.inl ⟨hv, rfl⟩)⟩
  let inc : G.induce S →g H :=
    ⟨Subtype.val, fun {a b} e => ⟨e, Or.inl ⟨a.2, b.2⟩⟩⟩
  obtain ⟨r⟩ := hS.1.nonempty
  have hr (v : V) : H.Reachable r.1 v := by
    by_cases hv : v ∈ S
    · exact (hS.1 r ⟨v, hv⟩).map inc
    · exact ((hS.1 r ⟨f v, (hf v hv).1⟩).map inc).trans (hEdge v hv).symm.reachable
  have : Nonempty V := ⟨r.1⟩
  refine ⟨H, f, fun _ _ e => e.1, SimpleGraph.Connected.mk
    (fun v u => (hr v).symm.trans (hr u)), fun v hv => ⟨hEdge v hv, ?_⟩⟩
  intro u e
  rcases e.2 with h | h | h
  · exact (hv h.1).elim
  · exact h.2
  · exact (hv (h.2.symm ▸ (hf u h.1).1)).elim

/-- All vertices outside a connected dominating set can be leaves of one
spanning tree. This assertion is stated in terms of adjacency. -/
theorem spanning_tree_with_leaves_outside (G : SimpleGraph V) {S : Set V}
    (hS : IsConnectedDominating G S) :
    ∃ (T : SimpleGraph V), T ≤ G ∧ T.IsTree ∧
      ∀ v ∉ S, ∃ u, T.Adj v u ∧ ∀ w, T.Adj v w → w = u := by
  obtain ⟨H, f, hHG, hH, h⟩ := connected_leaf_core_subgraph G hS
  obtain ⟨T, hTH, hT⟩ := hH.exists_isTree_le
  refine ⟨T, hTH.trans hHG, hT, ?_⟩
  intro v hv
  have reach : ∀ {w : V}, v ≠ w → T.Reachable v w → ∃ u, T.Adj v u := by
    intro w hne hp
    obtain ⟨p⟩ := hp
    cases p with
    | nil => exact (hne rfl).elim
    | @cons _ u _ e _ => exact ⟨u, e⟩
  obtain ⟨r⟩ := hS.1.nonempty
  obtain ⟨u, hu⟩ := reach (fun e => hv (e.symm ▸ r.2)) (hT.1 v r.1)
  refine ⟨u, hu, fun w hw => ?_⟩
  exact ((h v hv).2 w (hTH hw)).trans (((h v hv).2 u (hTH hu)).symm)

/-- A connected dominating set of size d gives one spanning tree with
at least n−d degree-one vertices. -/
theorem spanning_tree_leaf_card_ge_compl [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (D : Finset V) (hD : IsConnectedDominating G (D : Set V)) :
    ∃ (T : SimpleGraph V) (_ : DecidableRel T.Adj), T ≤ G ∧ T.IsTree ∧
      Fintype.card V - D.card ≤ (Finset.univ.filter (fun v => T.degree v = 1)).card := by
  classical
  obtain ⟨T, hTG, hT, h⟩ := spanning_tree_with_leaves_outside G hD
  let i : DecidableRel T.Adj := Classical.decRel _
  let _ : DecidableRel T.Adj := i
  refine ⟨T, i, hTG, hT, ?_⟩
  have hsub : Finset.univ \ D ⊆ Finset.univ.filter (fun v => T.degree v = 1) := by
    intro v hv
    obtain ⟨u, hu, uniq⟩ := h v (Finset.mem_sdiff.mp hv).2
    have hU : T.neighborFinset v = {u} := by
      ext w
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      exact ⟨uniq w, fun e => e.symm ▸ hu⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [SimpleGraph.degree, hU, Finset.card_singleton]
  have hCard := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ] at hCard
  exact hCard

/-- Turn the unrooted paid budget into the original additive leaf and
bipartite witness bound, for a fixed root parity and independent set. -/
theorem additive_leaf_bound_of_unrooted_budget [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (I : Finset V)
    (hI : G.IsIndepSet (I : Set V)) (A : V → Prop) [DecidablePred A]
    (paid : V → Prop) [DecidablePred paid] (hp : ∀ v, paid v ↔ A v ∨ v ∈ I)
    (hb : ∃ B : Finset V, I.filter A ⊆ B ∧ (G.induce (B : Set V)).IsBipartite ∧
      ∃ D : Finset V, (D.filter paid).card ≤ B.card - 1 - (I.filter A).card ∧
        IsConnectedDominating G (D : Set V)) :
    ∃ (B : Finset V) (T : SimpleGraph V) (_ : DecidableRel T.Adj),
      I.filter A ⊆ B ∧ (G.induce (B : Set V)).IsBipartite ∧ T ≤ G ∧ T.IsTree ∧
      1 + I.card + (Finset.univ.filter A).card ≤
        (Finset.univ.filter (fun v => T.degree v = 1)).card + B.card := by
  classical
  let S := I.filter A
  let E := Finset.univ.filter A
  let P := Finset.univ.filter paid
  let F := Finset.univ.filter (fun v => ¬ paid v)
  have hSI : S ⊆ I := Finset.filter_subset _ _
  have hS : G.IsIndepSet (S : Set V) := hI.mono hSI
  obtain ⟨B₀, hSB₀, hbip₀, D, hc, hD⟩ := hb
  have large : ∃ B : Finset V, B₀ ⊆ B ∧ S.card < B.card ∧ (G.induce (B : Set V)).IsBipartite := by
    by_cases ht : S.card < B₀.card
    · exact ⟨B₀, Finset.Subset.rfl, ht, hbip₀⟩
    · have heq : S = B₀ := Finset.eq_of_subset_of_card_le hSB₀ (by omega)
      have hsproper : ∃ v, v ∉ S := by
        by_contra! hall
        obtain ⟨u, v, hne⟩ := exists_pair_ne V
        have reach : ∀ {w : V}, u ≠ w → G.Reachable u w → ∃ z, G.Adj u z := by
          intro w huw hr
          obtain ⟨p⟩ := hr
          cases p with
          | nil => exact (huw rfl).elim
          | @cons _ z _ e _ => exact ⟨z, e⟩
        obtain ⟨z, hz⟩ := reach hne (hG u v)
        exact hS (hall u) (hall z) hz.ne hz
      obtain ⟨v, hv⟩ := hsproper
      let Q : Finset V := {v}
      have hQ : G.IsIndepSet (Q : Set V) := by
        intro x hx y hy hne
        have hx' : x = v := Finset.mem_singleton.mp hx
        have hy' : y = v := Finset.mem_singleton.mp hy
        exact (hne (hx'.trans hy'.symm)).elim
      have hd : Disjoint S Q := Finset.disjoint_left.mpr (by
        intro x hx hy
        exact hv ((Finset.mem_singleton.mp hy) ▸ hx))
      refine ⟨S ∪ Q, heq ▸ Finset.subset_union_left, ?_,
        bipartite_finset_union_of_indepSets G hS hQ⟩
      rw [Finset.card_union_of_disjoint hd]
      simp [Q]
  obtain ⟨B, hBB, hSp, hB⟩ := large
  have hincl : S ⊆ B := hSB₀.trans hBB
  have hc' : (D.filter paid).card ≤ B.card - 1 - S.card := by
    have hle := Finset.card_le_card hBB
    change (D.filter paid).card ≤ B₀.card - 1 - S.card at hc
    omega
  obtain ⟨W, _, hW, _, hWc⟩ :=
    (paid_budget_iff_card_budget G paid ∅ (B.card - 1 - S.card)).mp
      ⟨D, Finset.empty_subset _, hD, hc'⟩
  change W.card ≤ B.card - 1 - S.card + F.card at hWc
  have hUnion : E ∪ I = P := by
    ext v
    simp only [E, P, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, hp]
  have hInter : E ∩ I = S := by
    ext v
    simp only [E, S, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
  have hUF := Finset.card_union_add_card_inter E I
  rw [hUnion, hInter] at hUF
  have hPF := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V)) (p := paid)
  change P.card + F.card = (Finset.univ : Finset V).card at hPF
  rw [Finset.card_univ] at hPF
  have hWuniv : W.card ≤ Fintype.card V := by
    simpa using Finset.card_le_card (Finset.subset_univ W)
  obtain ⟨T, i, hTG, hT, hL⟩ := spanning_tree_leaf_card_ge_compl G W hW
  refine ⟨B, T, i, hincl, hB, hTG, hT, ?_⟩
  change 1 + I.card + E.card ≤ _ + B.card
  have hsubEq : B.card - 1 - S.card + (S.card + 1) = B.card := by omega
  omega

theorem additive_leaf_bound_of_dominating_budget [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (r : V) (I : Finset V)
    (hI : G.IsIndepSet (I : Set V)) (A : V → Prop) [DecidablePred A]
    (paid : V → Prop) [DecidablePred paid] (hp : ∀ v, paid v ↔ A v ∨ v ∈ I)
    (hb : HasJoinBudget G r (I.filter A) paid) :
    ∃ (B : Finset V) (T : SimpleGraph V) (_ : DecidableRel T.Adj),
      I.filter A ⊆ B ∧ (G.induce (B : Set V)).IsBipartite ∧ T ≤ G ∧ T.IsTree ∧
      1 + I.card + (Finset.univ.filter A).card ≤
        (Finset.univ.filter (fun v => T.degree v = 1)).card + B.card :=
  additive_leaf_bound_of_unrooted_budget G hG I hI A paid hp (by
    obtain ⟨B, hi, hb, hD, _⟩ := hb
    exact ⟨B, hi, hb, hD⟩)

/-- The additive WOWII #180 inequality, expressed by simultaneous
witnesses for every root and independent set, when α is at most two. -/
theorem conjecture180_witnesses_of_no_independent_triple
    [Fintype V] [Nontrivial V] [DecidableEq V] (G : SimpleGraph V) (hG : G.Connected)
    (hα : ∀ ⦃a b c⦄, Gᶜ.Adj a b → Gᶜ.Adj b c → ¬ Gᶜ.Adj a c)
    (r : V) (I : Finset V) (hI : G.IsIndepSet (I : Set V)) :
    ∃ (B : Finset V) (T : SimpleGraph V) (_ : DecidableRel T.Adj),
      (G.induce (B : Set V)).IsBipartite ∧ T ≤ G ∧ T.IsTree ∧
      1 + I.card + (Finset.univ.filter (fun v => Even (G.dist r v))).card ≤
        (Finset.univ.filter (fun v => T.degree v = 1)).card + B.card := by
  classical
  let A := fun v => Even (G.dist r v)
  obtain ⟨i, h⟩ := alpha_two_parity_budgets G hG hα r I hI A (Or.inl rfl)
  let _ : DecidablePred (fun v => A v ∨ v ∈ I) := i
  obtain ⟨B, T, j, _, hB, hl, hT, hcard⟩ :=
      additive_leaf_bound_of_dominating_budget G hG r I hI A
        (fun v => A v ∨ v ∈ I) (fun _ => Iff.rfl) h
  exact ⟨B, T, j, hB, hl, hT, hcard⟩

/-- WOWII #180 with the two sides realized by actual witnesses when
the independence number is at most two. The finite maximum of the
even-side sizes on the right is attained at one root. -/
theorem conjecture180_of_no_independent_triple
    [Fintype V] [Nontrivial V] [DecidableEq V] (G : SimpleGraph V) (hG : G.Connected)
    (hα : ∀ ⦃a b c⦄, Gᶜ.Adj a b → Gᶜ.Adj b c → ¬ Gᶜ.Adj a c) :
    let evenSize := fun r : V => (Finset.univ.filter (fun v => Even (G.dist r v))).card
    let sizes := Finset.univ.image evenSize
    ∃ (B : Finset V) (T : SimpleGraph V) (_ : DecidableRel T.Adj),
      (G.induce (B : Set V)).IsBipartite ∧ T ≤ G ∧ T.IsTree ∧
      1 + G.indepNum + sizes.max' (by simp [sizes]) ≤
        (Finset.univ.filter (fun v => T.degree v = 1)).card + B.card := by
  classical
  let evenSize := fun r : V => (Finset.univ.filter (fun v => Even (G.dist r v))).card
  let sizes := Finset.univ.image evenSize
  let M := sizes.max' (by simp [sizes])
  obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (show M ∈ sizes from Finset.max'_mem _ _)
  obtain ⟨I, hi, hcard⟩ := G.exists_isNIndepSet_indepNum
  obtain ⟨B, T, i, hB, hTG, hT, hbound⟩ :=
    conjecture180_witnesses_of_no_independent_triple G hG hα r I hi
  refine ⟨B, T, i, hB, hTG, hT, ?_⟩
  change 1 + G.indepNum + M ≤ _
  rw [← hr, ← hcard]
  exact hbound

/-- The same additive bound for the complete-cut class, with no
restriction on the independence number. -/
theorem conjecture180_of_compl_not_connected
    [Fintype V] [Nontrivial V] [DecidableEq V] (G : SimpleGraph V) (hG : G.Connected)
    (hc : ¬ Gᶜ.Connected) :
    let evenSize := fun r : V => (Finset.univ.filter (fun v => Even (G.dist r v))).card
    let sizes := Finset.univ.image evenSize
    ∃ (B : Finset V) (T : SimpleGraph V) (_ : DecidableRel T.Adj),
      (G.induce (B : Set V)).IsBipartite ∧ T ≤ G ∧ T.IsTree ∧
      1 + G.indepNum + sizes.max' (by simp [sizes]) ≤
        (Finset.univ.filter (fun v => T.degree v = 1)).card + B.card := by
  classical
  let evenSize := fun r : V => (Finset.univ.filter (fun v => Even (G.dist r v))).card
  let sizes := Finset.univ.image evenSize
  let M := sizes.max' (by simp [sizes])
  obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (show M ∈ sizes from Finset.max'_mem _ _)
  obtain ⟨I, hi, hcard⟩ := G.exists_isNIndepSet_indepNum
  let A := fun v => Even (G.dist r v)
  obtain ⟨i, h⟩ := join_budgets_of_compl_not_connected G hc r I hi A (Or.inl rfl)
  let _ : DecidablePred (fun v => A v ∨ v ∈ I) := i
  obtain ⟨B, T, j, _, hB, hTG, hT, hbound⟩ :=
    additive_leaf_bound_of_dominating_budget G hG r I hi A
      (fun v => A v ∨ v ∈ I) (fun _ => Iff.rfl) h
  refine ⟨B, T, j, hB, hTG, hT, ?_⟩
  change 1 + G.indepNum + M ≤ _
  rw [← hr, ← hcard]
  exact hbound

end WOWII180

#print axioms WOWII180.connected_leaf_core_subgraph
#print axioms WOWII180.spanning_tree_with_leaves_outside
#print axioms WOWII180.spanning_tree_leaf_card_ge_compl
#print axioms WOWII180.additive_leaf_bound_of_dominating_budget
#print axioms WOWII180.conjecture180_witnesses_of_no_independent_triple
#print axioms WOWII180.conjecture180_of_no_independent_triple
#print axioms WOWII180.conjecture180_of_compl_not_connected
