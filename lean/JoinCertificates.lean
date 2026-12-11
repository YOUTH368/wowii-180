/-
SPDX-License-Identifier: MIT
Certificates for the join case of Section 50.
-/
import PinnedFour
import DominatingPath

namespace WOWII180

open SimpleGraph

variable {V : Type*}

/-- Every possible edge across the cut X / Xᶜ is present. -/
def IsCompleteAcross (G : SimpleGraph V) (X : Set V) : Prop :=
  ∀ ⦃x y⦄, x ∈ X → y ∉ X → G.Adj x y

/-- If the complement is disconnected, the component of any root that
cannot reach all vertices induces a nontrivial complete cut in the graph. -/
theorem exists_complete_cut_of_compl_not_connected (G : SimpleGraph V) [Nonempty V]
    (h : ¬ Gᶜ.Connected) :
    ∃ X : Set V, X.Nonempty ∧ Xᶜ.Nonempty ∧ IsCompleteAcross G X := by
  classical
  have H : ∃ r y : V, ¬ Gᶜ.Reachable r y := by
    by_contra! hn
    exact h (SimpleGraph.Connected.mk hn)
  obtain ⟨r, y, hy⟩ := H
  let X : Set V := {v | Gᶜ.Reachable r v}
  refine ⟨X, ⟨r, SimpleGraph.Reachable.refl r⟩, ⟨y, hy⟩, ?_⟩
  intro a b ha hb
  by_contra hab
  have hne : a ≠ b := fun he => hb (he ▸ ha)
  have e : Gᶜ.Adj a b := (SimpleGraph.compl_adj G a b).mpr ⟨hne, hab⟩
  exact hb ((show Gᶜ.Reachable r a from ha).trans e.reachable)

/-- Independent sets cannot cross a complete cut. -/
theorem indepSet_subset_one_side (G : SimpleGraph V) {X I : Set V}
    (hX : IsCompleteAcross G X) (hI : G.IsIndepSet I) :
    I ⊆ X ∨ I ⊆ Xᶜ := by
  classical
  by_cases h : I ⊆ X
  · exact Or.inl h
  · right
    obtain ⟨y, hyI, hyX⟩ : ∃ y ∈ I, y ∉ X := by
      by_contra hn
      apply h
      intro z hz
      by_contra hf
      exact hn ⟨z, hz, hf⟩
    intro x hx
    show x ∉ X
    intro hxX
    have e := hX hxX hyX
    exact hI hx hyI e.ne e

/-- Two points on opposite sides of a complete cut form a connected
dominating set. -/
theorem cross_pair_dominating (G : SimpleGraph V) {X : Set V}
    (hX : IsCompleteAcross G X) {a b : V} (ha : a ∈ X) (hb : b ∉ X) :
    IsConnectedDominating G ({a,b} : Set V) := by
  classical
  let D : Set V := {a,b}
  let aa : D := ⟨a, by simp [D]⟩
  let bb : D := ⟨b, by simp [D]⟩
  have e : (G.induce D).Adj aa bb := hX ha hb
  have reach (z : D) : (G.induce D).Reachable aa z := by
    have hz : z.1 = a ∨ z.1 = b := by simpa only [D, Set.mem_insert_iff, Set.mem_singleton_iff] using z.2
    rcases hz with he | he
    · rw [show z = aa from Subtype.ext he]
    · rw [show z = bb from Subtype.ext he]
      exact e.reachable
  have : Nonempty D := ⟨aa⟩
  refine ⟨SimpleGraph.Connected.mk (fun x y => (reach x).symm.trans (reach y)), ?_⟩
  intro z
  by_cases hz : z ∈ X
  · exact Or.inr ⟨b, bb.2, (hX hz hb).symm⟩
  · exact Or.inr ⟨a, aa.2, hX ha hz⟩

/-- A vertex adjacent to all other vertices dominates by itself. -/
theorem universal_singleton_dominating (G : SimpleGraph V) {r : V}
    (h : ∀ v, r ≠ v → G.Adj r v) : IsConnectedDominating G ({r} : Set V) := by
  classical
  have : Nonempty ({r} : Set V) := ⟨⟨r, by simp⟩⟩
  refine ⟨SimpleGraph.Connected.of_subsingleton, ?_⟩
  intro v
  by_cases he : r = v
  · exact Or.inl (Set.mem_singleton_iff.mpr he.symm)
  · exact Or.inr ⟨r, Set.mem_singleton r, h v he⟩

/-- The union of two independent sets induces a bipartite graph, even if
the two sets are not disjoint. -/
theorem bipartite_union_of_indepSets (G : SimpleGraph V) {X Y : Set V}
    (hX : G.IsIndepSet X) (hY : G.IsIndepSet Y) :
    (G.induce (X ∪ Y)).IsBipartite := by
  classical
  refine ⟨Coloring.mk (fun u : (X ∪ Y : Set V) => if u.val ∈ X then (0 : Fin 2) else 1) ?_⟩
  intro u v edge
  have e : G.Adj u.1 v.1 := edge
  have hu : u.1 ∈ X ∨ u.1 ∈ Y := u.2
  have hv : v.1 ∈ X ∨ v.1 ∈ Y := v.2
  change (if u.1 ∈ X then (0 : Fin 2) else 1) ≠ (if v.1 ∈ X then 0 else 1)
  by_cases hux : u.1 ∈ X <;> by_cases hvx : v.1 ∈ X
  · exact (hX hux hvx e.ne e).elim
  · simp [hux, hvx]
  · simp [hux, hvx]
  · exact (hY (hu.resolve_left hux) (hv.resolve_left hvx) e.ne e).elim

/-- In a nontrivial complete cut, a nonadjacent vertex distinct from the
root is at distance two from the root. -/
theorem dist_eq_two_of_complete_cut_nonedge (G : SimpleGraph V) {X : Set V}
    (hX : IsCompleteAcross G X) (hY : Xᶜ.Nonempty)
    {r v : V} (hr : r ∈ X) (hne : r ≠ v) (hno : ¬ G.Adj r v) :
    G.dist r v = 2 := by
  have hv : v ∈ X := by
    by_contra hn
    exact hno (hX hr hn)
  obtain ⟨y, hy⟩ := hY
  have e : G.edist r v = 2 :=
    G.edist_eq_two_iff.mpr ⟨hne, hno, ⟨y, G.mem_commonNeighbors.mpr ⟨hX hr hy, hX hv hy⟩⟩⟩
  rw [SimpleGraph.dist, e]
  rfl

/-- The cross pair costs at most one whenever one endpoint is free. -/
theorem cross_pair_paid_le_one [DecidableEq V] (G : SimpleGraph V) {X : Set V}
    (hX : IsCompleteAcross G X) {a b : V} (ha : a ∈ X) (hb : b ∉ X)
    (paid : V → Prop) [DecidablePred paid] (hfree : ¬ paid a ∨ ¬ paid b) :
    ∃ D : Finset V, a ∈ D ∧ b ∈ D ∧ (D.filter paid).card ≤ 1 ∧
      IsConnectedDominating G (D : Set V) := by
  classical
  let D : Finset V := {a,b}
  have hc : D.card ≤ 2 := by
    have h := Finset.card_insert_le a ({b} : Finset V)
    simpa [D] using h
  have hlt : (D.filter paid).card < D.card := by
    apply Finset.card_lt_card
    apply Finset.filter_ssubset.mpr
    rcases hfree with hf | hf
    · exact ⟨a, by simp [D], hf⟩
    · exact ⟨b, by simp [D], hf⟩
  exact ⟨D, by simp [D], by simp [D], by omega, by simpa [D] using cross_pair_dominating G hX ha hb⟩

/-- With the even side chosen, and independent set entirely on the root
side of the complete cut, the pair containing the root costs at most one. -/
theorem even_join_pair_paid_le_one [DecidableEq V] (G : SimpleGraph V)
    {X I : Set V} (hX : IsCompleteAcross G X) (hI : I ⊆ X)
    {r y : V} (hr : r ∈ X) (hy : y ∉ X) :
    let paid := fun v => Even (G.dist r v) ∨ v ∈ I
    ∃ _ : DecidablePred paid, ∃ D : Finset V, r ∈ D ∧ y ∈ D ∧
      (D.filter paid).card ≤ 1 ∧ IsConnectedDominating G (D : Set V) := by
  classical
  let paid : V → Prop := fun v => Even (G.dist r v) ∨ v ∈ I
  let inst : DecidablePred paid := Classical.decPred _
  have hf : ¬ paid y := by
    rintro (he | hi)
    · rw [G.dist_eq_one_iff_adj.mpr (hX hr hy)] at he
      exact (by decide : ¬ Even (1 : ℕ)) he
    · exact hy (hI hi)
  exact ⟨inst, @cross_pair_paid_le_one V _ G X hX r y hr hy paid inst (Or.inr hf)⟩

/-- With the odd side chosen and the root outside the independent set,
the cross pair containing it costs at most one. -/
theorem odd_join_pair_paid_le_one [DecidableEq V] (G : SimpleGraph V)
    {X I : Set V} (hX : IsCompleteAcross G X)
    {r y : V} (hr : r ∈ X) (hy : y ∉ X) (hrI : r ∉ I) :
    let paid := fun v => Odd (G.dist r v) ∨ v ∈ I
    ∃ _ : DecidablePred paid, ∃ D : Finset V, r ∈ D ∧ y ∈ D ∧
      (D.filter paid).card ≤ 1 ∧ IsConnectedDominating G (D : Set V) := by
  classical
  let paid : V → Prop := fun v => Odd (G.dist r v) ∨ v ∈ I
  let inst : DecidablePred paid := Classical.decPred _
  have hf : ¬ paid r := by
    rintro (he | hi)
    · simp at he
    · exact hrI hi
  exact ⟨inst, @cross_pair_paid_le_one V _ G X hX r y hr hy paid inst (Or.inl hf)⟩

/-- Finite version of the union coloring certificate. -/
theorem bipartite_finset_union_of_indepSets [DecidableEq V] (G : SimpleGraph V)
    {S T : Finset V} (hS : G.IsIndepSet (S : Set V)) (hT : G.IsIndepSet (T : Set V)) :
    (G.induce ((S ∪ T : Finset V) : Set V)).IsBipartite := by
  rw [Finset.coe_union]
  exact bipartite_union_of_indepSets G hS hT

/-- One vertex anticomplete to an independent set preserves independence. -/
theorem indepSet_finset_insert_of_no_neighbors [DecidableEq V] (G : SimpleGraph V)
    {S : Finset V} (hS : G.IsIndepSet (S : Set V)) (a : V)
    (h : ∀ x ∈ S, ¬ G.Adj a x) : G.IsIndepSet ((insert a S : Finset V) : Set V) := by
  intro x hx y hy hne e
  change x ∈ insert a S at hx
  change y ∈ insert a S at hy
  rcases Finset.mem_insert.mp hx with hxa | hxS
  · rcases Finset.mem_insert.mp hy with hya | hyS
    · exact hne (hxa.trans hya.symm)
    · exact h y hyS (hxa ▸ e)
  · rcases Finset.mem_insert.mp hy with hya | hyS
    · exact h x hxS (hya ▸ e.symm)
    · exact hS hxS hyS hne e

private theorem indepSet_singleton_explicit (G : SimpleGraph V) (a : V) :
    G.IsIndepSet ({a} : Set V) := by
  intro x hx y hy hne
  exact (hne ((Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm)).elim

/-- A pair of nonadjacent vertices is independent. -/
theorem indepSet_finset_pair_of_nonedge [DecidableEq V] (G : SimpleGraph V)
    {x y : V} (h : ¬ G.Adj x y) : G.IsIndepSet (({x,y} : Finset V) : Set V) :=
  indepSet_finset_insert_of_no_neighbors G (by rw [Finset.coe_singleton]; exact indepSet_singleton_explicit G _)
    x (fun z hz => (Finset.mem_singleton.mp hz).symm ▸ h)

/-- The unrooted and rooted budgets supplied by one bipartite witness. -/
def HasJoinBudget [DecidableEq V] (G : SimpleGraph V) (r : V) (S : Finset V)
    (paid : V → Prop) [DecidablePred paid] : Prop :=
  ∃ B : Finset V, S ⊆ B ∧ (G.induce (B : Set V)).IsBipartite ∧
    (∃ T : Finset V, (T.filter paid).card ≤ B.card - 1 - S.card ∧
      IsConnectedDominating G (T : Set V)) ∧
    (∃ T : Finset V, r ∈ T ∧
      (T.filter paid).card ≤ B.card - 1 - S.card + (if r ∈ S then 1 else 0) ∧
      IsConnectedDominating G (T : Set V))

/-- An even distance selection on a complete cut satisfies the budgets
if the prescribed independent set lies on the root side. -/
theorem even_join_budget [DecidableEq V]
    (G : SimpleGraph V) {X : Set V} (hX : IsCompleteAcross G X) (hY : Xᶜ.Nonempty)
    {r : V} (hr : r ∈ X) (I : Finset V) (hI : G.IsIndepSet (I : Set V))
    (hIX : (I : Set V) ⊆ X) :
    let even := fun v => Even (G.dist r v)
    let paid := fun v => even v ∨ v ∈ I
    ∃ (d : DecidablePred even) (_ : DecidablePred paid),
      HasJoinBudget G r (@Finset.filter V even d I) paid := by
  classical
  let even : V → Prop := fun v => Even (G.dist r v)
  let paid : V → Prop := fun v => even v ∨ v ∈ I
  let d : DecidablePred even := Classical.decPred _
  let i : DecidablePred paid := Classical.decPred _
  let S := @Finset.filter V even d I
  refine ⟨d, i, ?_⟩
  have hSI : S ⊆ I := Finset.filter_subset _ _
  have hSX (x : V) (hx : x ∈ S) : x ∈ X := hIX (hSI hx)
  have hS : G.IsIndepSet (S : Set V) := hI.mono hSI
  obtain ⟨y, hy⟩ := hY
  have hfy (z : V) (hz : z ∉ X) : ¬ paid z := by
    rintro (he | hi)
    · change Even (G.dist r z) at he
      rw [G.dist_eq_one_iff_adj.mpr (hX hr hz)] at he
      exact (by decide : ¬ Even (1 : ℕ)) he
    · exact hz (hIX hi)
  obtain ⟨D, hrD, _, hcD, hD⟩ :=
    @cross_pair_paid_le_one V _ G X hX r y hr hy paid i (Or.inr (hfy y hy))
  have hyS : y ∉ S := fun h => hy (hSX y h)
  have witness_pair (z : V) (hz : z ∉ X) (hyz : y ≠ z) (hno : ¬ G.Adj y z) :
      ∃ B : Finset V, S ⊆ B ∧ (G.induce (B : Set V)).IsBipartite ∧ B.card = S.card + 2 := by
    let P : Finset V := {y,z}
    have hd : Disjoint S P := Finset.disjoint_left.mpr (by
      intro v hv hp
      have hx := hSX v hv
      rcases (show v = y ∨ v = z by simpa [P] using hp) with he | he
      · exact hy (he ▸ hx)
      · exact hz (he ▸ hx))
    refine ⟨S ∪ P, Finset.subset_union_left, bipartite_finset_union_of_indepSets G hS
      (indepSet_finset_pair_of_nonedge G hno), ?_⟩
    rw [Finset.card_union_of_disjoint hd]
    simp [P, hyz]
  have use_one (B : Finset V) (hSB : S ⊆ B) (hbip : (G.induce (B : Set V)).IsBipartite)
      (hb : B.card = S.card + 2) : HasJoinBudget G r S paid := by
    refine ⟨B, hSB, hbip, ⟨D, ?_, hD⟩, ⟨D, hrD, ?_, hD⟩⟩
    · omega
    · omega
  by_cases hrI : r ∈ I
  · have hrS : r ∈ S := Finset.mem_filter.mpr ⟨hrI, by simp [even]⟩
    by_cases h : ∀ z, z ∉ X → y ≠ z → G.Adj y z
    · let B := S ∪ ({y} : Finset V)
      have hBB := bipartite_finset_union_of_indepSets G hS
        (show G.IsIndepSet (({y} : Finset V) : Set V) by
          rw [Finset.coe_singleton]; exact indepSet_singleton_explicit G _)
      have hb : B.card = S.card + 1 := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr (by
          intro v hv hv'
          exact hyS ((Finset.mem_singleton.mp hv') ▸ hv)))]
        simp
      have hud := universal_singleton_dominating G (r := y) (by
        intro v hv
        by_cases hvX : v ∈ X
        · exact (hX hvX hy).symm
        · exact h v hvX hv)
      have hcy : (({y} : Finset V).filter paid).card = 0 := by simp [hfy y hy]
      refine ⟨B, Finset.subset_union_left, hBB, ⟨{y}, ?_, by simpa using hud⟩,
        ⟨D, hrD, ?_, hD⟩⟩
      · change (({y} : Finset V).filter paid).card ≤ B.card - 1 - S.card
        omega
      · change (D.filter paid).card ≤ B.card - 1 - S.card + (if r ∈ S then 1 else 0)
        rw [if_pos hrS]
        omega
    · push Not at h
      obtain ⟨z, hz, hyz, hno⟩ := h
      obtain ⟨B, hSB, hbip, hb⟩ := witness_pair z hz hyz hno
      exact use_one B hSB hbip hb
  · have hrS : r ∉ S := fun h => hrI (hSI h)
    have hSr : G.IsIndepSet ((insert r S : Finset V) : Set V) :=
      indepSet_finset_insert_of_no_neighbors G hS r (by
        intro v hv hrv
        have he := (Finset.mem_filter.mp hv).2
        change Even (G.dist r v) at he
        rw [G.dist_eq_one_iff_adj.mpr hrv] at he
        exact (by decide : ¬ Even (1 : ℕ)) he)
    let B := insert r S ∪ ({y} : Finset V)
    have hBB := bipartite_finset_union_of_indepSets G hSr
      (show G.IsIndepSet (({y} : Finset V) : Set V) by
        rw [Finset.coe_singleton]; exact indepSet_singleton_explicit G _)
    have hd : Disjoint (insert r S) ({y} : Finset V) := Finset.disjoint_left.mpr (by
      intro v hv hv'
      rw [Finset.mem_singleton.mp hv'] at hv
      rcases Finset.mem_insert.mp hv with he | he
      · exact hy (he.symm ▸ hr)
      · exact hyS he)
    have hb : B.card = S.card + 2 := by
      rw [Finset.card_union_of_disjoint hd, Finset.card_insert_of_notMem hrS, Finset.card_singleton]
    exact use_one B (fun _ h => Finset.mem_union.mpr (Or.inl (Finset.mem_insert_of_mem h))) hBB hb

/-- Without pinned vertices a complete cut supplies the required budgets
for any paid predicate. -/
theorem empty_join_budget [DecidableEq V] (G : SimpleGraph V)
    {X : Set V} (hX : IsCompleteAcross G X) (hY : Xᶜ.Nonempty) {r : V} (hr : r ∈ X)
    (paid : V → Prop) [DecidablePred paid] :
    HasJoinBudget G r ∅ paid := by
  classical
  obtain ⟨y, hy⟩ := hY
  have hry := (hX hr hy).ne
  have hs (a : V) : G.IsIndepSet (({a} : Finset V) : Set V) := by
    rw [Finset.coe_singleton]
    exact indepSet_singleton_explicit G a
  have build (B T : Finset V) (hrT : r ∈ T)
      (hb : (G.induce (B : Set V)).IsBipartite)
      (hc : T.card + 1 ≤ B.card)
      (hT : IsConnectedDominating G (T : Set V)) : HasJoinBudget G r ∅ paid := by
    have hbnd : (T.filter paid).card ≤ B.card - 1 :=
      (Finset.card_filter_le _ _).trans (by omega)
    refine ⟨B, Finset.empty_subset _, hb, ⟨T, ?_, hT⟩, ⟨T, hrT, ?_, hT⟩⟩ <;> simpa using hbnd
  by_cases h : ∀ z, r ≠ z → G.Adj r z
  · refine build ({r} ∪ {y}) {r} (by simp)
      (bipartite_finset_union_of_indepSets G (hs r) (hs y)) ?_ ?_
    · have hd : Disjoint ({r} : Finset V) {y} := by simpa using hry
      rw [Finset.card_union_of_disjoint hd]
      simp
    · simpa using universal_singleton_dominating G h
  · push Not at h
    obtain ⟨z, hrz, hno⟩ := h
    have hz : z ∈ X := by
      by_contra hzx
      exact hno (hX hr hzx)
    have hyz : y ≠ z := fun e => hy (e.symm ▸ hz)
    refine build ({r,z} ∪ {y}) {r,y} (by simp)
      (bipartite_finset_union_of_indepSets G (indepSet_finset_pair_of_nonedge G hno) (hs y)) ?_ ?_
    · have hd : Disjoint ({r,z} : Finset V) {y} := by
        simp [Ne.symm hry, hyz]
      rw [Finset.card_union_of_disjoint hd]
      simp [hry, hrz]
    · simpa using cross_pair_dominating G hX hr hy

/-- For odd selection on a complete cut the pins are neighbors of the root.
A nonedge through the root can therefore be added to the witness. -/
theorem odd_join_budget [DecidableEq V] (G : SimpleGraph V)
    {X : Set V} (hX : IsCompleteAcross G X) (hY : Xᶜ.Nonempty)
    {r : V} (hr : r ∈ X) (I : Finset V) (hI : G.IsIndepSet (I : Set V)) :
    let odd := fun v => Odd (G.dist r v)
    let paid := fun v => odd v ∨ v ∈ I
    ∃ (d : DecidablePred odd) (_ : DecidablePred paid),
      HasJoinBudget G r (@Finset.filter V odd d I) paid := by
  classical
  let odd : V → Prop := fun v => Odd (G.dist r v)
  let paid : V → Prop := fun v => odd v ∨ v ∈ I
  let d : DecidablePred odd := Classical.decPred _
  let i : DecidablePred paid := Classical.decPred _
  let S := @Finset.filter V odd d I
  refine ⟨d, i, ?_⟩
  have hSI : S ⊆ I := Finset.filter_subset _ _
  have hS : G.IsIndepSet (S : Set V) := hI.mono hSI
  have hnbr (v : V) (hv : v ∈ S) : G.Adj r v := by
    have ho : Odd (G.dist r v) := (Finset.mem_filter.mp hv).2
    by_cases he : r = v
    · subst v
      simp at ho
    · by_contra hno
      rw [dist_eq_two_of_complete_cut_nonedge G hX hY hr he hno] at ho
      exact (by decide : ¬ Odd (2 : ℕ)) ho
  have hrS : r ∉ S := fun h => (hnbr r h).ne rfl
  by_cases hrI : r ∈ I
  · have h0 : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro v hv
      have e := hnbr v hv
      exact hI hrI (hSI hv) e.ne e)
    change HasJoinBudget G r S paid
    rw [h0]
    exact empty_join_budget G hX hY hr paid
  · have hfr : ¬ paid r := by
      rintro (ho | hi)
      · change Odd (G.dist r r) at ho
        simp at ho
      · exact hrI hi
    obtain ⟨y, hy⟩ := hY
    have both (B T : Finset V) (hSB : S ⊆ B) (hB : (G.induce (B : Set V)).IsBipartite)
        (hrT : r ∈ T) (hT : IsConnectedDominating G (T : Set V))
        (hc : (T.filter paid).card ≤ B.card - 1 - S.card) :
        HasJoinBudget G r S paid :=
      ⟨B, hSB, hB, ⟨T, hc, hT⟩, ⟨T, hrT, hc.trans (Nat.le_add_right _ _), hT⟩⟩
    by_cases h : ∀ v, r ≠ v → G.Adj r v
    · let B := S ∪ ({r} : Finset V)
      have hB := bipartite_finset_union_of_indepSets G hS
        (show G.IsIndepSet (({r} : Finset V) : Set V) by
          rw [Finset.coe_singleton]; exact indepSet_singleton_explicit G r)
      have h0 : (({r} : Finset V).filter paid).card = 0 := by simp [hfr]
      refine both B {r} Finset.subset_union_left hB (by simp) ?_ ?_
      · simpa using universal_singleton_dominating G h
      · rw [h0]
        exact Nat.zero_le _
    · push Not at h
      obtain ⟨z, hrz, hno⟩ := h
      have hzS : z ∉ S := fun hz => hno (hnbr z hz)
      let P : Finset V := {r,z}
      let B := S ∪ P
      have hd : Disjoint S P := Finset.disjoint_left.mpr (by
        intro v hv hp
        rcases (show v = r ∨ v = z by simpa [P] using hp) with he | he
        · exact hrS (he ▸ hv)
        · exact hzS (he ▸ hv))
      have hc : B.card = S.card + 2 := by
        rw [Finset.card_union_of_disjoint hd]
        simp [P, hrz]
      obtain ⟨T, hrT, _, hCT, hT⟩ :=
        @cross_pair_paid_le_one V _ G X hX r y hr hy paid i (Or.inl hfr)
      refine both B T Finset.subset_union_left
        (bipartite_finset_union_of_indepSets G hS (indepSet_finset_pair_of_nonedge G hno))
        hrT hT ?_
      omega

/-- Both alternatives for the independent set in the even join case. -/
theorem even_join_budget_all [DecidableEq V] (G : SimpleGraph V)
    {X : Set V} (hX : IsCompleteAcross G X) (hY : Xᶜ.Nonempty)
    {r : V} (hr : r ∈ X) (I : Finset V) (hI : G.IsIndepSet (I : Set V)) :
    let even := fun v => Even (G.dist r v)
    let paid := fun v => even v ∨ v ∈ I
    ∃ (d : DecidablePred even) (_ : DecidablePred paid),
      HasJoinBudget G r (@Finset.filter V even d I) paid := by
  classical
  rcases indepSet_subset_one_side G hX hI with hIX | hIY
  · exact even_join_budget G hX hY hr I hI hIX
  · let even : V → Prop := fun v => Even (G.dist r v)
    let paid : V → Prop := fun v => even v ∨ v ∈ I
    let d : DecidablePred even := Classical.decPred _
    let i : DecidablePred paid := Classical.decPred _
    refine ⟨d, i, ?_⟩
    have h0 : @Finset.filter V even d I = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro v hv
      obtain ⟨hi, he⟩ := Finset.mem_filter.mp hv
      change Even (G.dist r v) at he
      rw [G.dist_eq_one_iff_adj.mpr (hX hr (hIY hi))] at he
      exact (by decide : ¬ Even (1 : ℕ)) he)
    rw [h0]
    exact empty_join_budget G hX hY hr paid

/-- Section 50's disconnected-complement case. Both selected parity
sides satisfy the two budgets, with no bound on the independence number. -/
theorem join_budgets_of_compl_not_connected [DecidableEq V]
    (G : SimpleGraph V) (hcG : ¬ Gᶜ.Connected)
    (r : V) (I : Finset V) (hI : G.IsIndepSet (I : Set V))
    (A : V → Prop) [d : DecidablePred A]
    (hA : A = (fun v => Even (G.dist r v)) ∨ A = (fun v => Odd (G.dist r v))) :
    let paid := fun v => A v ∨ v ∈ I
    ∃ _ : DecidablePred paid, HasJoinBudget G r (@Finset.filter V A d I) paid := by
  classical
  have : Nonempty V := ⟨r⟩
  obtain ⟨X, hne, hY, hX⟩ := exists_complete_cut_of_compl_not_connected G hcG
  have use (Z : Set V) (hZ : IsCompleteAcross G Z) (hW : Zᶜ.Nonempty) (hr : r ∈ Z) :
      ∃ _ : DecidablePred (fun v => A v ∨ v ∈ I), HasJoinBudget G r (@Finset.filter V A d I)
        (fun v => A v ∨ v ∈ I) := by
    rcases hA with ha | ha
    · subst A
      obtain ⟨d', i, h⟩ := even_join_budget_all G hZ hW hr I hI
      cases Subsingleton.elim d' d
      exact ⟨i, h⟩
    · subst A
      obtain ⟨d', i, h⟩ := odd_join_budget G hZ hW hr I hI
      cases Subsingleton.elim d' d
      exact ⟨i, h⟩
  by_cases hr : r ∈ X
  · exact use X hX hY hr
  · have hcx : IsCompleteAcross G Xᶜ := by
      intro a b ha hb
      exact (hX (by simpa using hb) ha).symm
    exact use Xᶜ hcx (by simpa using hne) hr

end WOWII180

#print axioms WOWII180.exists_complete_cut_of_compl_not_connected
#print axioms WOWII180.indepSet_subset_one_side
#print axioms WOWII180.cross_pair_dominating
#print axioms WOWII180.universal_singleton_dominating
#print axioms WOWII180.bipartite_union_of_indepSets
#print axioms WOWII180.dist_eq_two_of_complete_cut_nonedge
#print axioms WOWII180.cross_pair_paid_le_one
#print axioms WOWII180.even_join_pair_paid_le_one
#print axioms WOWII180.odd_join_pair_paid_le_one
#print axioms WOWII180.bipartite_finset_union_of_indepSets
#print axioms WOWII180.indepSet_finset_insert_of_no_neighbors
#print axioms WOWII180.indepSet_finset_pair_of_nonedge
#print axioms WOWII180.even_join_budget
#print axioms WOWII180.empty_join_budget
#print axioms WOWII180.odd_join_budget
#print axioms WOWII180.even_join_budget_all
#print axioms WOWII180.join_budgets_of_compl_not_connected
