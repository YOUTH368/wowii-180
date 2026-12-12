/-
SPDX-License-Identifier: MIT
Tight-radius-three branches for WOWII #180.
-/
import RadiusThree

namespace WOWII180
open SimpleGraph

variable {V : Type*}

private theorem connected_of_complete_nonempty (G : SimpleGraph V) (S : Set V)
    (hne : S.Nonempty) (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y) :
    (G.induce S).Connected := by
  let _ : Nonempty S := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  apply SimpleGraph.Connected.mk
  intro x y
  by_cases h : x = y
  · rw [h]
  · exact (show (G.induce S).Adj x y from hc x.1 x.2 y.1 y.2
      (fun e => h (Subtype.ext e))).reachable

/-- If no bipartite extension of the independent set adds two vertices,
the independent-set complement is a clique and the fixed-root bound
holds without needing a radius hypothesis. -/
theorem conjecture180_witnesses_of_no_large_extension [Fintype V] [Nontrivial V]
    [DecidableEq V] (G : SimpleGraph V) (hG : G.Connected) (r : V)
    (I : Finset V) (hI : G.IsIndepSet (I : Set V))
    (hlarge : ¬ ∃ B : Finset V, I ⊆ B ∧ (G.induce (B : Set V)).IsBipartite ∧
      I.card + 2 ≤ B.card) :
    ∃ (B : Finset V) (T : SimpleGraph V) (_ : DecidableRel T.Adj),
      I.filter (fun v => Even (G.dist r v)) ⊆ B ∧
      (G.induce (B : Set V)).IsBipartite ∧ T ≤ G ∧ T.IsTree ∧
      1 + I.card + (Finset.univ.filter (fun v => Even (G.dist r v))).card ≤
        (Finset.univ.filter (fun v => T.degree v = 1)).card + B.card := by
  classical
  let A := fun v => Even (G.dist r v)
  let paid := fun v => A v ∨ v ∈ I
  let S := I.filter A
  let N := Finset.univ.filter (G.Adj r)
  have hN (v : V) : v ∈ N ↔ G.Adj r v := by simp [N]
  have hodd {v : V} (e : G.Adj r v) : ¬ A v := by
    dsimp [A]
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr e]
    decide
  have hcl : ∀ x ∉ I, ∀ y ∉ I, x ≠ y → G.Adj x y := by
    intro x hx y hy hxy
    by_contra hn
    let P : Finset V := {x,y}
    have hP : G.IsIndepSet (P : Set V) := by
      intro a ha b hb hab
      change a ∈ P at ha
      change b ∈ P at hb
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · exact hn
      · exact fun e => hn e.symm
      · exact (hab rfl).elim
    have hd : Disjoint I P := Finset.disjoint_left.mpr (by
      intro v hv hp
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact hx hv
      · exact hy hv)
    apply hlarge
    refine ⟨I ∪ P, Finset.subset_union_left, bipartite_finset_union_of_indepSets G hI hP, ?_⟩
    rw [Finset.card_union_of_disjoint hd]
    simp [P, hxy]
  have hNne : N.Nonempty := by
    obtain ⟨u, hu⟩ := exists_ne r
    obtain ⟨w⟩ := hG r u
    cases w with
    | nil => exact (hu rfl).elim
    | cons e w => exact ⟨_, (hN _).mpr e⟩
  have hproper : ∃ v, v ∉ I := by
    by_contra! hall
    obtain ⟨u, hu⟩ := hNne
    have e := (hN u).mp hu
    exact hI (hall r) (hall u) e.ne e
  obtain ⟨v, hv⟩ := hproper
  let P : Finset V := {v}
  have hP : G.IsIndepSet (P : Set V) := by
    intro a ha b hb hne
    have ha' : a = v := Finset.mem_singleton.mp ha
    have hb' : b = v := Finset.mem_singleton.mp hb
    exact (hne (ha'.trans hb'.symm)).elim
  have hd : Disjoint I P := Finset.disjoint_left.mpr (by
    intro x hx hy
    exact hv ((Finset.mem_singleton.mp hy) ▸ hx))
  let B := I ∪ P
  have hBcard : B.card = I.card + 1 := by
    change (I ∪ P).card = I.card + 1
    rw [Finset.card_union_of_disjoint hd]
    simp [P]
  have hneighbor (x : V) : ∃ u, G.Adj u x := by
    obtain ⟨v, hv⟩ := exists_ne x
    obtain ⟨w⟩ := hG x v
    cases w with
    | nil => exact (hv rfl).elim
    | cons e w => exact ⟨_, e.symm⟩
  have hr (x : V) : G.dist r x ≤ 3 := by
    have near (y : V) : ∃ z ∉ I, G.dist y z ≤ 1 := by
      by_cases hy : y ∈ I
      · obtain ⟨z, e⟩ := hneighbor y
        exact ⟨z, fun hz => hI hz hy e.ne e, (dist_eq_one_iff_adj.mpr e.symm).le⟩
      · exact ⟨y, hy, by simp⟩
    obtain ⟨u, hu, hur⟩ := near r
    obtain ⟨v, hv, hvx⟩ := near x
    have huv : G.dist u v ≤ 1 := by
      by_cases h : u = v
      · simp [h]
      · exact (dist_eq_one_iff_adj.mpr (hcl u hu v hv h)).le
    have ht₁ := hG.dist_triangle (u := r) (v := u) (w := v)
    have ht₂ := hG.dist_triangle (u := r) (v := v) (w := x)
    rw [show G.dist v x = G.dist x v from dist_comm] at ht₂
    omega
  by_cases hri : r ∈ I
  · exact conjecture180_witnesses_of_dist_le_three_of_root_mem G hG r hr I hI hri
  apply additive_leaf_bound_of_unrooted_budget G hG I hI A paid (fun _ => Iff.rfl)
  refine ⟨B, (Finset.filter_subset _ _).trans Finset.subset_union_left,
    bipartite_finset_union_of_indepSets G hI hP, ?_⟩
  by_cases hI1 : ∃ u ∈ I, G.Adj r u
  · let R := Finset.univ.filter (fun u => u ∉ I)
    have hR (u : V) : u ∈ R ↔ u ∉ I := by simp [R]
    have hrR := (hR r).mpr hri
    have hcR : (R.filter paid).card ≤ 1 := by
      have hsub : R.filter paid ⊆ {r} := by
        intro u hu
        obtain ⟨hRmem, hpaid⟩ := Finset.mem_filter.mp hu
        apply Finset.mem_singleton.mpr
        by_contra hne
        exact hodd (hcl r hri u ((hR u).mp hRmem) (Ne.symm hne))
          (hpaid.resolve_right ((hR u).mp hRmem))
      simpa using Finset.card_le_card hsub
    have hSlt : S.card < I.card := by
      obtain ⟨u, hu, e⟩ := hI1
      apply Finset.card_lt_card
      exact Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.filter_subset _ _, fun he => hodd e (Finset.mem_filter.mp (he ▸ hu)).2⟩
    refine ⟨R, by change (R.filter paid).card ≤ B.card - 1 - S.card; omega, connected_of_complete_nonempty G (R : Set V) ⟨r, hrR⟩
      (fun x hx y hy hxy => hcl x ((hR x).mp hx) y ((hR y).mp hy) hxy), ?_⟩
    intro x
    by_cases hx : x ∈ I
    · obtain ⟨u, e⟩ := hneighbor x
      exact Or.inr ⟨u, (hR u).mpr (fun hui => hI hui hx e.ne e), e⟩
    · exact Or.inl ((hR x).mpr hx)
  · have hNI {u : V} (hu : u ∈ N) : u ∉ I :=
      fun hui => hI1 ⟨u, hui, (hN u).mp hu⟩
    have hpN : (N.filter paid).card = 0 := by
      have hem : N.filter paid = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro u hu
        obtain ⟨hu, hpu⟩ := Finset.mem_filter.mp hu
        exact hNI hu (hpu.resolve_left (hodd ((hN u).mp hu)))
      simp [hem]
    refine ⟨N, by change (N.filter paid).card ≤ B.card - 1 - S.card; omega, connected_of_complete_nonempty G (N : Set V) hNne
      (fun x hx y hy hxy => hcl x (hNI hx) y (hNI hy) hxy), ?_⟩
    intro x
    by_cases he : x = r
    · subst x
      obtain ⟨u, hu⟩ := hNne
      exact Or.inr ⟨u, hu, ((hN u).mp hu).symm⟩
    by_cases hx : x ∈ I
    · obtain ⟨u, e⟩ := hneighbor x
      have hui : u ∉ I := fun hui => hI hui hx e.ne e
      have hur : r ≠ u := fun he => hI1 ⟨x, hx, he ▸ e⟩
      exact Or.inr ⟨u, (hN u).mpr (hcl r hri u hui hur), e⟩
    · exact Or.inl ((hN x).mpr (hcl r hri x hx (Ne.symm he)))

/-- A third-layer neighbor outside the independent set can save one
predecessor and close the fixed-root bound for eccentricity three. -/
theorem conjecture180_witnesses_of_dist_le_three_of_covered_independent_vertex
    [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 3) (I : Finset V) (hI : G.IsIndepSet (I : Set V))
    (hri : r ∉ I) (u q : V) (huI : u ∈ I) (hud : G.dist r u = 3)
    (hqI : q ∉ I) (hqd : G.dist r q = 3) (hqu : G.Adj q u) :
    ∃ (B : Finset V) (T : SimpleGraph V) (_ : DecidableRel T.Adj),
      I.filter (fun v => Even (G.dist r v)) ⊆ B ∧
      (G.induce (B : Set V)).IsBipartite ∧ T ≤ G ∧ T.IsTree ∧
      1 + I.card + (Finset.univ.filter (fun v => Even (G.dist r v))).card ≤
        (Finset.univ.filter (fun v => T.degree v = 1)).card + B.card := by
  classical
  let A := fun v => Even (G.dist r v)
  let paid := fun v => A v ∨ v ∈ I
  let S := I.filter A
  let Ione := I.filter (G.Adj r)
  let Q := Finset.univ.filter (fun v => G.dist r v = 3 ∧ v ∉ I)
  let U := I.filter (fun v => G.dist r v = 3 ∧ ¬ ∃ q ∈ Q, G.Adj q v)
  have hQ : ∀ q ∈ Q, G.dist r q = 3 ∧ q ∉ I := by simp [Q]
  have hU : ∀ u ∈ U, G.dist r u = 3 := by
    intro u hu
    exact (Finset.mem_filter.mp hu).2.1
  obtain ⟨R, hRQ, hiR, hR⟩ := exists_independent_component_representatives G Q
  obtain ⟨D, hD, hDc⟩ := radius_three_dominating_budget G hG r hr I Q R U hQ hRQ hR hU (by
    intro v hv
    by_cases hi : v ∈ I
    · by_cases hc : ∃ q ∈ Q, G.Adj q v
      · exact Or.inr (Or.inr hc)
      · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hi, hv, hc⟩))
    · exact Or.inl (by simp [Q, hv, hi]))
  let P : Finset V := {r}
  let J := P ∪ R
  have hPR : Disjoint P R := Finset.disjoint_left.mpr (by
    intro v hp hv
    have h := (hQ v (hRQ hv)).1
    obtain rfl := Finset.mem_singleton.mp hp
    simp at h)
  have hPc : P.card = 1 := Finset.card_singleton _
  have hiP : G.IsIndepSet (P : Set V) := by
    intro u hu v hv hne
    exact (hne ((Finset.mem_singleton.mp hu).trans (Finset.mem_singleton.mp hv).symm)).elim
  have hsep {x y : V} (hx : x ∈ P) (hy : y ∈ R) : ¬ G.Adj x y := by
    intro e
    have hl := (hQ y (hRQ hy)).1
    obtain rfl := Finset.mem_singleton.mp hx
    rw [dist_eq_one_iff_adj.mpr e] at hl
    omega
  have hiJ : G.IsIndepSet (J : Set V) := by
    intro u hu v hv hne e
    rcases Finset.mem_union.mp hu with hp | hq <;>
      rcases Finset.mem_union.mp hv with hp' | hq'
    · exact hiP hp hp' hne e
    · exact hsep hp hq' e
    · exact hsep hp' hq e.symm
    · exact hiR hq hq' hne e
  have hIJ : Disjoint I J := Finset.disjoint_left.mpr (by
    intro v hi hv
    rcases Finset.mem_union.mp hv with hp | hq
    · obtain rfl := Finset.mem_singleton.mp hp
      exact hri hi
    · exact (hQ v (hRQ hq)).2 hi)
  let B := I ∪ J
  have hcB : B.card = I.card + 1 + R.card := by
    change (I ∪ (P ∪ R)).card = _
    rw [Finset.card_union_of_disjoint hIJ, Finset.card_union_of_disjoint hPR, hPc]
    omega
  have hiu : Disjoint Ione U := Finset.disjoint_left.mpr (by
    intro v hv hu
    have ho := dist_eq_one_iff_adj.mpr (Finset.mem_filter.mp hv).2
    have ht := hU v hu
    omega)
  have hai : Ione ∪ U ⊆ I.filter (fun v => ¬ A v) := by
    intro v hv
    rcases Finset.mem_union.mp hv with ho | ht
    · obtain ⟨hi, he⟩ := Finset.mem_filter.mp ho
      exact Finset.mem_filter.mpr ⟨hi, by
        change ¬ Even (G.dist r v)
        rw [dist_eq_one_iff_adj.mpr he]
        decide⟩
    · obtain ⟨hi, _⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨hi, by
        change ¬ Even (G.dist r v)
        rw [hU v ht]
        decide⟩
  have hstrict : Ione ∪ U ≠ I.filter (fun v => ¬ A v) := by
    intro eq
    have hmem : u ∈ I.filter (fun v => ¬ A v) := by
      refine Finset.mem_filter.mpr ⟨huI, ?_⟩
      change ¬ Even (G.dist r u)
      rw [hud]
      decide
    rw [← eq] at hmem
    rcases Finset.mem_union.mp hmem with ho | ht
    · have hh := dist_eq_one_iff_adj.mpr (Finset.mem_filter.mp ho).2
      omega
    · exact (Finset.mem_filter.mp ht).2.2 ⟨q, by simp [Q, hqd, hqI], hqu⟩
  have hui := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hai, hstrict⟩)
  rw [Finset.card_union_of_disjoint hiu] at hui
  have hpart := Finset.card_filter_add_card_filter_not (s := I) (p := A)
  change S.card + (I.filter (fun v => ¬ A v)).card = I.card at hpart
  change (D.filter paid).card ≤ 1 + Ione.card + R.card + U.card at hDc
  apply additive_leaf_bound_of_unrooted_budget G hG I hI A paid (fun _ => Iff.rfl)
  refine ⟨B, (Finset.filter_subset _ _).trans Finset.subset_union_left,
    bipartite_finset_union_of_indepSets G hI hiJ, D, ?_, hD⟩
  change (D.filter paid).card ≤ B.card - 1 - S.card
  omega

/-- A sufficiently large bipartite witness containing the pinned vertices
pays the ordinary three-layer construction. -/
theorem conjecture180_witnesses_of_dist_le_three_of_large_bipartite
    [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 3) (I : Finset V) (hI : G.IsIndepSet (I : Set V))
    (R B : Finset V)
    (hRQ : ∀ v ∈ R, G.dist r v = 3 ∧ v ∉ I)
    (hR : ∀ q : {v | G.dist r v = 3 ∧ v ∉ I},
      ∃ x : {v | G.dist r v = 3 ∧ v ∉ I}, x.1 ∈ R ∧
        (G.induce {v | G.dist r v = 3 ∧ v ∉ I}).Reachable q x)
    (hSB : I.filter (fun v => Even (G.dist r v)) ⊆ B)
    (hB : (G.induce (B : Set V)).IsBipartite)
    (hcB : I.card + R.card + 2 ≤ B.card) :
    ∃ (B : Finset V) (T : SimpleGraph V) (_ : DecidableRel T.Adj),
      I.filter (fun v => Even (G.dist r v)) ⊆ B ∧
      (G.induce (B : Set V)).IsBipartite ∧ T ≤ G ∧ T.IsTree ∧
      1 + I.card + (Finset.univ.filter (fun v => Even (G.dist r v))).card ≤
        (Finset.univ.filter (fun v => T.degree v = 1)).card + B.card := by
  classical
  let A := fun v => Even (G.dist r v)
  let paid := fun v => A v ∨ v ∈ I
  let S := I.filter A
  let Ione := I.filter (G.Adj r)
  let Q := Finset.univ.filter (fun v => G.dist r v = 3 ∧ v ∉ I)
  let U := I.filter (fun v => G.dist r v = 3 ∧ ¬ ∃ q ∈ Q, G.Adj q v)
  have hQ : ∀ q ∈ Q, G.dist r q = 3 ∧ q ∉ I := by simp [Q]
  have hU : ∀ u ∈ U, G.dist r u = 3 := by
    intro u hu
    exact (Finset.mem_filter.mp hu).2.1
  have hQset : (Q : Set V) = {v | G.dist r v = 3 ∧ v ∉ I} := by ext v; simp [Q]
  have hsRQ : R ⊆ Q := fun {_} hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRQ _ hx⟩
  have hRC : ∀ q : (Q : Set V), ∃ x : (Q : Set V), x.1 ∈ R ∧
      (G.induce (Q : Set V)).Reachable q x := by
    rw [hQset]
    exact hR
  obtain ⟨D, hD, hDc⟩ := radius_three_dominating_budget G hG r hr I Q R U hQ hsRQ hRC hU (by
    intro v hv
    by_cases hi : v ∈ I
    · by_cases hc : ∃ q ∈ Q, G.Adj q v
      · exact Or.inr (Or.inr hc)
      · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hi, hv, hc⟩))
    · exact Or.inl (by simp [Q, hv, hi]))
  have hiu : Disjoint Ione U := Finset.disjoint_left.mpr (by
    intro v hv hu
    have ho := dist_eq_one_iff_adj.mpr (Finset.mem_filter.mp hv).2
    have ht := hU v hu
    omega)
  have hai : Ione ∪ U ⊆ I.filter (fun v => ¬ A v) := by
    intro v hv
    rcases Finset.mem_union.mp hv with ho | ht
    · obtain ⟨hi, he⟩ := Finset.mem_filter.mp ho
      exact Finset.mem_filter.mpr ⟨hi, by
        change ¬ Even (G.dist r v)
        rw [dist_eq_one_iff_adj.mpr he]
        decide⟩
    · obtain ⟨hi, _⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨hi, by
        change ¬ Even (G.dist r v)
        rw [hU v ht]
        decide⟩
  have hui := Finset.card_le_card hai
  rw [Finset.card_union_of_disjoint hiu] at hui
  have hpart := Finset.card_filter_add_card_filter_not (s := I) (p := A)
  change S.card + (I.filter (fun v => ¬ A v)).card = I.card at hpart
  change (D.filter paid).card ≤ 1 + Ione.card + R.card + U.card at hDc
  apply additive_leaf_bound_of_unrooted_budget G hG I hI A paid (fun _ => Iff.rfl)
  refine ⟨B, hSB, hB, D, ?_, hD⟩
  change (D.filter paid).card ≤ B.card - 1 - S.card
  omega


/-- If two distinct third-layer demands can use the same predecessor,
the ordinary connected domination construction saves one paid point. -/
theorem radius_three_dominating_budget_of_common_predecessor [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 3)
    (I Q R U : Finset V)
    (hQ : ∀ q ∈ Q, G.dist r q = 3 ∧ q ∉ I)
    (hRQ : R ⊆ Q)
    (hR : ∀ q : (Q : Set V), ∃ x : (Q : Set V), x.1 ∈ R ∧
      (G.induce (Q : Set V)).Reachable q x)
    (hU : ∀ u ∈ U, G.dist r u = 3)
    (x y w : V) (hx : x ∈ R ∪ U) (hy : y ∈ R ∪ U) (hne : x ≠ y)
    (hwd : G.dist r w = 2) (hexw : G.Adj w x) (heyw : G.Adj w y)
    (hcover : ∀ v, G.dist r v = 3 →
      v ∈ Q ∨ v ∈ U ∨ ∃ q ∈ Q, G.Adj q v) :
    ∃ D : Finset V, IsConnectedDominating G (D : Set V) ∧
      (D.filter (fun v => Even (G.dist r v) ∨ v ∈ I)).card ≤
        (I.filter (G.Adj r)).card + R.card + U.card := by
  classical
  let N := Finset.univ.filter (G.Adj r)
  let X := R ∪ U
  have hex (x : {x // x ∈ X}) : ∃ t, G.Adj t x.1 ∧ G.dist r t = 2 := by
    have hd : G.dist r x.1 = 3 := (Finset.mem_union.mp x.2).elim
      (fun hx => (hQ x.1 (hRQ hx)).1) (hU x.1)
    obtain ⟨t, he, ht⟩ := exists_previous_layer G hG r x.1 (by rw [hd]; decide)
    exact ⟨t, he, by omega⟩
  choose other hother using hex
  let pred : {x // x ∈ X} → V := fun v => if v.1 = x ∨ v.1 = y then w else other v
  have hpred (v : {x // x ∈ X}) :
      G.Adj (pred v) v.1 ∧ G.dist r (pred v) = 2 := by
    by_cases h : v.1 = x ∨ v.1 = y
    · simp only [pred, if_pos h]
      rcases h with h | h
      · exact ⟨h.symm ▸ hexw, hwd⟩
      · exact ⟨h.symm ▸ heyw, hwd⟩
    · simpa only [pred, if_neg h] using hother v
  let T := X.attach.image pred
  have hl : T.card < X.attach.card := by
    apply lt_of_le_of_ne Finset.card_image_le
    intro eq
    have inj := Finset.card_image_iff.mp eq
    let a : {x // x ∈ X} := ⟨x, hx⟩
    let b : {x // x ∈ X} := ⟨y, hy⟩
    have hab : pred a = pred b := by simp [pred, a, b]
    exact hne (congrArg Subtype.val (inj (Finset.mem_attach _ _) (Finset.mem_attach _ _) hab))
  have htc : T.card < R.card + U.card := by
    rw [Finset.card_attach] at hl
    exact lt_of_lt_of_le hl (Finset.card_union_le R U)
  have hTd (v : V) (hv : v ∈ T) : G.dist r v = 2 := by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv
    exact (hpred x).2
  have hxT {x : V} (hx : x ∈ X) : ∃ t ∈ T, G.Adj t x :=
    ⟨pred ⟨x, hx⟩, Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩,
      (hpred ⟨x, hx⟩).1⟩
  let D := ((insert r N) ∪ T) ∪ Q
  have hset : (D : Set V) = (({r} ∪ {u | G.Adj r u}) ∪ (T : Set V) ∪ (Q : Set V)) := by
    ext v
    simp [D, N, or_assoc]
  refine ⟨D, ?_, ?_⟩
  · rw [hset]
    apply radius_three_dominating_by_layer_attachment G hG r hr (T : Set V) (Q : Set V) hTd
    · intro q
      obtain ⟨x, hx, hrx⟩ := hR q
      exact ⟨x, hrx, hxT (Finset.mem_union_left _ hx)⟩
    · intro v hv
      rcases hcover v hv with hq | hu | ⟨q, hq, e⟩
      · exact Or.inl hq
      · obtain ⟨t, ht, e⟩ := hxT (Finset.mem_union_right _ hu)
        exact Or.inr ⟨t, Or.inl ht, e⟩
      · exact Or.inr ⟨q, Or.inr hq, e⟩
  · have hs : (D.filter (fun v => Even (G.dist r v) ∨ v ∈ I)) ⊆
        insert r ((I.filter (G.Adj r)) ∪ T) := by
      intro v hv
      obtain ⟨hv, hp⟩ := Finset.mem_filter.mp hv
      rcases Finset.mem_union.mp hv with h | hq
      · rcases Finset.mem_union.mp h with hm | ht
        · rcases Finset.mem_insert.mp hm with rfl | hn
          · exact Finset.mem_insert_self _ _
          · have e : G.Adj r v := by simpa [N] using hn
            have ho : ¬ Even (G.dist r v) := by rw [dist_eq_one_iff_adj.mpr e]; decide
            exact Finset.mem_insert_of_mem
              (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp.resolve_left ho, e⟩))
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ ht)
      · obtain ⟨he, hi⟩ := hQ v hq
        rw [he] at hp
        have ho : ¬ Even (3 : ℕ) := by decide
        exact (hi (hp.resolve_left ho)).elim
    have h1 := Finset.card_le_card hs
    have h2 := Finset.card_insert_le r ((I.filter (G.Adj r)) ∪ T)
    have h3 := Finset.card_union_le (I.filter (G.Adj r)) T
    omega


/-- The fixed-root bound follows if a common predecessor serves two
distinct demands, with the root outside the independent set. -/
theorem conjecture180_witnesses_of_dist_le_three_of_common_predecessor
    [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 3) (I : Finset V) (hI : G.IsIndepSet (I : Set V))
    (hri : r ∉ I) (R : Finset V)
    (hRQ : ∀ v ∈ R, G.dist r v = 3 ∧ v ∉ I)
    (hiR : G.IsIndepSet (R : Set V))
    (hR : ∀ q : {v | G.dist r v = 3 ∧ v ∉ I},
      ∃ x : {v | G.dist r v = 3 ∧ v ∉ I}, x.1 ∈ R ∧
        (G.induce {v | G.dist r v = 3 ∧ v ∉ I}).Reachable q x)
    (x y w : V)
    (hx : x ∈ R ∨ (x ∈ I ∧ G.dist r x = 3 ∧
      ¬ ∃ q, (G.dist r q = 3 ∧ q ∉ I) ∧ G.Adj q x))
    (hy : y ∈ R ∨ (y ∈ I ∧ G.dist r y = 3 ∧
      ¬ ∃ q, (G.dist r q = 3 ∧ q ∉ I) ∧ G.Adj q y))
    (hne : x ≠ y) (hwd : G.dist r w = 2) (hexw : G.Adj w x) (heyw : G.Adj w y) :
    ∃ (B : Finset V) (T : SimpleGraph V) (_ : DecidableRel T.Adj),
      I.filter (fun v => Even (G.dist r v)) ⊆ B ∧
      (G.induce (B : Set V)).IsBipartite ∧ T ≤ G ∧ T.IsTree ∧
      1 + I.card + (Finset.univ.filter (fun v => Even (G.dist r v))).card ≤
        (Finset.univ.filter (fun v => T.degree v = 1)).card + B.card := by
  classical
  let A := fun v => Even (G.dist r v)
  let paid := fun v => A v ∨ v ∈ I
  let S := I.filter A
  let Ione := I.filter (G.Adj r)
  let Q := Finset.univ.filter (fun v => G.dist r v = 3 ∧ v ∉ I)
  let U := I.filter (fun v => G.dist r v = 3 ∧ ¬ ∃ q ∈ Q, G.Adj q v)
  have hQ : ∀ q ∈ Q, G.dist r q = 3 ∧ q ∉ I := by simp [Q]
  have hU : ∀ u ∈ U, G.dist r u = 3 := by
    intro u hu
    exact (Finset.mem_filter.mp hu).2.1
  have hQset : (Q : Set V) = {v | G.dist r v = 3 ∧ v ∉ I} := by ext v; simp [Q]
  have hsRQ : R ⊆ Q := fun {_} hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRQ _ hx⟩
  have hRC : ∀ q : (Q : Set V), ∃ x : (Q : Set V), x.1 ∈ R ∧
      (G.induce (Q : Set V)).Reachable q x := by
    rw [hQset]
    exact hR
  have hx' : x ∈ R ∪ U := by simpa [U, Q] using hx
  have hy' : y ∈ R ∪ U := by simpa [U, Q] using hy
  obtain ⟨D, hD, hDc⟩ := radius_three_dominating_budget_of_common_predecessor G hG r hr I Q R U hQ hsRQ hRC
    hU x y w hx' hy' hne hwd hexw heyw (by
    intro v hv
    by_cases hi : v ∈ I
    · by_cases hc : ∃ q ∈ Q, G.Adj q v
      · exact Or.inr (Or.inr hc)
      · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hi, hv, hc⟩))
    · exact Or.inl (by simp [Q, hv, hi]))
  let P : Finset V := {r}
  let J := P ∪ R
  have hPR : Disjoint P R := Finset.disjoint_left.mpr (by
    intro v hp hv
    have h := (hQ v (hsRQ hv)).1
    obtain rfl := Finset.mem_singleton.mp hp
    simp at h)
  have hPc : P.card = 1 := Finset.card_singleton _
  have hiP : G.IsIndepSet (P : Set V) := by
    intro u hu v hv hne
    exact (hne ((Finset.mem_singleton.mp hu).trans (Finset.mem_singleton.mp hv).symm)).elim
  have hsep {x y : V} (hx : x ∈ P) (hy : y ∈ R) : ¬ G.Adj x y := by
    intro e
    have hl := (hQ y (hsRQ hy)).1
    obtain rfl := Finset.mem_singleton.mp hx
    rw [dist_eq_one_iff_adj.mpr e] at hl
    omega
  have hiJ : G.IsIndepSet (J : Set V) := by
    intro u hu v hv hne e
    rcases Finset.mem_union.mp hu with hp | hq <;>
      rcases Finset.mem_union.mp hv with hp' | hq'
    · exact hiP hp hp' hne e
    · exact hsep hp hq' e
    · exact hsep hp' hq e.symm
    · exact hiR hq hq' hne e
  have hIJ : Disjoint I J := Finset.disjoint_left.mpr (by
    intro v hi hv
    rcases Finset.mem_union.mp hv with hp | hq
    · obtain rfl := Finset.mem_singleton.mp hp
      exact hri hi
    · exact (hQ v (hsRQ hq)).2 hi)
  let B := I ∪ J
  have hcB : B.card = I.card + 1 + R.card := by
    change (I ∪ (P ∪ R)).card = _
    rw [Finset.card_union_of_disjoint hIJ, Finset.card_union_of_disjoint hPR, hPc]
    omega
  have hiu : Disjoint Ione U := Finset.disjoint_left.mpr (by
    intro v hv hu
    have ho := dist_eq_one_iff_adj.mpr (Finset.mem_filter.mp hv).2
    have ht := hU v hu
    omega)
  have hai : Ione ∪ U ⊆ I.filter (fun v => ¬ A v) := by
    intro v hv
    rcases Finset.mem_union.mp hv with ho | ht
    · obtain ⟨hi, he⟩ := Finset.mem_filter.mp ho
      exact Finset.mem_filter.mpr ⟨hi, by
        change ¬ Even (G.dist r v)
        rw [dist_eq_one_iff_adj.mpr he]
        decide⟩
    · obtain ⟨hi, _⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨hi, by
        change ¬ Even (G.dist r v)
        rw [hU v ht]
        decide⟩
  have hui := Finset.card_le_card hai
  rw [Finset.card_union_of_disjoint hiu] at hui
  have hpart := Finset.card_filter_add_card_filter_not (s := I) (p := A)
  change S.card + (I.filter (fun v => ¬ A v)).card = I.card at hpart
  change (D.filter paid).card ≤ Ione.card + R.card + U.card at hDc
  apply additive_leaf_bound_of_unrooted_budget G hG I hI A paid (fun _ => Iff.rfl)
  refine ⟨B, (Finset.filter_subset _ _).trans Finset.subset_union_left,
    bipartite_finset_union_of_indepSets G hI hiJ, D, ?_, hD⟩
  change (D.filter paid).card ≤ B.card - 1 - S.card
  omega


end WOWII180

#print axioms WOWII180.conjecture180_witnesses_of_no_large_extension

#print axioms WOWII180.conjecture180_witnesses_of_dist_le_three_of_covered_independent_vertex

#print axioms WOWII180.conjecture180_witnesses_of_dist_le_three_of_large_bipartite

#print axioms WOWII180.radius_three_dominating_budget_of_common_predecessor

#print axioms WOWII180.conjecture180_witnesses_of_dist_le_three_of_common_predecessor
