/-
SPDX-License-Identifier: MIT
WOWII #180 for roots of eccentricity at most two.
-/
import LeafBridge

namespace WOWII180
open SimpleGraph

variable {V : Type*}

private theorem covered_of_dist_le_two (G : SimpleGraph V) (hG : G.Connected)
    (r v : V) (h : G.dist r v ≤ 2) :
    v = r ∨ G.Adj r v ∨ ∃ u, G.Adj r u ∧ G.Adj u v := by
  obtain ⟨p, hp⟩ := (hG r v).exists_walk_length_eq_dist
  have hb : p.length ≤ 2 := hp ▸ h
  cases p with
  | nil => exact Or.inl rfl
  | @cons _ u _ e q =>
    cases q with
    | nil => exact Or.inr (Or.inl e)
    | @cons _ w _ f q =>
      cases q with
      | nil => exact Or.inr (Or.inr ⟨u, e, f⟩)
      | cons g q => simp at hb

private theorem root_closed_dominating [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (r : V) (hr : ∀ v, G.dist r v ≤ 2)
    (N : Finset V) (hN : ∀ v, v ∈ N ↔ G.Adj r v) :
    IsConnectedDominating G (↑(insert r N) : Set V) := by
  let S : Set V := ↑(insert r N)
  let rr : S := ⟨r, Finset.mem_insert_self _ _⟩
  have reach (v : S) : (G.induce S).Reachable rr v := by
    rcases Finset.mem_insert.mp v.2 with he | hv
    · rw [show v = rr from Subtype.ext he]
    · exact (show (G.induce S).Adj rr v from (hN v.1).mp hv).reachable
  have : Nonempty S := ⟨rr⟩
  refine ⟨SimpleGraph.Connected.mk (fun x y => (reach x).symm.trans (reach y)), ?_⟩
  intro v
  rcases covered_of_dist_le_two G hG r v (hr v) with he | e | ⟨u, hu, huv⟩
  · exact Or.inl (Finset.mem_insert.mpr (Or.inl he))
  · exact Or.inl (Finset.mem_insert_of_mem ((hN v).mpr e))
  · exact Or.inr ⟨u, Finset.mem_insert_of_mem ((hN u).mpr hu), huv⟩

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

/-- A fixed-root version of WOWII #180 for eccentricity at most two,
with an induced bipartite set retaining all even-distance pins. -/
theorem conjecture180_witnesses_of_dist_le_two [Fintype V] [Nontrivial V]
    [DecidableEq V] (G : SimpleGraph V) (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 2) (I : Finset V) (hI : G.IsIndepSet (I : Set V)) :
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
  have hcost : ((insert r N).filter paid).card ≤ 1 + I.card - S.card := by
    have hs : (insert r N).filter paid ⊆ insert r (I.filter (fun v => ¬ A v)) := by
      intro v hv
      obtain ⟨hv, hp⟩ := Finset.mem_filter.mp hv
      rcases Finset.mem_insert.mp hv with he | hn
      · exact Finset.mem_insert.mpr (.inl he)
      · have hvn := hodd ((hN v).mp hn)
        exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hp.resolve_left hvn, hvn⟩)
    have hh := (Finset.card_le_card hs).trans (Finset.card_insert_le _ _)
    have hf := Finset.card_filter_add_card_filter_not (s := I) (p := A)
    change S.card + (I.filter (fun v => ¬ A v)).card = I.card at hf
    omega
  apply additive_leaf_bound_of_unrooted_budget G hG I hI A paid (fun _ => Iff.rfl)
  change ∃ B : Finset V, S ⊆ B ∧ (G.induce (B : Set V)).IsBipartite ∧ _
  by_cases hlarge : ∃ B : Finset V, I ⊆ B ∧ (G.induce (B : Set V)).IsBipartite ∧
      I.card + 2 ≤ B.card
  · obtain ⟨B, hIB, hB, hBcard⟩ := hlarge
    exact ⟨B, (Finset.filter_subset _ _).trans hIB, hB, insert r N,
      by change ((insert r N).filter paid).card ≤ B.card - 1 - S.card; omega, root_closed_dominating G hG r hr N hN⟩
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
  refine ⟨B, (Finset.filter_subset _ _).trans Finset.subset_union_left,
    bipartite_finset_union_of_indepSets G hI hP, ?_⟩
  by_cases hri : r ∈ I
  · have hNI {u : V} (hu : u ∈ N) : u ∉ I := by
      intro hui
      have e := (hN u).mp hu
      exact hI hri hui e.ne e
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
    rcases covered_of_dist_le_two G hG r x (hr x) with he | e | ⟨u, hu, hux⟩
    · obtain ⟨u, hu⟩ := hNne
      exact Or.inr ⟨u, hu, he ▸ ((hN u).mp hu).symm⟩
    · exact Or.inl ((hN x).mpr e)
    · exact Or.inr ⟨u, (hN u).mpr hu, hux⟩
  · by_cases hI1 : ∃ u ∈ I, G.Adj r u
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
      by_cases hx : x ∉ I
      · exact Or.inl ((hR x).mpr hx)
      · have hx' : x ∈ I := not_not.mp hx
        rcases covered_of_dist_le_two G hG r x (hr x) with he | e | ⟨u, _, hux⟩
        · exact (hri (he ▸ hx')).elim
        · exact Or.inr ⟨r, hrR, e⟩
        · exact Or.inr ⟨u, (hR u).mpr (fun hui => hI hui hx' hux.ne hux), hux⟩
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
      rcases covered_of_dist_le_two G hG r x (hr x) with he | e | ⟨u, hu, hux⟩
      · obtain ⟨u, hu⟩ := hNne
        exact Or.inr ⟨u, hu, he ▸ ((hN u).mp hu).symm⟩
      · exact Or.inl ((hN x).mpr e)
      · exact Or.inr ⟨u, (hN u).mpr hu, hux⟩

/-- WOWII #180 if some root maximizing the even-side size has eccentricity
at most two. In particular this holds on every connected graph of diameter
at most two. -/
theorem conjecture180_of_max_even_root_dist_le_two [Fintype V] [Nontrivial V]
    [DecidableEq V] (G : SimpleGraph V) (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 2)
    (hmax : ∀ x : V, (Finset.univ.filter (fun v => Even (G.dist x v))).card ≤
      (Finset.univ.filter (fun v => Even (G.dist r v))).card) :
    let sizes := Finset.univ.image
      (fun x : V => (Finset.univ.filter (fun v => Even (G.dist x v))).card)
    ∃ (B : Finset V) (T : SimpleGraph V) (_ : DecidableRel T.Adj),
      (G.induce (B : Set V)).IsBipartite ∧ T ≤ G ∧ T.IsTree ∧
      1 + G.indepNum + sizes.max' (by simp [sizes]) ≤
        (Finset.univ.filter (fun v => T.degree v = 1)).card + B.card := by
  classical
  let evenSize := fun x : V => (Finset.univ.filter (fun v => Even (G.dist x v))).card
  let sizes := Finset.univ.image evenSize
  let M := sizes.max' (by simp [sizes])
  obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (show M ∈ sizes from Finset.max'_mem _ _)
  obtain ⟨I, hi, hcard⟩ := G.exists_isNIndepSet_indepNum
  obtain ⟨B, T, i, _, hb, hTG, ht, hbound⟩ :=
    conjecture180_witnesses_of_dist_le_two G hG r hr I hi
  refine ⟨B, T, i, hb, hTG, ht, ?_⟩
  change 1 + G.indepNum + M ≤ _
  rw [← hx, ← hcard]
  exact (Nat.add_le_add_left (hmax x) (1 + I.card)).trans hbound

/-- An end-to-end diameter-at-most-two corollary. -/
theorem conjecture180_of_diameter_le_two [Fintype V] [Nontrivial V]
    [DecidableEq V] (G : SimpleGraph V) (hG : G.Connected)
    (hdiam : ∀ r v, G.dist r v ≤ 2) :
    let sizes := Finset.univ.image
      (fun x : V => (Finset.univ.filter (fun v => Even (G.dist x v))).card)
    ∃ (B : Finset V) (T : SimpleGraph V) (_ : DecidableRel T.Adj),
      (G.induce (B : Set V)).IsBipartite ∧ T ≤ G ∧ T.IsTree ∧
      1 + G.indepNum + sizes.max' (by simp [sizes]) ≤
        (Finset.univ.filter (fun v => T.degree v = 1)).card + B.card := by
  classical
  let evenSize := fun x : V => (Finset.univ.filter (fun v => Even (G.dist x v))).card
  let sizes := Finset.univ.image evenSize
  let M := sizes.max' (by simp [sizes])
  obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (show M ∈ sizes from Finset.max'_mem _ _)
  apply conjecture180_of_max_even_root_dist_le_two G hG r (hdiam r)
  intro x
  change evenSize x ≤ evenSize r
  rw [hr]
  exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)

end WOWII180

#print axioms WOWII180.conjecture180_witnesses_of_dist_le_two
#print axioms WOWII180.conjecture180_of_max_even_root_dist_le_two
#print axioms WOWII180.conjecture180_of_diameter_le_two
