/-
SPDX-License-Identifier: MIT
Component selection and the residual radius-three proof.
-/
import RadiusThreeTight

namespace WOWII180
open SimpleGraph

variable {V : Type*}

/-- A partial transversal of the components extends to an independent
transversal, preserving all prescribed representatives. -/
theorem exists_component_representatives_containing [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (Q P : Finset V)
    (hPQ : P ⊆ Q)
    (hP : ∀ x y : (Q : Set V), x.1 ∈ P → y.1 ∈ P →
      (G.induce (Q : Set V)).Reachable x y → x = y) :
    ∃ R : Finset V, P ⊆ R ∧ R ⊆ Q ∧ G.IsIndepSet (R : Set V) ∧
      (∀ q : (Q : Set V), ∃ x : (Q : Set V), x.1 ∈ R ∧
        (G.induce (Q : Set V)).Reachable q x) ∧
      (∀ x y : (Q : Set V), x.1 ∈ R → y.1 ∈ R →
        (G.induce (Q : Set V)).Reachable x y → x = y) := by
  classical
  let H := G.induce (Q : Set V)
  let _ : Fintype (Q : Set V) := Fintype.ofFinite _
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hsurj (c : H.ConnectedComponent) : ∃ x : (Q : Set V),
      H.connectedComponentMk x = c ∧
        ((∃ y : (Q : Set V), y.1 ∈ P ∧ H.connectedComponentMk y = c) → x.1 ∈ P) := by
    by_cases h : ∃ y : (Q : Set V), y.1 ∈ P ∧ H.connectedComponentMk y = c
    · obtain ⟨y, hy, he⟩ := h
      exact ⟨y, he, fun _ => hy⟩
    · obtain ⟨y, hy⟩ : ∃ y, H.connectedComponentMk y = c :=
        c.ind (fun y => ⟨y, rfl⟩)
      exact ⟨y, hy, fun he => (h he).elim⟩
  choose rep hrep using hsurj
  let R := Finset.univ.image (fun c => (rep c).1)
  have hval {x : V} (hx : x ∈ R) : ∃ c, (rep c).1 = x := by
    obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hx
    exact ⟨c, hc⟩
  refine ⟨R, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    let xx : (Q : Set V) := ⟨x, hPQ hx⟩
    let c := H.connectedComponentMk xx
    have hpr : (rep c).1 ∈ P := (hrep c).2 ⟨xx, hx, rfl⟩
    have he : rep c = xx := hP _ _ hpr hx (ConnectedComponent.exact (hrep c).1)
    exact Finset.mem_image.mpr ⟨c, Finset.mem_univ _, congrArg Subtype.val he⟩
  · intro x hx
    obtain ⟨c, rfl⟩ := hval hx
    exact (rep c).2
  · intro x hx y hy hne hadj
    obtain ⟨cx, rfl⟩ := hval hx
    obtain ⟨cy, rfl⟩ := hval hy
    have he : H.connectedComponentMk (rep cx) = H.connectedComponentMk (rep cy) :=
      ConnectedComponent.sound (show H.Adj (rep cx) (rep cy) from hadj).reachable
    rw [(hrep cx).1, (hrep cy).1] at he
    exact hne (congrArg (fun c => (rep c).1) he)
  · intro q
    let c := H.connectedComponentMk q
    refine ⟨rep c, Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩, ?_⟩
    exact ConnectedComponent.exact (hrep c).1.symm
  · intro x y hx hy he
    obtain ⟨cx, hcx⟩ := hval hx
    obtain ⟨cy, hcy⟩ := hval hy
    have hx' : rep cx = x := Subtype.ext hcx
    have hy' : rep cy = y := Subtype.ext hcy
    have hc := ConnectedComponent.sound (hx'.symm ▸ hy'.symm ▸ he)
    rw [(hrep cx).1, (hrep cy).1] at hc
    exact hx'.symm.trans ((congrArg rep hc).trans hy')

theorem conjecture180_witnesses_of_dist_le_three_of_common_predecessor_components
    [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 3) (I : Finset V) (hI : G.IsIndepSet (I : Set V))
    (hri : r ∉ I) (x y w : V)
    (hxd : G.dist r x = 3) (hyd : G.dist r y = 3)
    (hx : x ∈ I → ¬ ∃ q, (G.dist r q = 3 ∧ q ∉ I) ∧ G.Adj q x)
    (hy : y ∈ I → ¬ ∃ q, (G.dist r q = 3 ∧ q ∉ I) ∧ G.Adj q y)
    (hsep : ∀ (hx : x ∉ I) (hy : y ∉ I),
      ¬ (G.induce {v | G.dist r v = 3 ∧ v ∉ I}).Reachable
        ⟨x, hxd, hx⟩ ⟨y, hyd, hy⟩)
    (hne : x ≠ y) (hwd : G.dist r w = 2) (hexw : G.Adj w x) (heyw : G.Adj w y) :
    ∃ (B : Finset V) (T : SimpleGraph V) (_ : DecidableRel T.Adj),
      I.filter (fun v => Even (G.dist r v)) ⊆ B ∧
      (G.induce (B : Set V)).IsBipartite ∧ T ≤ G ∧ T.IsTree ∧
      1 + I.card + (Finset.univ.filter (fun v => Even (G.dist r v))).card ≤
        (Finset.univ.filter (fun v => T.degree v = 1)).card + B.card := by
  classical
  let Q : Finset V := Finset.univ.filter (fun v => G.dist r v = 3 ∧ v ∉ I)
  let P := ({x,y} : Finset V) ∩ Q
  have hQ : (Q : Set V) = {v | G.dist r v = 3 ∧ v ∉ I} := by ext v; simp [Q]
  have hsel : ∀ a b : (Q : Set V), a.1 ∈ P → b.1 ∈ P →
      (G.induce (Q : Set V)).Reachable a b → a = b := by
    have hcross (a b : (Q : Set V)) (ha : a.1 = x) (hb : b.1 = y) :
        ¬ (G.induce (Q : Set V)).Reachable a b := by
      intro he
      have step : ∀ a b : {v | G.dist r v = 3 ∧ v ∉ I},
          a.1 = x → b.1 = y →
          (G.induce {v | G.dist r v = 3 ∧ v ∉ I}).Reachable a b → False := by
        intro a b ha hb hab
        have hxa : x ∉ I := ha ▸ a.2.2
        have hyb : y ∉ I := hb ▸ b.2.2
        have ea : a = ⟨x, hxd, hxa⟩ := Subtype.ext ha
        have eb : b = ⟨y, hyd, hyb⟩ := Subtype.ext hb
        exact hsep hxa hyb (ea ▸ eb ▸ hab)
      have step' : ∀ a b : (Q : Set V), a.1 = x → b.1 = y →
          (G.induce (Q : Set V)).Reachable a b → False := by
        rw [hQ]
        exact step
      exact step' a b ha hb he
    intro a b ha hb hrab
    have ha' := (Finset.mem_inter.mp ha).1
    have hb' := (Finset.mem_inter.mp hb).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb'
    rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb'
    · exact Subtype.ext (ha'.trans hb'.symm)
    · exact (hcross a b ha' hb' hrab).elim
    · exact (hcross b a hb' ha' hrab.symm).elim
    · exact Subtype.ext (ha'.trans hb'.symm)
  obtain ⟨R, hPR, hRQ, hiR, hR, _⟩ :=
    exists_component_representatives_containing G Q P Finset.inter_subset_right hsel
  have hrQ : ∀ v ∈ R, G.dist r v = 3 ∧ v ∉ I := fun v hv => (Finset.mem_filter.mp (hRQ hv)).2
  rw [hQ] at hR
  apply conjecture180_witnesses_of_dist_le_three_of_common_predecessor G hG r hr I hI hri
    R hrQ hiR hR x y w ?_ ?_ hne hwd hexw heyw
  · by_cases hxi : x ∈ I
    · exact Or.inr ⟨hxi, hxd, hx hxi⟩
    · exact Or.inl (hPR (by simp [P, Q, hxd, hxi]))
  · by_cases hyi : y ∈ I
    · exact Or.inr ⟨hyi, hyd, hy hyi⟩
    · exact Or.inl (hPR (by simp [P, Q, hyd, hyi]))

private theorem indep_insert [DecidableEq V] (G : SimpleGraph V) (F : Finset V)
    (hF : G.IsIndepSet (F : Set V)) (a : V) (ha : ∀ v ∈ F, ¬ G.Adj a v) :
    G.IsIndepSet (↑(insert a F) : Set V) := by
  intro x hx y hy hne e
  have hx' := Finset.mem_insert.mp hx
  have hy' := Finset.mem_insert.mp hy
  rcases hx' with ex | hx' <;> rcases hy' with ey | hy'
  · exact hne (ex.trans ey.symm)
  · exact ha _ hy' (ex ▸ e)
  · exact ha _ hx' (ey ▸ e.symm)
  · exact hF hx' hy' hne e

/-- With all first-layer vertices in the prescribed independent set, a
second-layer vertex missing the independent portion of layer three yields
a bipartite witness with two additional vertices beyond the transversal. -/
theorem conjecture180_witnesses_of_dist_le_three_of_paid_neighbors_gap
    [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 3) (I : Finset V) (hI : G.IsIndepSet (I : Set V))
    (hri : r ∉ I) (hpaid : ∀ v, G.Adj r v → v ∈ I)
    (a : V) (ha : G.dist r a = 2)
    (hmiss : ∀ v ∈ I, G.dist r v = 3 → ¬ G.Adj a v) :
    ∃ (B : Finset V) (T : SimpleGraph V) (_ : DecidableRel T.Adj),
      I.filter (fun v => Even (G.dist r v)) ⊆ B ∧
      (G.induce (B : Set V)).IsBipartite ∧ T ≤ G ∧ T.IsTree ∧
      1 + I.card + (Finset.univ.filter (fun v => Even (G.dist r v))).card ≤
        (Finset.univ.filter (fun v => T.degree v = 1)).card + B.card := by
  classical
  let Q := Finset.univ.filter (fun v => G.dist r v = 3 ∧ v ∉ I)
  let I₁ := I.filter (fun v => G.dist r v = 1)
  let I₃ := I.filter (fun v => G.dist r v = 3)
  have hzero {v : V} (hv : v ∈ I) : G.dist r v ≠ 0 := by
    intro h
    exact hri ((hG.dist_eq_zero_iff.mp h) ▸ hv)
  have htwo {v : V} (hv : v ∈ I) : G.dist r v ≠ 2 := by
    intro h
    obtain ⟨p, ep, hp⟩ := exists_previous_layer G hG r v (by omega)
    have pr : G.Adj r p := dist_eq_one_iff_adj.mp (by omega)
    exact hI (hpaid p pr) hv ep.ne ep
  have hIunion : I₁ ∪ I₃ = I := by
    ext v
    simp only [I₁, I₃, Finset.mem_union, Finset.mem_filter]
    constructor
    · exact fun h => h.elim And.left And.left
    · intro hv
      have hp := hr v
      have hq := hzero hv
      have ht := htwo hv
      by_cases ho : G.dist r v = 1
      · exact Or.inl ⟨hv, ho⟩
      · exact Or.inr ⟨hv, by omega⟩
  obtain ⟨R, hRQ, hiR, hR⟩ := exists_independent_component_representatives G Q
  have hRdata (v : V) (hv : v ∈ R) : G.dist r v = 3 ∧ v ∉ I :=
    (Finset.mem_filter.mp (hRQ hv)).2
  have hrQ : (Q : Set V) = {v | G.dist r v = 3 ∧ v ∉ I} := by ext v; simp [Q]
  rw [hrQ] at hR
  let X := insert r (insert a I₃)
  let Y := I₁ ∪ R
  let B := X ∪ Y
  have hi₃ : G.IsIndepSet (I₃ : Set V) := hI.mono (Finset.filter_subset _ _)
  have ha₃ (v : V) (hv : v ∈ I₃) : ¬ G.Adj a v := by
    obtain ⟨hi, hd⟩ := Finset.mem_filter.mp hv
    exact hmiss v hi hd
  have hra {v : V} (h : G.Adj r v) : G.dist r v = 1 := dist_eq_one_iff_adj.mpr h
  have hiX : G.IsIndepSet (X : Set V) := by
    refine indep_insert G (insert a I₃) (indep_insert G I₃ hi₃ a ha₃) r ?_
    intro v hv e
    rcases Finset.mem_insert.mp hv with rfl | hv
    · have hh := hra e
      omega
    · have hh := (Finset.mem_filter.mp hv).2
      have hh' := hra e
      omega
  have hiY : G.IsIndepSet (Y : Set V) := by
    intro u hu v hv hne e
    rcases Finset.mem_union.mp hu with h1 | h3 <;> rcases Finset.mem_union.mp hv with h1' | h3'
    · exact hI (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h1').1 hne e
    · have h := layer_distance_le_succ_of_adj G hG r e
      have hd := (Finset.mem_filter.mp h1).2
      have hd' := (hRdata _ h3').1
      omega
    · have h := layer_distance_le_succ_of_adj G hG r e.symm
      have hd := (Finset.mem_filter.mp h1').2
      have hd' := (hRdata _ h3).1
      omega
    · exact hiR h3 h3' hne e
  have hIXY : I ⊆ B := by
    intro v hv
    rw [← hIunion] at hv
    exact (Finset.mem_union.mp hv).elim
      (fun h => Finset.mem_union_right _ (Finset.mem_union_left _ h))
      (fun h => Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))
  have hdis : Disjoint X Y := Finset.disjoint_left.mpr (by
    intro v hx hy
    rcases Finset.mem_union.mp hy with h1 | h3
    · have hd := (Finset.mem_filter.mp h1).2
      rcases Finset.mem_insert.mp hx with rfl | hx
      · simp at hd
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · omega
        · have hh := (Finset.mem_filter.mp hx).2
          omega
    · obtain ⟨hd, hnot⟩ := hRdata v h3
      rcases Finset.mem_insert.mp hx with rfl | hx
      · simp at hd
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · omega
        · exact hnot (Finset.mem_filter.mp hx).1)
  have hd₁ : Disjoint I₁ R := Finset.disjoint_left.mpr (fun v hv hR =>
    (hRdata v hR).2 (Finset.mem_filter.mp hv).1)
  have hd₂ : Disjoint I₁ I₃ := Finset.disjoint_left.mpr (by
    intro v h1 h3
    have hi := (Finset.mem_filter.mp h1).2
    have hj := (Finset.mem_filter.mp h3).2
    omega)
  have hna : a ∉ I₃ := by
    intro h
    have hh := (Finset.mem_filter.mp h).2
    omega
  have hnr : r ∉ insert a I₃ := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · simp [← h] at ha
    · exact hri (Finset.mem_filter.mp h).1
  have hcard : I.card + R.card + 2 ≤ B.card := by
    have hIc := Finset.card_union_of_disjoint hd₂
    rw [hIunion] at hIc
    change _ ≤ (X ∪ Y).card
    rw [Finset.card_union_of_disjoint hdis]
    change _ ≤ (insert r (insert a I₃)).card + (I₁ ∪ R).card
    rw [Finset.card_insert_of_notMem hnr, Finset.card_insert_of_notMem hna,
      Finset.card_union_of_disjoint hd₁]
    omega
  exact conjecture180_witnesses_of_dist_le_three_of_large_bipartite G hG r hr I hI R B
    hRdata hR ((Finset.filter_subset _ _).trans hIXY)
    (bipartite_finset_union_of_indepSets G hiX hiY) hcard

/-- The radius-three bound when all first-layer vertices belong to I. -/
theorem conjecture180_witnesses_of_dist_le_three_of_paid_neighbors
    [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 3) (I : Finset V) (hI : G.IsIndepSet (I : Set V))
    (hpaid : ∀ v, G.Adj r v → v ∈ I) :
    ∃ (B : Finset V) (T : SimpleGraph V) (_ : DecidableRel T.Adj),
      I.filter (fun v => Even (G.dist r v)) ⊆ B ∧
      (G.induce (B : Set V)).IsBipartite ∧ T ≤ G ∧ T.IsTree ∧
      1 + I.card + (Finset.univ.filter (fun v => Even (G.dist r v))).card ≤
        (Finset.univ.filter (fun v => T.degree v = 1)).card + B.card := by
  classical
  by_cases hri : r ∈ I
  · exact conjecture180_witnesses_of_dist_le_three_of_root_mem G hG r hr I hI hri
  by_cases hQ : ∃ q, G.dist r q = 3 ∧ q ∉ I
  · obtain ⟨q, hqd, hqI⟩ := hQ
    obtain ⟨a, haq, ha⟩ := exists_previous_layer G hG r q (by omega)
    have ha₂ : G.dist r a = 2 := by omega
    by_cases hmiss : ∀ v ∈ I, G.dist r v = 3 → ¬ G.Adj a v
    · exact conjecture180_witnesses_of_dist_le_three_of_paid_neighbors_gap
        G hG r hr I hI hri hpaid a ha₂ hmiss
    push Not at hmiss
    obtain ⟨u, huI, hud, hau⟩ := hmiss
    by_cases hcov : ∃ z, (G.dist r z = 3 ∧ z ∉ I) ∧ G.Adj z u
    · obtain ⟨z, ⟨hzd, hzI⟩, hzu⟩ := hcov
      exact conjecture180_witnesses_of_dist_le_three_of_covered_independent_vertex
        G hG r hr I hI hri u z huI hud hzI hzd hzu
    · exact conjecture180_witnesses_of_dist_le_three_of_common_predecessor_components
        G hG r hr I hI hri q u a hqd hud
        (fun h => (hqI h).elim) (fun _ => hcov)
        (fun _ hu => (hu huI).elim) (fun h => hqI (h ▸ huI)) ha₂ haq hau
  · by_cases hB : ∃ B : Finset V, I ⊆ B ∧ (G.induce (B : Set V)).IsBipartite ∧
        I.card + 2 ≤ B.card
    · obtain ⟨B, hIB, hb, hcard⟩ := hB
      apply conjecture180_witnesses_of_dist_le_three_of_large_bipartite G hG r hr I hI
        ∅ B (by simp) ?_ ((Finset.filter_subset _ _).trans hIB) hb (by simpa using hcard)
      intro q
      exact (hQ ⟨q.1, q.2⟩).elim
    · exact conjecture180_witnesses_of_no_large_extension G hG r I hI hB

/-- If every component contains an admissible vertex, choose an
independent transversal consisting only of admissible vertices. -/
theorem exists_component_representatives_satisfying [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (Q : Finset V) (ok : V → Prop)
    (h : ∀ q : (Q : Set V), ∃ x : (Q : Set V),
      (G.induce (Q : Set V)).Reachable q x ∧ ok x.1) :
    ∃ R : Finset V, (∀ v ∈ R, ok v) ∧ R ⊆ Q ∧ G.IsIndepSet (R : Set V) ∧
      (∀ q : (Q : Set V), ∃ x : (Q : Set V), x.1 ∈ R ∧
        (G.induce (Q : Set V)).Reachable q x) := by
  classical
  let H := G.induce (Q : Set V)
  let _ : Fintype (Q : Set V) := Fintype.ofFinite _
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hsurj (c : H.ConnectedComponent) : ∃ x : (Q : Set V),
      H.connectedComponentMk x = c ∧ ok x.1 := by
    refine c.ind (fun q => ?_)
    obtain ⟨x, hr, hx⟩ := h q
    exact ⟨x, ConnectedComponent.sound hr.symm, hx⟩
  choose rep hrep using hsurj
  let R := Finset.univ.image (fun c => (rep c).1)
  have hval {x : V} (hx : x ∈ R) : ∃ c, (rep c).1 = x := by
    obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hx
    exact ⟨c, hc⟩
  refine ⟨R, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨c, rfl⟩ := hval hx
    exact (hrep c).2
  · intro x hx
    obtain ⟨c, rfl⟩ := hval hx
    exact (rep c).2
  · intro x hx y hy hne hadj
    obtain ⟨cx, rfl⟩ := hval hx
    obtain ⟨cy, rfl⟩ := hval hy
    have he : H.connectedComponentMk (rep cx) = H.connectedComponentMk (rep cy) :=
      ConnectedComponent.sound (show H.Adj (rep cx) (rep cy) from hadj).reachable
    rw [(hrep cx).1, (hrep cy).1] at he
    exact hne (congrArg (fun c => (rep c).1) he)
  · intro q
    let c := H.connectedComponentMk q
    refine ⟨rep c, Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩, ?_⟩
    exact ConnectedComponent.exact (hrep c).1.symm


/-- If a second-layer vertex outside I has a nonneighbor in each of the
retained third-layer components, all component representatives can avoid
it. Adding that vertex and the root pays the ordinary three-layer budget. -/
theorem conjecture180_witnesses_of_dist_le_three_of_avoiding_representatives
    [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 3) (I : Finset V) (hI : G.IsIndepSet (I : Set V))
    (hri : r ∉ I) (a : V) (haI : a ∉ I) (ha : G.dist r a = 2)
    (hav : ∀ q : {v | G.dist r v = 3 ∧ v ∉ I},
      ∃ x : {v | G.dist r v = 3 ∧ v ∉ I},
        (G.induce {v | G.dist r v = 3 ∧ v ∉ I}).Reachable q x ∧ ¬ G.Adj a x.1) :
    ∃ (B : Finset V) (T : SimpleGraph V) (_ : DecidableRel T.Adj),
      I.filter (fun v => Even (G.dist r v)) ⊆ B ∧
      (G.induce (B : Set V)).IsBipartite ∧ T ≤ G ∧ T.IsTree ∧
      1 + I.card + (Finset.univ.filter (fun v => Even (G.dist r v))).card ≤
        (Finset.univ.filter (fun v => T.degree v = 1)).card + B.card := by
  classical
  let Q := Finset.univ.filter (fun v => G.dist r v = 3 ∧ v ∉ I)
  have hQ : (Q : Set V) = {v | G.dist r v = 3 ∧ v ∉ I} := by ext v; simp [Q]
  have hav' : ∀ q : (Q : Set V), ∃ x : (Q : Set V),
      (G.induce (Q : Set V)).Reachable q x ∧ ¬ G.Adj a x.1 := by
    rw [hQ]
    exact hav
  obtain ⟨R, hRavoid, hRQ, hiR, hR⟩ :=
    exists_component_representatives_satisfying G Q (fun v => ¬ G.Adj a v) hav'
  rw [hQ] at hR
  have hRdata (v : V) (hv : v ∈ R) : G.dist r v = 3 ∧ v ∉ I :=
    (Finset.mem_filter.mp (hRQ hv)).2
  let J := insert r (insert a R)
  have hiJ : G.IsIndepSet (J : Set V) := by
    refine indep_insert G (insert a R) (indep_insert G R hiR a hRavoid) r ?_
    intro v hv e
    have he := dist_eq_one_iff_adj.mpr e
    rcases Finset.mem_insert.mp hv with rfl | hv
    · omega
    · have hd := (hRdata _ hv).1
      omega
  have hIJ : Disjoint I J := Finset.disjoint_left.mpr (by
    intro v hv hJ
    rcases Finset.mem_insert.mp hJ with rfl | hJ
    · exact hri hv
    · rcases Finset.mem_insert.mp hJ with rfl | hJ
      · exact haI hv
      · exact (hRdata _ hJ).2 hv)
  have hna : a ∉ R := by
    intro h
    have hd := (hRdata _ h).1
    omega
  have hnr : r ∉ insert a R := by
    intro h
    rcases Finset.mem_insert.mp h with he | h
    · simp [← he] at ha
    · have hd := (hRdata _ h).1
      simp at hd
  have hc : I.card + R.card + 2 ≤ (I ∪ J).card := by
    rw [Finset.card_union_of_disjoint hIJ]
    change _ ≤ I.card + (insert r (insert a R)).card
    rw [Finset.card_insert_of_notMem hnr, Finset.card_insert_of_notMem hna]
    omega
  exact conjecture180_witnesses_of_dist_le_three_of_large_bipartite G hG r hr I hI R (I ∪ J)
    hRdata hR ((Finset.filter_subset _ _).trans Finset.subset_union_left)
    (bipartite_finset_union_of_indepSets G hI hiJ) hc

/-- Move a third-layer vertex anticomplete to I to I's color if a suitable
second-layer vertex misses every other retained third-layer component. -/
theorem conjecture180_witnesses_of_dist_le_three_of_move_representative
    [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 3) (I : Finset V) (hI : G.IsIndepSet (I : Set V))
    (hri : r ∉ I) (a : V) (haI : a ∉ I) (ha : G.dist r a = 2)
    (q : {v | G.dist r v = 3 ∧ v ∉ I}) (hqI : ∀ v ∈ I, ¬ G.Adj q.1 v)
    (hmiss : ∀ x : {v | G.dist r v = 3 ∧ v ∉ I},
      ¬ (G.induce {v | G.dist r v = 3 ∧ v ∉ I}).Reachable q x → ¬ G.Adj a x.1) :
    ∃ (B : Finset V) (T : SimpleGraph V) (_ : DecidableRel T.Adj),
      I.filter (fun v => Even (G.dist r v)) ⊆ B ∧
      (G.induce (B : Set V)).IsBipartite ∧ T ≤ G ∧ T.IsTree ∧
      1 + I.card + (Finset.univ.filter (fun v => Even (G.dist r v))).card ≤
        (Finset.univ.filter (fun v => T.degree v = 1)).card + B.card := by
  classical
  let Q := Finset.univ.filter (fun v => G.dist r v = 3 ∧ v ∉ I)
  let P : Finset V := {q.1}
  have hQ : (Q : Set V) = {v | G.dist r v = 3 ∧ v ∉ I} := by ext v; simp [Q]
  have hPQ : P ⊆ Q := by
    intro v hv
    have he := Finset.mem_singleton.mp hv
    subst v
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩
  obtain ⟨R, hPR, hRQ, hiR, hR, huniq⟩ :=
    exists_component_representatives_containing G Q P hPQ (by
      intro x y hx hy _
      exact Subtype.ext ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm))
  have hqR : q.1 ∈ R := hPR (Finset.mem_singleton_self _)
  have hRdata (v : V) (hv : v ∈ R) : G.dist r v = 3 ∧ v ∉ I :=
    (Finset.mem_filter.mp (hRQ hv)).2
  rw [hQ] at hR huniq
  let R' := R.erase q.1
  let J := insert r (insert a R')
  let I' := insert q.1 I
  have hi' : G.IsIndepSet (I' : Set V) := indep_insert G I hI q.1 hqI
  have haR (v : V) (hv : v ∈ R') : ¬ G.Adj a v := by
    obtain ⟨hne, hvR⟩ := Finset.mem_erase.mp hv
    let x : {v | G.dist r v = 3 ∧ v ∉ I} := ⟨v, hRdata v hvR⟩
    exact hmiss x (fun he => hne (congrArg Subtype.val (huniq q x hqR hvR he).symm))
  have hiJ : G.IsIndepSet (J : Set V) := by
    refine indep_insert G (insert a R')
      (indep_insert G R' (hiR.mono (Finset.erase_subset _ _)) a haR) r ?_
    intro v hv e
    have he := dist_eq_one_iff_adj.mpr e
    rcases Finset.mem_insert.mp hv with rfl | hv
    · omega
    · have hd := (hRdata _ (Finset.mem_erase.mp hv).2).1
      omega
  have qd : G.dist r q.1 = 3 := q.2.1
  have hdis : Disjoint I' J := Finset.disjoint_left.mpr (by
    intro v hv hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rcases Finset.mem_insert.mp hv with eq | hi
      · simp [← eq] at qd
      · exact hri hi
    · rcases Finset.mem_insert.mp hj with rfl | hj
      · rcases Finset.mem_insert.mp hv with eq | hi
        · rw [eq, qd] at ha
          omega
        · exact haI hi
      · obtain ⟨hne, hvR⟩ := Finset.mem_erase.mp hj
        exact (Finset.mem_insert.mp hv).elim hne (hRdata _ hvR).2)
  have hna : a ∉ R' := by
    intro h
    have hd := (hRdata _ (Finset.mem_erase.mp h).2).1
    omega
  have hnr : r ∉ insert a R' := by
    intro h
    rcases Finset.mem_insert.mp h with he | h
    · simp [← he] at ha
    · have hd := (hRdata _ (Finset.mem_erase.mp h).2).1
      simp at hd
  have hc : I.card + R.card + 2 ≤ (I' ∪ J).card := by
    rw [Finset.card_union_of_disjoint hdis]
    change _ ≤ (insert q.1 I).card + (insert r (insert a R')).card
    rw [Finset.card_insert_of_notMem q.2.2, Finset.card_insert_of_notMem hnr,
      Finset.card_insert_of_notMem hna, Finset.card_erase_of_mem hqR]
    have hp : 0 < R.card := Finset.card_pos.mpr ⟨q.1, hqR⟩
    omega
  exact conjecture180_witnesses_of_dist_le_three_of_large_bipartite G hG r hr I hI R (I' ∪ J)
    hRdata hR ((Finset.filter_subset _ _).trans
      ((Finset.subset_insert _ _).trans Finset.subset_union_left))
    (bipartite_finset_union_of_indepSets G hi' hiJ) hc

/-- A third-layer point all of whose predecessors touch a fixed
independent-set vertex cannot obstruct the radius-three bound. -/
theorem conjecture180_witnesses_of_dist_le_three_of_trapped_vertex
    [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 3) (I : Finset V) (hI : G.IsIndepSet (I : Set V))
    (hri : r ∉ I) (p : V) (hpI : p ∈ I)
    (q : {v | G.dist r v = 3 ∧ v ∉ I})
    (htrap : ∀ a, G.dist r a = 2 → G.Adj a q.1 → G.Adj p a) :
    ∃ (B : Finset V) (T : SimpleGraph V) (_ : DecidableRel T.Adj),
      I.filter (fun v => Even (G.dist r v)) ⊆ B ∧
      (G.induce (B : Set V)).IsBipartite ∧ T ≤ G ∧ T.IsTree ∧
      1 + I.card + (Finset.univ.filter (fun v => Even (G.dist r v))).card ≤
        (Finset.univ.filter (fun v => T.degree v = 1)).card + B.card := by
  classical
  have hqd : G.dist r q.1 = 3 := q.2.1
  obtain ⟨a, haq, had⟩ := exists_previous_layer G hG r q.1 (by omega)
  have ha₂ : G.dist r a = 2 := by omega
  have haI : a ∉ I := by
    intro haI
    have e := htrap a ha₂ haq
    exact hI hpI haI e.ne e
  by_cases hcov : ∃ v ∈ I, G.dist r v = 3 ∧ G.Adj q.1 v
  · obtain ⟨v, hvI, hvd, e⟩ := hcov
    exact conjecture180_witnesses_of_dist_le_three_of_covered_independent_vertex
      G hG r hr I hI hri v q.1 hvI hvd q.2.2 hqd e
  have hqI (v : V) (hv : v ∈ I) : ¬ G.Adj q.1 v := by
    intro he
    have hlow := layer_distance_le_succ_of_adj G hG r he.symm
    have hhigh := hr v
    by_cases h : G.dist r v = 3
    · exact hcov ⟨v, hv, h, he⟩
    have hd₂ : G.dist r v = 2 := by omega
    have e := htrap v hd₂ he.symm
    exact hI hpI hv e.ne e
  by_cases hsh : ∃ x : {v | G.dist r v = 3 ∧ v ∉ I},
      ¬ (G.induce {v | G.dist r v = 3 ∧ v ∉ I}).Reachable q x ∧ G.Adj a x.1
  · obtain ⟨x, hnot, hax⟩ := hsh
    have hne : q.1 ≠ x.1 := fun h => hnot (Subtype.ext h ▸ Reachable.rfl)
    exact conjecture180_witnesses_of_dist_le_three_of_common_predecessor_components
      G hG r hr I hI hri q.1 x.1 a hqd x.2.1
      (fun h => (q.2.2 h).elim) (fun h => (x.2.2 h).elim)
      (fun _ _ => hnot) hne ha₂ haq hax
  apply conjecture180_witnesses_of_dist_le_three_of_move_representative
    G hG r hr I hI hri a haI ha₂ q hqI
  exact fun x h hx => hsh ⟨x, h, hx⟩

/-- Omit one first-layer vertex, retaining certified routes through the others. -/
theorem radius_three_dominating_by_omitting_neighbor (G : SimpleGraph V)
    (hG : G.Connected) (r : V) (hr : ∀ v, G.dist r v ≤ 3)
    (p : V) (T Q : Set V)
    (hT : ∀ t ∈ T, ∃ u, G.Adj r u ∧ u ≠ p ∧ G.Adj u t)
    (h₂ : ∀ v, G.dist r v = 2 → ∃ u, ((G.Adj r u ∧ u ≠ p) ∨ u ∈ Q) ∧ G.Adj u v)
    (hattach : ∀ q : Q, ∃ x : Q, (G.induce Q).Reachable q x ∧
      ∃ t ∈ T, G.Adj t x.1)
    (hcover : ∀ v, G.dist r v = 3 → v ∈ Q ∨ ∃ u ∈ T ∪ Q, G.Adj u v) :
    IsConnectedDominating G (({r} ∪ {u | G.Adj r u ∧ u ≠ p}) ∪ T ∪ Q) := by
  let S := ({r} ∪ {u | G.Adj r u ∧ u ≠ p}) ∪ T ∪ Q
  let rr : S := ⟨r, by simp [S]⟩
  have nmem {u : V} (e : G.Adj r u) (hn : u ≠ p) : u ∈ S := by simp [S, e, hn]
  have tmem {t : V} (ht : t ∈ T) : t ∈ S := by simp [S, ht]
  have qmem {q : V} (hq : q ∈ Q) : q ∈ S := by simp [S, hq]
  have treach (t : V) (ht : t ∈ T) :
      (G.induce S).Reachable rr ⟨t, tmem ht⟩ := by
    obtain ⟨u, e₁, hne, e⟩ := hT t ht
    let uu : S := ⟨u, nmem e₁ hne⟩
    exact (show (G.induce S).Adj rr uu from e₁).reachable.trans
      (show (G.induce S).Adj uu ⟨t, tmem ht⟩ from e).reachable
  let f : G.induce Q →g G.induce S :=
    ⟨fun v => ⟨v.1, qmem v.2⟩, fun e => e⟩
  have reach (v : S) : (G.induce S).Reachable rr v := by
    have hv : (v.1 = r ∨ (G.Adj r v.1 ∧ v.1 ≠ p)) ∨ v.1 ∈ T ∨ v.1 ∈ Q := by
      simpa [S, or_assoc] using v.2
    rcases hv with (he | he) | ht | hq
    · rw [show v = rr from Subtype.ext he]
    · exact (show (G.induce S).Adj rr v from he.1).reachable
    · exact treach v.1 ht
    · let q : Q := ⟨v.1, hq⟩
      obtain ⟨x, hx, t, ht, e⟩ := hattach q
      exact (treach t ht).trans
        ((show (G.induce S).Adj ⟨t, tmem ht⟩ (f x) from e).reachable.trans
          (hx.symm.map f))
  have : Nonempty S := ⟨rr⟩
  refine ⟨SimpleGraph.Connected.mk (fun x y => (reach x).symm.trans (reach y)), ?_⟩
  intro v
  by_cases hz : G.dist r v = 0
  · obtain rfl := hG.dist_eq_zero_iff.mp hz
    exact Or.inl rr.2
  by_cases ho : G.dist r v = 1
  · have e := dist_eq_one_iff_adj.mp ho
    exact Or.inr ⟨r, rr.2, e⟩
  by_cases ht : G.dist r v = 2
  · obtain ⟨u, hu, e⟩ := h₂ v ht
    exact Or.inr ⟨u, hu.elim (fun h => nmem h.1 h.2) qmem, e⟩
  have hd : G.dist r v = 3 := by have := hr v; omega
  rcases hcover v hd with hq | ⟨u, hu, e⟩
  · exact Or.inl (qmem hq)
  · exact Or.inr ⟨u, hu.elim tmem qmem, e⟩

/-- Omitting a paid neighbor pays for the root in the domination budget. -/
theorem radius_three_dominating_budget_of_omitting_neighbor [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 3)
    (I Q R U : Finset V)
    (hQ : ∀ q ∈ Q, G.dist r q = 3 ∧ q ∉ I)
    (_hRQ : R ⊆ Q)
    (hR : ∀ q : (Q : Set V), ∃ x : (Q : Set V), x.1 ∈ R ∧
      (G.induce (Q : Set V)).Reachable q x)
    (p : V) (hpI : p ∈ I) (hpr : G.Adj r p)
    (h₂ : ∀ v, G.dist r v = 2 →
      ∃ u, ((G.Adj r u ∧ u ≠ p) ∨ u ∈ Q) ∧ G.Adj u v)
    (hpredEx : ∀ x ∈ R ∪ U, ∃ t, G.Adj t x ∧ G.dist r t = 2 ∧ ¬ G.Adj p t)
    (hcover : ∀ v, G.dist r v = 3 →
      v ∈ Q ∨ v ∈ U ∨ ∃ q ∈ Q, G.Adj q v) :
    ∃ D : Finset V, IsConnectedDominating G (D : Set V) ∧
      (D.filter (fun v => Even (G.dist r v) ∨ v ∈ I)).card ≤
        (I.filter (G.Adj r)).card + R.card + U.card := by
  classical
  let N := (Finset.univ.filter (G.Adj r)).erase p
  let X := R ∪ U
  have hex (x : {x // x ∈ X}) : ∃ t, G.Adj t x.1 ∧ G.dist r t = 2 ∧ ¬ G.Adj p t :=
    hpredEx x.1 x.2
  choose pred hpred using hex
  let T := X.attach.image pred
  have htc : T.card ≤ R.card + U.card :=
    (Finset.card_image_le.trans (by rw [Finset.card_attach]; exact Finset.card_union_le R U))
  have hTd (t : V) (ht : t ∈ T) : ∃ u, G.Adj r u ∧ u ≠ p ∧ G.Adj u t := by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨u, e, hd⟩ := exists_previous_layer G hG r (pred x) (by have := (hpred x).2.1; omega)
    have eu : G.Adj r u := dist_eq_one_iff_adj.mp (by have := (hpred x).2.1; omega)
    exact ⟨u, eu, fun he => (hpred x).2.2 (he ▸ e), e⟩
  have hxT {x : V} (hx : x ∈ X) : ∃ t ∈ T, G.Adj t x :=
    ⟨pred ⟨x, hx⟩, Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩,
      (hpred ⟨x, hx⟩).1⟩
  let D := ((insert r N) ∪ T) ∪ Q
  have hset : (D : Set V) = (({r} ∪ {u | G.Adj r u ∧ u ≠ p}) ∪ (T : Set V) ∪ (Q : Set V)) := by
    ext v
    simp [D, N, or_assoc, and_comm]
  refine ⟨D, ?_, ?_⟩
  · rw [hset]
    apply radius_three_dominating_by_omitting_neighbor G hG r hr p (T : Set V) (Q : Set V) hTd h₂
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
        insert r (((I.filter (G.Adj r)).erase p) ∪ T) := by
      intro v hv
      obtain ⟨hv, hp⟩ := Finset.mem_filter.mp hv
      rcases Finset.mem_union.mp hv with h | hq
      · rcases Finset.mem_union.mp h with hm | ht
        · rcases Finset.mem_insert.mp hm with rfl | hn
          · exact Finset.mem_insert_self _ _
          · obtain ⟨hne, hh⟩ := Finset.mem_erase.mp hn
            have e : G.Adj r v := (Finset.mem_filter.mp hh).2
            have ho : ¬ Even (G.dist r v) := by rw [dist_eq_one_iff_adj.mpr e]; decide
            exact Finset.mem_insert_of_mem
              (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨hp.resolve_left ho, e⟩⟩))
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ ht)
      · obtain ⟨he, hi⟩ := hQ v hq
        rw [he] at hp
        have ho : ¬ Even (3 : ℕ) := by decide
        exact (hi (hp.resolve_left ho)).elim
    have h1 := Finset.card_le_card hs
    have h2 := Finset.card_insert_le r (((I.filter (G.Adj r)).erase p) ∪ T)
    have h3 := Finset.card_union_le ((I.filter (G.Adj r)).erase p) T
    have hm : p ∈ I.filter (G.Adj r) := Finset.mem_filter.mpr ⟨hpI, hpr⟩
    rw [Finset.card_erase_of_mem hm] at h3
    have hp := Finset.card_pos.mpr ⟨p, hm⟩
    omega

/-- The fixed-root conjecture, with independent-set pins, for all distance-three graphs. -/
theorem conjecture180_witnesses_of_dist_le_three
    [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 3) (I : Finset V) (hI : G.IsIndepSet (I : Set V)) :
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
  by_cases hri : r ∈ I
  · exact conjecture180_witnesses_of_dist_le_three_of_root_mem G hG r hr I hI hri
  by_cases hn : (G.induce {v | G.Adj r v}).Connected
  · exact conjecture180_witnesses_of_dist_le_three_of_connected_neighbors G hG r hr I hI hn
  by_cases hp : ∃ p ∈ I, G.Adj r p
  swap
  · let N := {v | G.Adj r v}
    have hpair : ∃ x y : N, x ≠ y ∧ ¬ (G.induce N).Adj x y := by
      by_contra! h
      obtain ⟨v, hne⟩ := exists_ne r
      have hpos := hG.pos_dist_of_ne hne.symm
      obtain ⟨w, e, _⟩ := exists_previous_layer G hG v r (by simpa only [dist_comm] using hpos)
      let _ : Nonempty N := ⟨⟨w, e.symm⟩⟩
      exact hn (SimpleGraph.Connected.mk (fun x y => by
        by_cases he : x = y
        · subst y
          exact Reachable.rfl
        · exact (h x y he).reachable))
    obtain ⟨x, y, hxy, hno⟩ := hpair
    exact conjecture180_witnesses_of_dist_le_three_of_two_free_neighbors G hG r hr I hI
      x.1 y.1 (fun e => hxy (Subtype.ext e)) hno x.2 y.2
      (fun h => hp ⟨x.1, h, x.2⟩) (fun h => hp ⟨y.1, h, y.2⟩)
  obtain ⟨p, hpI, hpr⟩ := hp
  by_contra hfail
  have neighborQ (a : V) (ha₂ : G.dist r a = 2) (hpa : G.Adj p a) :
      ∃ q ∈ Q, G.Adj a q := by
    by_contra hno
    have haI : a ∉ I := fun h => hI hpI h hpa.ne hpa
    apply hfail; apply conjecture180_witnesses_of_dist_le_three_of_avoiding_representatives
      G hG r hr I hI hri a haI ha₂
    intro q
    exact ⟨q, Reachable.rfl, fun e => hno ⟨q.1, by simp [Q, q.2.1, q.2.2], e⟩⟩
  have dominate₂ (a : V) (ha₂ : G.dist r a = 2) :
      ∃ u, ((G.Adj r u ∧ u ≠ p) ∨ u ∈ Q) ∧ G.Adj u a := by
    obtain ⟨u, e, hd⟩ := exists_previous_layer G hG r a (by omega)
    have eu := dist_eq_one_iff_adj.mp (show G.dist r u = 1 by omega)
    by_cases h : u = p
    · obtain ⟨q, hq, eq⟩ := neighborQ a ha₂ (h ▸ e)
      exact ⟨q, Or.inr hq, eq.symm⟩
    · exact ⟨u, Or.inl ⟨eu, h⟩, e⟩
  obtain ⟨R, hsRQ, hiR, hRC⟩ := exists_independent_component_representatives G Q
  have predEx (x : V) (hx : x ∈ R ∪ U) :
      ∃ t, G.Adj t x ∧ G.dist r t = 2 ∧ ¬ G.Adj p t := by
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨hd, hxI⟩ := hQ x (hsRQ hx)
      by_contra hno
      apply hfail; apply conjecture180_witnesses_of_dist_le_three_of_trapped_vertex
        G hG r hr I hI hri p hpI ⟨x, hd, hxI⟩
      exact fun a ha ex => by by_contra he; exact hno ⟨a, ex, ha, he⟩
    · obtain ⟨hxI, hd, hxno⟩ := Finset.mem_filter.mp hx
      obtain ⟨a, ea, had⟩ := exists_previous_layer G hG r x (by omega)
      have ha₂ : G.dist r a = 2 := by omega
      refine ⟨a, ea, ha₂, ?_⟩
      intro hpa
      obtain ⟨q, hq, eq⟩ := neighborQ a ha₂ hpa
      obtain ⟨hqd, hqI⟩ := hQ q hq
      exact hfail (conjecture180_witnesses_of_dist_le_three_of_common_predecessor_components
        G hG r hr I hI hri x q a hd hqd
        (fun _ h => by
          obtain ⟨z, hz, ez⟩ := h
          exact hxno ⟨z, by simp [Q, hz.1, hz.2], ez⟩)
        (fun h => (hqI h).elim) (fun h _ => (h hxI).elim)
        (fun h => hqI (h ▸ hxI)) ha₂ ea eq)
  apply hfail
  obtain ⟨D, hD, hDc⟩ := radius_three_dominating_budget_of_omitting_neighbor G hG r hr I Q R U hQ hsRQ hRC
    p hpI hpr dominate₂ predEx (by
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


/-- WOWII #180 if some root maximizing the even-side size has eccentricity
at most three. In particular this holds on every connected graph of diameter
at most three. -/
theorem conjecture180_of_max_even_root_dist_le_three [Fintype V] [Nontrivial V]
    [DecidableEq V] (G : SimpleGraph V) (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 3)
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
    conjecture180_witnesses_of_dist_le_three G hG r hr I hi
  refine ⟨B, T, i, hb, hTG, ht, ?_⟩
  change 1 + G.indepNum + M ≤ _
  rw [← hx, ← hcard]
  exact (Nat.add_le_add_left (hmax x) (1 + I.card)).trans hbound

/-- An end-to-end diameter-at-most-three corollary. -/
theorem conjecture180_of_diameter_le_three [Fintype V] [Nontrivial V]
    [DecidableEq V] (G : SimpleGraph V) (hG : G.Connected)
    (hdiam : ∀ r v, G.dist r v ≤ 3) :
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
  apply conjecture180_of_max_even_root_dist_le_three G hG r (hdiam r)
  intro x
  change evenSize x ≤ evenSize r
  rw [hr]
  exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)

end WOWII180

#print axioms WOWII180.exists_component_representatives_containing

#print axioms WOWII180.conjecture180_witnesses_of_dist_le_three_of_common_predecessor_components

#print axioms WOWII180.conjecture180_witnesses_of_dist_le_three_of_paid_neighbors_gap

#print axioms WOWII180.conjecture180_witnesses_of_dist_le_three_of_paid_neighbors

#print axioms WOWII180.exists_component_representatives_satisfying

#print axioms WOWII180.conjecture180_witnesses_of_dist_le_three_of_avoiding_representatives

#print axioms WOWII180.conjecture180_witnesses_of_dist_le_three_of_move_representative

#print axioms WOWII180.conjecture180_witnesses_of_dist_le_three_of_trapped_vertex

#print axioms WOWII180.radius_three_dominating_budget_of_omitting_neighbor
#print axioms WOWII180.conjecture180_witnesses_of_dist_le_three
#print axioms WOWII180.conjecture180_of_max_even_root_dist_le_three
#print axioms WOWII180.conjecture180_of_diameter_le_three
