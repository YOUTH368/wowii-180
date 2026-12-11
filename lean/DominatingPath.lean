/-
SPDX-License-Identifier: MIT
Rooted connected domination lemmas for the independence-at-most-two case.
-/
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Clique

namespace WOWII180

open SimpleGraph

variable {V : Type*}

/-- The chosen vertices induce a connected subgraph and dominate every other vertex. -/
def IsConnectedDominating (G : SimpleGraph V) (S : Set V) : Prop :=
  (G.induce S).Connected ∧ ∀ v, v ∈ S ∨ ∃ u ∈ S, G.Adj u v

private theorem walk_crosses_set {G : SimpleGraph V} {x y : V}
    (p : G.Walk x y) (S : Set V) (hx : x ∈ S) (hy : y ∉ S) :
    ∃ u ∈ S, ∃ v ∉ S, G.Adj u v := by
  induction p with
  | nil => exact (hy hx).elim
  | @cons u v w huv p ih =>
    classical
    by_cases hvs : v ∈ S
    · exact ih hvs hy
    · exact ⟨u, hx, v, hvs, huv⟩

/-- A nonuniversal root of a connected graph has a vertex at distance two. -/
theorem exists_rooted_two_step (G : SimpleGraph V) (hG : G.Connected)
    (r : V) (h : ∃ w, Gᶜ.Adj r w) :
    ∃ u w, G.Adj r u ∧ G.Adj u w ∧ Gᶜ.Adj r w := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨p⟩ := hG r w
  let S : Set V := {v | v = r ∨ G.Adj r v}
  have hw' : w ∉ S := by
    intro hwS
    rcases (show w = r ∨ G.Adj r w from hwS) with hwr | hrw
    · exact hw.ne hwr.symm
    · exact (SimpleGraph.compl_adj G r w).mp hw |>.2 hrw
  obtain ⟨u, hu, z, hz, huz⟩ := walk_crosses_set p S (Or.inl rfl) hw'
  have hz' : Gᶜ.Adj r z := (SimpleGraph.compl_adj G r z).mpr
    ⟨fun he => hz (Or.inl he.symm), fun hq => hz (Or.inr hq)⟩
  rcases (show u = r ∨ G.Adj r u from hu) with rfl | hru
  · exact (hz (Or.inr huz)).elim
  · exact ⟨u, z, hru, huz, hz'⟩

/-- When the complement has no triangle, the three vertices of an induced
two-edge path form a connected dominating set. -/
theorem two_step_is_connected_dominating (G : SimpleGraph V)
    (hα : ∀ ⦃a b c⦄, Gᶜ.Adj a b → Gᶜ.Adj b c → ¬ Gᶜ.Adj a c)
    {r u w : V} (hru : G.Adj r u) (huw : G.Adj u w) (hrw : Gᶜ.Adj r w) :
    IsConnectedDominating G ({r, u, w} : Set V) := by
  classical
  let S : Set V := {r, u, w}
  let rr : S := ⟨r, by simp [S]⟩
  let uu : S := ⟨u, by simp [S]⟩
  let ww : S := ⟨w, by simp [S]⟩
  have e₁ : (G.induce S).Adj rr uu := hru
  have e₂ : (G.induce S).Adj uu ww := huw
  have fromRoot : ∀ x : S, (G.induce S).Reachable rr x := by
    intro x
    have hx : x.1 = r ∨ x.1 = u ∨ x.1 = w := by simpa only [S, Set.mem_insert_iff, Set.mem_singleton_iff] using x.2
    rcases hx with h | h | h
    · have h' : x = rr := Subtype.ext h
      rw [h']
    · have h' : x = uu := Subtype.ext h
      simpa only [h'] using e₁.reachable
    · have h' : x = ww := Subtype.ext h
      simpa only [h'] using e₁.reachable.trans e₂.reachable
  unfold IsConnectedDominating
  apply And.intro
  · have : Nonempty S := ⟨rr⟩
    exact SimpleGraph.Connected.mk (fun x y => (fromRoot x).symm.trans (fromRoot y))
  · intro x
    by_cases hx : x ∈ S
    · exact Or.inl hx
    · right
      by_contra! hn
      have hrx : Gᶜ.Adj r x := (SimpleGraph.compl_adj G r x).mpr
        ⟨fun he => hx (by simp [S, ← he]), hn r (by simp)⟩
      have hxw : Gᶜ.Adj x w := ((SimpleGraph.compl_adj G w x).mpr
        ⟨fun he => hx (by simp [S, ← he]), hn w (by simp)⟩).symm
      exact hα hrx hxw hrw

/-- A connected graph with no independent triple has a rooted connected
dominating set with at most three vertices. -/
theorem exists_rooted_dominating_card_le_three [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected)
    (hα : ∀ ⦃a b c⦄, Gᶜ.Adj a b → Gᶜ.Adj b c → ¬ Gᶜ.Adj a c)
    (r : V) :
    ∃ T : Finset V, r ∈ T ∧ T.card ≤ 3 ∧ IsConnectedDominating G (T : Set V) := by
  classical
  by_cases h : ∃ w, Gᶜ.Adj r w
  · obtain ⟨u, w, hru, huw, hrw⟩ := exists_rooted_two_step G hG r h
    have hcard : ({r, u, w} : Finset V).card ≤ 3 := by
      have h₁ := Finset.card_insert_le r ({u, w} : Finset V)
      have h₂ := Finset.card_insert_le u ({w} : Finset V)
      simp only [Finset.card_singleton] at h₂
      omega
    refine ⟨{r, u, w}, by simp, hcard, ?_⟩
    simpa using (two_step_is_connected_dominating G hα hru huw hrw)
  · refine ⟨{r}, by simp, by simp, ?_⟩
    simp only [Finset.coe_singleton]
    refine ⟨?_, ?_⟩
    · let z : ({r} : Set V) := ⟨r, by simp⟩
      have : Nonempty ({r} : Set V) := ⟨z⟩
      exact SimpleGraph.Connected.of_subsingleton
    · intro x
      by_cases he : x = r
      · exact Or.inl (by simp [he])
      · refine Or.inr ⟨r, by simp, ?_⟩
        by_contra hadj
        exact h ⟨x, (SimpleGraph.compl_adj G r x).mpr ⟨fun he' => he he'.symm, hadj⟩⟩

/-- If the root is free, at most two paid vertices suffice in the rooted
connected dominating set. The paid predicate is arbitrary. -/
theorem exists_rooted_dominating_paid_le_two [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected)
    (hα : ∀ ⦃a b c⦄, Gᶜ.Adj a b → Gᶜ.Adj b c → ¬ Gᶜ.Adj a c)
    (r : V) (paid : V → Prop) [DecidablePred paid] (hr : ¬ paid r) :
    ∃ T : Finset V, r ∈ T ∧ (T.filter paid).card ≤ 2 ∧
      IsConnectedDominating G (T : Set V) := by
  obtain ⟨T, hrT, hcard, hT⟩ := exists_rooted_dominating_card_le_three G hG hα r
  have hlt : (T.filter paid).card < T.card :=
    Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨r, hrT, hr⟩)
  exact ⟨T, hrT, by omega, hT⟩

/-- Enlarging a connected dominating set preserves both connectivity and domination. -/
theorem connected_dominating_mono (G : SimpleGraph V) {S T : Set V}
    (hST : S ⊆ T) (hS : IsConnectedDominating G S) :
    IsConnectedDominating G T := by
  let incl : G.induce S →g G.induce T :=
    ⟨fun x => ⟨x.1, hST x.2⟩, fun h => h⟩
  have hne : Nonempty S := hS.1.nonempty
  obtain ⟨a⟩ := hne
  have fromBase (x : T) : (G.induce T).Reachable (incl a) x := by
    rcases hS.2 x.1 with hx | ⟨u, hu, huAdj⟩
    · let y : S := ⟨x.1, hx⟩
      have he : incl y = x := Subtype.ext rfl
      rw [← he]
      exact (hS.1 a y).map incl
    · let y : S := ⟨u, hu⟩
      have he : (G.induce T).Adj (incl y) x := huAdj
      exact ((hS.1 a y).map incl).trans he.reachable
  have : Nonempty T := ⟨incl a⟩
  refine ⟨SimpleGraph.Connected.mk
    (fun x y => (fromBase x).symm.trans (fromBase y)), ?_⟩
  intro x
  rcases hS.2 x with hx | ⟨u, hu, h⟩
  · exact Or.inl (hST hx)
  · exact Or.inr ⟨u, hST hu, h⟩

/-- All prescribed free vertices can be added at no paid-vertex cost, while
retaining any other prescribed vertices. -/
theorem include_free_vertices [DecidableEq V] (G : SimpleGraph V)
    (paid : V → Prop) [DecidablePred paid] (T F : Finset V)
    (hT : IsConnectedDominating G (T : Set V))
    (hF : ∀ v ∈ F, ¬ paid v) :
    ∃ W : Finset V, T ⊆ W ∧ F ⊆ W ∧ IsConnectedDominating G (W : Set V) ∧
      W.filter paid = T.filter paid := by
  refine ⟨T ∪ F, Finset.subset_union_left, Finset.subset_union_right, ?_, ?_⟩
  · apply connected_dominating_mono G _ hT
    exact Finset.subset_union_left
  · ext x
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · intro h
      exact ⟨h.1.resolve_right (fun h' => hF x h' h.2), h.2⟩
    · intro h
      exact ⟨Or.inl h.1, h.2⟩

/-- In a finite graph the paid budget is equivalent to a size budget after
requiring every free vertex. The root or other terminals Q may be prescribed
on both sides. -/
theorem paid_budget_iff_card_budget [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (paid : V → Prop) [DecidablePred paid]
    (Q : Finset V) (n : ℕ) :
    (∃ T : Finset V, Q ⊆ T ∧ IsConnectedDominating G (T : Set V) ∧
      (T.filter paid).card ≤ n) ↔
    (∃ W : Finset V, Q ⊆ W ∧ IsConnectedDominating G (W : Set V) ∧
      Finset.univ.filter (fun v => ¬ paid v) ⊆ W ∧
      W.card ≤ n + (Finset.univ.filter (fun v => ¬ paid v)).card) := by
  let F : Finset V := Finset.univ.filter (fun v => ¬ paid v)
  have hF (v : V) (hv : v ∈ F) : ¬ paid v := (Finset.mem_filter.mp hv).2
  have card_split (W : Finset V) (hFW : F ⊆ W) :
      W.card = (W.filter paid).card + F.card := by
    have hu : W.filter paid ∪ F = W := by
      ext x
      by_cases hp : paid x
      · simp [F, hp]
      · simp [F, hp, hFW (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)]
    have hd : Disjoint (W.filter paid) F := Finset.disjoint_left.mpr
      (fun x hwp hf => hF x hf (Finset.mem_filter.mp hwp).2)
    calc
      W.card = (W.filter paid ∪ F).card := congrArg Finset.card hu.symm
      _ = _ := Finset.card_union_of_disjoint hd
  constructor
  · rintro ⟨T, hQT, hT, hcost⟩
    obtain ⟨W, hTW, hFW, hW, hf⟩ := include_free_vertices G paid T F hT hF
    refine ⟨W, hQT.trans hTW, hW, hFW, ?_⟩
    change W.card ≤ n + F.card
    rw [card_split W hFW, hf]
    omega
  · rintro ⟨W, hQW, hW, hFW, hcard⟩
    refine ⟨W, hQW, hW, ?_⟩
    change W.card ≤ n + F.card at hcard
    rw [card_split W hFW] at hcard
    omega

/-- If the root and every vertex reached by an induced two-step path from
it are free, a rooted connected dominating set needs at most one paid vertex. -/
theorem exists_rooted_dominating_paid_le_one [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected)
    (hα : ∀ ⦃a b c⦄, Gᶜ.Adj a b → Gᶜ.Adj b c → ¬ Gᶜ.Adj a c)
    (r : V) (paid : V → Prop) [DecidablePred paid]
    (hr : ¬ paid r)
    (hfree : ∀ u w, G.Adj r u → G.Adj u w → Gᶜ.Adj r w → ¬ paid w) :
    ∃ T : Finset V, r ∈ T ∧ (T.filter paid).card ≤ 1 ∧
      IsConnectedDominating G (T : Set V) := by
  classical
  by_cases h : ∃ w, Gᶜ.Adj r w
  · obtain ⟨u, w, hru, huw, hrw⟩ := exists_rooted_two_step G hG r h
    have hw := hfree u w hru huw hrw
    have hsub : ({r,u,w} : Finset V).filter paid ⊆ {u} := by
      intro x hx
      obtain ⟨hx, hp⟩ := Finset.mem_filter.mp hx
      have hx' : x = r ∨ x = u ∨ x = w := by simpa using hx
      rcases hx' with he | he | he
      · exact (hr (he ▸ hp)).elim
      · simpa using he
      · exact (hw (he ▸ hp)).elim
    refine ⟨{r,u,w}, by simp, ?_, ?_⟩
    · simpa using Finset.card_le_card hsub
    · simpa using (two_step_is_connected_dominating G hα hru huw hrw)
  · refine ⟨{r}, Finset.mem_singleton_self r, ?_, ?_⟩
    · have hem : ({r} : Finset V).filter paid = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨rfl, hpr⟩
        exact hr hpr
      simp [hem]
    · simp only [Finset.coe_singleton]
      refine ⟨?_, ?_⟩
      · have : Nonempty ({r} : Set V) := ⟨⟨r, by simp⟩⟩
        exact SimpleGraph.Connected.of_subsingleton
      · intro x
        by_cases he : x = r
        · exact Or.inl (by simp [he])
        · refine Or.inr ⟨r, by simp, ?_⟩
          by_contra hadj
          exact h ⟨x, (SimpleGraph.compl_adj G r x).mpr
            ⟨fun he' => he he'.symm, hadj⟩⟩

/-- The odd-selected-side case when the independent set is entirely on that
side: the root and all distance-two vertices are free. -/
theorem odd_side_dominating_paid_le_one [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected)
    (hα : ∀ ⦃a b c⦄, Gᶜ.Adj a b → Gᶜ.Adj b c → ¬ Gᶜ.Adj a c)
    (r : V) (I : Set V) (hI : ∀ v ∈ I, Odd (G.dist r v)) :
    let paid := fun v => Odd (G.dist r v) ∨ v ∈ I
    ∃ (T : Finset V) (_ : DecidablePred paid), r ∈ T ∧
      (T.filter paid).card ≤ 1 ∧ IsConnectedDominating G (T : Set V) := by
  classical
  let paid : V → Prop := fun v => Odd (G.dist r v) ∨ v ∈ I
  have hf (v : V) (h : ¬ Odd (G.dist r v)) : ¬ paid v := by
    rintro (ho | hi)
    · exact h ho
    · exact h (hI v hi)
  have hr : ¬ paid r := hf r (by simp)
  have h₂ (u w : V) (hru : G.Adj r u) (huw : G.Adj u w)
      (hrw : Gᶜ.Adj r w) : ¬ paid w := by
    apply hf
    have e : G.edist r w = 2 :=
      G.edist_eq_two_iff.mpr ⟨hrw.ne, ((SimpleGraph.compl_adj G r w).mp hrw).2,
        ⟨u, (G.mem_commonNeighbors).mpr ⟨hru, huw.symm⟩⟩⟩
    have d : G.dist r w = 2 := by rw [SimpleGraph.dist, e]; rfl
    rw [d]
    decide
  let inst : DecidablePred paid := Classical.decPred _
  obtain ⟨T, ht⟩ := @exists_rooted_dominating_paid_le_one V _ G hG hα r paid inst hr h₂
  exact ⟨T, inst, ht⟩

/-- Diameter bound used in the distance-parity cases of Section 50. -/
theorem dist_le_three_of_no_independent_triple (G : SimpleGraph V)
    (hG : G.Connected)
    (hα : ∀ ⦃a b c⦄, Gᶜ.Adj a b → Gᶜ.Adj b c → ¬ Gᶜ.Adj a c)
    (r x : V) : G.dist r x ≤ 3 := by
  classical
  by_cases he : r = x
  · subst x
    simp
  by_cases ha : G.Adj r x
  · rw [G.dist_eq_one_iff_adj.mpr ha]
    decide
  have hx : Gᶜ.Adj r x := (SimpleGraph.compl_adj G r x).mpr ⟨he, ha⟩
  obtain ⟨u, w, hru, huw, hrw⟩ := exists_rooted_two_step G hG r ⟨x, hx⟩
  by_cases h : w = x
  · subst x
    have hd : G.dist r w ≤ 2 := by
      simpa using (G.dist_le (SimpleGraph.Walk.cons hru (.cons huw .nil)))
    omega
  · have h' : G.Adj w x := by
      by_contra hn
      exact hα hrw ((SimpleGraph.compl_adj G w x).mpr ⟨h, hn⟩) hx
    simpa using (G.dist_le (SimpleGraph.Walk.cons hru (.cons huw (.cons h' .nil))))

/-- A paid-root strategy using a free vertex on a prescribed two-step path. -/
theorem two_step_dominating_paid_le_two [DecidableEq V]
    (G : SimpleGraph V)
    (hα : ∀ ⦃a b c⦄, Gᶜ.Adj a b → Gᶜ.Adj b c → ¬ Gᶜ.Adj a c)
    {r u w : V} (hru : G.Adj r u) (huw : G.Adj u w) (hrw : Gᶜ.Adj r w)
    (paid : V → Prop) [DecidablePred paid] (hf : ¬ paid u ∨ ¬ paid w) :
    ∃ T : Finset V, r ∈ T ∧ (T.filter paid).card ≤ 2 ∧
      IsConnectedDominating G (T : Set V) := by
  classical
  let T : Finset V := {r,u,w}
  have hcard : T.card ≤ 3 := by
    have h₁ := Finset.card_insert_le r ({u,w} : Finset V)
    have h₂ := Finset.card_insert_le u ({w} : Finset V)
    simp only [Finset.card_singleton] at h₂
    change ({r,u,w} : Finset V).card ≤ 3
    omega
  have hsub : T.filter paid ⊂ T := by
    apply Finset.filter_ssubset.mpr
    rcases hf with hu | hw
    · exact ⟨u, by simp [T], hu⟩
    · exact ⟨w, by simp [T], hw⟩
  have hlt := Finset.card_lt_card hsub
  refine ⟨T, by simp [T], by omega, ?_⟩
  simpa [T] using (two_step_is_connected_dominating G hα hru huw hrw)

/-- With even chosen side, a non-root even pin supplies a two-step path
whose predecessor is free. -/
theorem even_pin_dominating_paid_le_two [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected)
    (hα : ∀ ⦃a b c⦄, Gᶜ.Adj a b → Gᶜ.Adj b c → ¬ Gᶜ.Adj a c)
    (r : V) (I : Set V) (hI : G.IsIndepSet I)
    (w : V) (hwI : w ∈ I) (hne : r ≠ w) (he : Even (G.dist r w)) :
    let paid := fun v => Even (G.dist r v) ∨ v ∈ I
    ∃ (T : Finset V) (_ : DecidablePred paid), r ∈ T ∧
      (T.filter paid).card ≤ 2 ∧ IsConnectedDominating G (T : Set V) := by
  classical
  have ht : G.dist r w ≤ 3 := dist_le_three_of_no_independent_triple G hG hα r w
  have hnz : G.dist r w ≠ 0 := fun h => hne ((hG.dist_eq_zero_iff).mp h)
  have h₂ : G.dist r w = 2 := by
    obtain ⟨k, hk⟩ := he
    omega
  have he₂ : G.edist r w = 2 := by
    unfold SimpleGraph.dist at h₂
    rw [ENat.toNat_eq_iff] at h₂ <;> try decide
    simpa using h₂
  obtain ⟨_, hrw, u, hu⟩ := G.edist_eq_two_iff.mp he₂
  obtain ⟨hru, hwu⟩ := (G.mem_commonNeighbors).mp hu
  have huI : u ∉ I := fun h => hI hwI h hwu.ne hwu
  have huOdd : ¬ Even (G.dist r u) := by
    rw [G.dist_eq_one_iff_adj.mpr hru]
    decide
  let paid : V → Prop := fun v => Even (G.dist r v) ∨ v ∈ I
  let inst : DecidablePred paid := Classical.decPred _
  obtain ⟨T, hT⟩ := @two_step_dominating_paid_le_two V _ G hα r u w hru hwu.symm
    ((SimpleGraph.compl_adj G r w).mpr ⟨hne, hrw⟩) paid inst
    (Or.inl (fun h => h.elim huOdd huI))
  exact ⟨T, inst, hT⟩

/-- On the odd selected side, a paid root in the independent set and
one odd pin leave the distance-two endpoint free. -/
theorem odd_paid_root_dominating_paid_le_two [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected)
    (hα : ∀ ⦃a b c⦄, Gᶜ.Adj a b → Gᶜ.Adj b c → ¬ Gᶜ.Adj a c)
    (r : V) (I : Set V) (hI : G.IsIndepSet I) (hrI : r ∈ I)
    (s : V) (hsI : s ∈ I) (hs : Odd (G.dist r s)) :
    let paid := fun v => Odd (G.dist r v) ∨ v ∈ I
    ∃ (T : Finset V) (_ : DecidablePred paid), r ∈ T ∧
      (T.filter paid).card ≤ 2 ∧ IsConnectedDominating G (T : Set V) := by
  classical
  have hrs : r ≠ s := by
    rintro rfl
    simp at hs
  have hcs : Gᶜ.Adj r s := (SimpleGraph.compl_adj G r s).mpr
    ⟨hrs, hI hrI hsI hrs⟩
  obtain ⟨u, w, hru, huw, hrw⟩ := exists_rooted_two_step G hG r ⟨s, hcs⟩
  have e : G.edist r w = 2 :=
    G.edist_eq_two_iff.mpr ⟨hrw.ne, ((SimpleGraph.compl_adj G r w).mp hrw).2,
      ⟨u, (G.mem_commonNeighbors).mpr ⟨hru, huw.symm⟩⟩⟩
  have d : G.dist r w = 2 := by rw [SimpleGraph.dist, e]; rfl
  have hws : w ≠ s := by
    rintro rfl
    rw [d] at hs
    exact (by decide : ¬ Odd (2 : ℕ)) hs
  have hwI : w ∉ I := by
    intro hwi
    exact hα hrw ((SimpleGraph.compl_adj G w s).mpr
      ⟨hws, hI hwi hsI hws⟩) hcs
  have hwEven : ¬ Odd (G.dist r w) := by
    rw [d]
    decide
  let paid : V → Prop := fun v => Odd (G.dist r v) ∨ v ∈ I
  let inst : DecidablePred paid := Classical.decPred _
  obtain ⟨T, hT⟩ := @two_step_dominating_paid_le_two V _ G hα r u w hru huw hrw
    paid inst (Or.inr (fun h => h.elim hwEven hwI))
  exact ⟨T, inst, hT⟩

/-- If every neighbor of the root is free and there is no independent
triple, an unrooted connected dominating set costs at most one. -/
theorem free_neighborhood_dominating_paid_le_one [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected)
    (hα : ∀ ⦃a b c⦄, Gᶜ.Adj a b → Gᶜ.Adj b c → ¬ Gᶜ.Adj a c)
    (r : V) (paid : V → Prop) [DecidablePred paid]
    (hfree : ∀ v, G.Adj r v → ¬ paid v) :
    ∃ T : Finset V, (T.filter paid).card ≤ 1 ∧ IsConnectedDominating G (T : Set V) := by
  classical
  let N := Finset.univ.filter (G.Adj r)
  have hN (v : V) : v ∈ N ↔ G.Adj r v := by simp [N]
  have hcost (z : V) : ((insert z N).filter paid).card ≤ 1 := by
    have hsub : (insert z N).filter paid ⊆ {z} := by
      intro v hv
      obtain ⟨hv, hp⟩ := Finset.mem_filter.mp hv
      rcases Finset.mem_insert.mp hv with he | hn
      · exact Finset.mem_singleton.mpr he
      · exact (hfree v ((hN v).mp hn) hp).elim
    simpa using Finset.card_le_card hsub
  let Covered := fun x : V => x = r ∨ G.Adj r x ∨ ∃ u, G.Adj r u ∧ G.Adj u x
  by_cases hall : ∀ x, Covered x
  · let S : Set V := (insert r N : Finset V)
    have hr : r ∈ S := Finset.mem_insert_self _ _
    let rr : S := ⟨r, hr⟩
    have reach (x : S) : (G.induce S).Reachable rr x := by
      rcases Finset.mem_insert.mp x.2 with he | hn
      · rw [show x = rr from Subtype.ext he]
      · exact (show (G.induce S).Adj rr x from (hN x.1).mp hn).reachable
    have : Nonempty S := ⟨rr⟩
    refine ⟨insert r N, hcost r, SimpleGraph.Connected.mk
      (fun x y => (reach x).symm.trans (reach y)), ?_⟩
    intro x
    rcases hall x with he | ha | ⟨u, hu, hux⟩
    · exact Or.inl (Finset.mem_insert.mpr (Or.inl he))
    · exact Or.inl (Finset.mem_insert_of_mem ((hN x).mpr ha))
    · exact Or.inr ⟨u, Finset.mem_insert_of_mem ((hN u).mpr hu), hux⟩
  · obtain ⟨x, hx⟩ := not_forall.mp hall
    have hxr : x ≠ r := fun h => hx (Or.inl h)
    have hrx : Gᶜ.Adj r x := (SimpleGraph.compl_adj G r x).mpr
      ⟨hxr.symm, fun h => hx (Or.inr (Or.inl h))⟩
    obtain ⟨u, z, hru, huz, hrz⟩ := exists_rooted_two_step G hG r ⟨x, hrx⟩
    have hnclique (v w : V) (hv : G.Adj r v) (hw : G.Adj r w) (hne : v ≠ w) :
        G.Adj v w := by
      have hanti (a : V) (ha : G.Adj r a) : Gᶜ.Adj a x :=
        (SimpleGraph.compl_adj G a x).mpr
          ⟨fun h => hx (Or.inr (Or.inl (h ▸ ha))),
            fun h => hx (Or.inr (Or.inr ⟨a, ha, h⟩))⟩
      by_contra h
      exact hα (hanti v hv) (hanti w hw).symm
        ((SimpleGraph.compl_adj G v w).mpr ⟨hne, h⟩)
    let S : Set V := (insert z N : Finset V)
    let uu : S := ⟨u, Finset.mem_insert_of_mem ((hN u).mpr hru)⟩
    have reach (v : S) : (G.induce S).Reachable uu v := by
      rcases Finset.mem_insert.mp v.2 with he | hn
      · have hvz : G.Adj u v.1 := he.symm ▸ huz
        exact (show (G.induce S).Adj uu v from hvz).reachable
      · by_cases he : u = v.1
        · rw [show v = uu from Subtype.ext he.symm]
        · exact (show (G.induce S).Adj uu v from
            hnclique u v.1 hru ((hN v.1).mp hn) he).reachable
    have : Nonempty S := ⟨uu⟩
    refine ⟨insert z N, hcost z, SimpleGraph.Connected.mk
      (fun v w => (reach v).symm.trans (reach w)), ?_⟩
    intro v
    by_cases hv : v ∈ S
    · exact Or.inl hv
    · right
      by_cases he : v = r
      · exact ⟨u, uu.2, he.symm ▸ hru.symm⟩
      have hrv : Gᶜ.Adj r v := (SimpleGraph.compl_adj G r v).mpr
        ⟨Ne.symm he, fun h => hv (Finset.mem_insert_of_mem ((hN v).mpr h))⟩
      refine ⟨z, Finset.mem_insert_self _ _, ?_⟩
      by_contra hn
      exact hα hrz ((SimpleGraph.compl_adj G z v).mpr
        ⟨fun h => hv (Finset.mem_insert.mpr (Or.inl h.symm)), hn⟩) hrv

/-- On the even selected side, a pinned root makes all of its neighbors
free, and the unrooted paid budget is at most one. -/
theorem even_pinned_root_dominating_paid_le_one [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected)
    (hα : ∀ ⦃a b c⦄, Gᶜ.Adj a b → Gᶜ.Adj b c → ¬ Gᶜ.Adj a c)
    (r : V) (I : Set V) (hI : G.IsIndepSet I) (hrI : r ∈ I) :
    let paid := fun v => Even (G.dist r v) ∨ v ∈ I
    ∃ (T : Finset V) (_ : DecidablePred paid), (T.filter paid).card ≤ 1 ∧
      IsConnectedDominating G (T : Set V) := by
  classical
  let paid : V → Prop := fun v => Even (G.dist r v) ∨ v ∈ I
  let inst : DecidablePred paid := Classical.decPred _
  have hfree (v : V) (ha : G.Adj r v) : ¬ paid v := by
    rintro (he | hi)
    · rw [G.dist_eq_one_iff_adj.mpr ha] at he
      exact (by decide : ¬ Even (1 : ℕ)) he
    · exact hI hrI hi ha.ne ha
  obtain ⟨T, hT⟩ := @free_neighborhood_dominating_paid_le_one V _ _ G hG hα r paid inst hfree
  exact ⟨T, inst, hT⟩

/-- Two distinct even pins force the root to be pinned. The unrooted
and rooted paid budgets are one and two, respectively. -/
theorem two_even_pins_dominating_budgets [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected)
    (hα : ∀ ⦃a b c⦄, Gᶜ.Adj a b → Gᶜ.Adj b c → ¬ Gᶜ.Adj a c)
    (r : V) (I : Set V) (hI : G.IsIndepSet I) {s t : V}
    (hsI : s ∈ I) (htI : t ∈ I) (hst : s ≠ t)
    (hs : Even (G.dist r s)) (ht : Even (G.dist r t)) :
    let paid := fun v => Even (G.dist r v) ∨ v ∈ I
    ∃ _ : DecidablePred paid,
      (∃ T : Finset V, (T.filter paid).card ≤ 1 ∧ IsConnectedDominating G (T : Set V)) ∧
      (∃ T : Finset V, r ∈ T ∧ (T.filter paid).card ≤ 2 ∧ IsConnectedDominating G (T : Set V)) := by
  classical
  have hn (v : V) (hv : Even (G.dist r v)) : ¬ G.Adj r v := by
    intro ha
    rw [G.dist_eq_one_iff_adj.mpr ha] at hv
    exact (by decide : ¬ Even (1 : ℕ)) hv
  have ha : r = s ∨ r = t := by
    by_contra! hn'
    have hcs := (SimpleGraph.compl_adj G r s).mpr ⟨hn'.1, hn s hs⟩
    have hct := (SimpleGraph.compl_adj G r t).mpr ⟨hn'.2, hn t ht⟩
    have hcst := (SimpleGraph.compl_adj G s t).mpr ⟨hst, hI hsI htI hst⟩
    exact hα hcs.symm hct hcst
  have hrI : r ∈ I := ha.elim (· ▸ hsI) (· ▸ htI)
  obtain ⟨T, inst₁, hT⟩ := even_pinned_root_dominating_paid_le_one G hG hα r I hI hrI
  have hw : ∃ w ∈ I, r ≠ w ∧ Even (G.dist r w) := by
    rcases ha with he | he
    · exact ⟨t, htI, he.trans_ne hst, ht⟩
    · exact ⟨s, hsI, he.trans_ne hst.symm, hs⟩
  obtain ⟨w, hwI, hne, he⟩ := hw
  obtain ⟨W, inst₂, hW⟩ := even_pin_dominating_paid_le_two G hG hα r I hI w hwI hne he
  cases Subsingleton.elim inst₂ inst₁
  exact ⟨inst₁, ⟨T, hT⟩, ⟨W, hW⟩⟩

/-- The paid budgets for both parity sides in Section 50. The difference
between the bounds is exactly the allowance for retaining a pinned root. -/
theorem parity_dominating_budgets_of_no_independent_triple [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected)
    (hα : ∀ ⦃a b c⦄, Gᶜ.Adj a b → Gᶜ.Adj b c → ¬ Gᶜ.Adj a c)
    (r : V) (I : Finset V) (hI : G.IsIndepSet (I : Set V))
    (A : V → Prop) [DecidablePred A]
    (hA : A = (fun v => Even (G.dist r v)) ∨ A = (fun v => Odd (G.dist r v))) :
    let S := I.filter A
    let paid := fun v => A v ∨ v ∈ I
    ∃ _ : DecidablePred paid,
      (∃ T : Finset V, (T.filter paid).card ≤ 3 - S.card ∧ IsConnectedDominating G (T : Set V)) ∧
      (∃ T : Finset V, r ∈ T ∧
        (T.filter paid).card ≤ 3 - S.card + (if r ∈ S then 1 else 0) ∧
        IsConnectedDominating G (T : Set V)) := by
  classical
  let S := I.filter A
  let paid : V → Prop := fun v => A v ∨ v ∈ I
  let inst : DecidablePred paid := Classical.decPred _
  let _ : DecidablePred paid := inst
  have hS (x : V) : x ∈ S ↔ x ∈ I ∧ A x := Finset.mem_filter
  have hSI : S ⊆ I := Finset.filter_subset _ _
  have hcard : I.card ≤ 2 := by
    by_contra! h
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp h
    exact hα
      ((SimpleGraph.compl_adj G a b).mpr ⟨hab, hI ha hb hab⟩)
      ((SimpleGraph.compl_adj G b c).mpr ⟨hbc, hI hb hc hbc⟩)
      ((SimpleGraph.compl_adj G a c).mpr ⟨hac, hI ha hc hac⟩)
  have hSc : S.card ≤ 2 := (Finset.card_le_card hSI).trans hcard
  have common (T : Finset V) (hrT : r ∈ T) (hc : (T.filter paid).card ≤ 3 - S.card)
      (hT : IsConnectedDominating G (T : Set V)) :
      (∃ T : Finset V, (T.filter paid).card ≤ 3 - S.card ∧ IsConnectedDominating G (T : Set V)) ∧
      (∃ T : Finset V, r ∈ T ∧
        (T.filter paid).card ≤ 3 - S.card + (if r ∈ S then 1 else 0) ∧
        IsConnectedDominating G (T : Set V)) :=
    ⟨⟨T, hc, hT⟩, ⟨T, hrT, hc.trans (Nat.le_add_right _ _), hT⟩⟩
  refine ⟨inst, ?_⟩
  by_cases h0 : S.card = 0
  · obtain ⟨T, hrT, hc, hT⟩ := exists_rooted_dominating_card_le_three G hG hα r
    exact common T hrT (by simpa [h0] using (Finset.card_filter_le _ _).trans hc) hT
  by_cases h2 : S.card = 2
  · obtain ⟨s, hs, t, ht, hst⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
    have hEq : S = I := Finset.eq_of_subset_of_card_le hSI (by omega)
    rcases hA with ha | ha
    · have hs' := (hS s).mp hs
      have ht' := (hS t).mp ht
      have hsr := congrFun ha s
      have htr := congrFun ha t
      obtain ⟨i, ⟨T, hT, hdom⟩, ⟨W, hrW, hW, hdomW⟩⟩ :=
        two_even_pins_dominating_budgets G hG hα r (I : Set V) hI
          hs'.1 ht'.1 hst (hsr ▸ hs'.2) (htr ▸ ht'.2)
      have hrS : r ∈ S := by
        by_contra hn
        have hneS : r ≠ s := fun e => hn (e.symm ▸ hs)
        have hneT : r ≠ t := fun e => hn (e.symm ▸ ht)
        have hall (v : V) (hv : A v) : ¬ G.Adj r v := by
          have h := congrFun ha v ▸ hv
          intro e
          rw [G.dist_eq_one_iff_adj.mpr e] at h
          exact (by decide : ¬ Even (1 : ℕ)) h
        exact hα
          ((SimpleGraph.compl_adj G r s).mpr ⟨hneS, hall s hs'.2⟩).symm
          ((SimpleGraph.compl_adj G r t).mpr ⟨hneT, hall t ht'.2⟩)
          ((SimpleGraph.compl_adj G s t).mpr ⟨hst, hI hs'.1 ht'.1 hst⟩)
      have hp : paid = (fun v => Even (G.dist r v) ∨ v ∈ (I : Set V)) := by
        funext v
        change (A v ∨ v ∈ I) = (Even (G.dist r v) ∨ v ∈ I)
        rw [ha]
      have htBound : (T.filter paid).card ≤ 1 := by
        have heq : T.filter paid = @Finset.filter V _ i T := by simp only [hp]
        rwa [heq]
      have hwBound : (W.filter paid).card ≤ 2 := by
        have heq : W.filter paid = @Finset.filter V _ i W := by simp only [hp]
        rwa [heq]
      refine ⟨⟨T, ?_, hdom⟩, ⟨W, hrW, ?_, hdomW⟩⟩
      · change (T.filter paid).card ≤ 3 - S.card
        rw [h2]
        exact htBound
      · change (W.filter paid).card ≤ 3 - S.card + (if r ∈ S then 1 else 0)
        rw [h2, if_pos hrS]
        exact hwBound
    · have hOdd (v : V) (hv : v ∈ (I : Set V)) : Odd (G.dist r v) := by
        have hvS : v ∈ S := hEq.symm ▸ hv
        exact congrFun ha v ▸ ((hS v).mp hvS).2
      obtain ⟨T, i, hrT, hc, ht⟩ := odd_side_dominating_paid_le_one G hG hα r (I : Set V) hOdd
      have hp : paid = (fun v => Odd (G.dist r v) ∨ v ∈ (I : Set V)) := by
        funext v
        change (A v ∨ v ∈ I) = (Odd (G.dist r v) ∨ v ∈ I)
        rw [ha]
      have heq : T.filter paid = @Finset.filter V _ i T := by simp only [hp]
      exact common T hrT (by simpa [h2, heq]) ht
  have h1 : S.card = 1 := by omega
  obtain ⟨s, hs⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have hsI := ((hS s).mp hs).1
  have hsA := ((hS s).mp hs).2
  rcases hA with ha | ha
  · have hp : paid = (fun v => Even (G.dist r v) ∨ v ∈ (I : Set V)) := by
      funext v
      change (A v ∨ v ∈ I) = (Even (G.dist r v) ∨ v ∈ I)
      rw [ha]
    by_cases he : r = s
    · have hrI : r ∈ I := he.symm ▸ hsI
      obtain ⟨T, i, hc, hT⟩ := even_pinned_root_dominating_paid_le_one G hG hα r (I : Set V) hI hrI
      have heq : T.filter paid = @Finset.filter V _ i T := by simp only [hp]
      have hc' : (T.filter paid).card ≤ 1 := heq ▸ hc
      let W := insert r T
      have hW : IsConnectedDominating G (W : Set V) :=
        connected_dominating_mono G (fun _ hx => Finset.mem_insert_of_mem hx) hT
      have hsub : W.filter paid ⊆ insert r (T.filter paid) := by
        intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hm, hpay⟩
        rcases Finset.mem_insert.mp hm with he' | hm'
        · exact Finset.mem_insert.mpr (Or.inl he')
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hm', hpay⟩)
      have hcW := (Finset.card_le_card hsub).trans (Finset.card_insert_le r (T.filter paid))
      exact common W (Finset.mem_insert_self _ _) (by omega) hW
    · obtain ⟨T, i, hrT, hc, hT⟩ := even_pin_dominating_paid_le_two G hG hα r (I : Set V)
        hI s hsI he (congrFun ha s ▸ hsA)
      have heq : T.filter paid = @Finset.filter V _ i T := by simp only [hp]
      exact common T hrT (by simpa [h1, heq]) hT
  · by_cases hrI : r ∈ I
    · obtain ⟨T, i, hrT, hc, hT⟩ := odd_paid_root_dominating_paid_le_two G hG hα r
        (I : Set V) hI hrI s hsI (congrFun ha s ▸ hsA)
      have hp : paid = (fun v => Odd (G.dist r v) ∨ v ∈ (I : Set V)) := by
        funext v
        change (A v ∨ v ∈ I) = (Odd (G.dist r v) ∨ v ∈ I)
        rw [ha]
      have heq : T.filter paid = @Finset.filter V _ i T := by simp only [hp]
      exact common T hrT (by simpa [h1, heq]) hT
    · have hf : ¬ paid r := fun h => h.elim
        (fun e => (by simp : ¬ Odd (G.dist r r)) (congrFun ha r ▸ e)) hrI
      obtain ⟨T, hrT, hc, hT⟩ := @exists_rooted_dominating_paid_le_two V _ G hG hα r paid inst hf
      exact common T hrT (by simpa [h1]) hT

end WOWII180

#print axioms WOWII180.exists_rooted_two_step
#print axioms WOWII180.two_step_is_connected_dominating
#print axioms WOWII180.exists_rooted_dominating_card_le_three

#print axioms WOWII180.exists_rooted_dominating_paid_le_two

#print axioms WOWII180.connected_dominating_mono
#print axioms WOWII180.include_free_vertices

#print axioms WOWII180.paid_budget_iff_card_budget

#print axioms WOWII180.exists_rooted_dominating_paid_le_one

#print axioms WOWII180.odd_side_dominating_paid_le_one

#print axioms WOWII180.dist_le_three_of_no_independent_triple
#print axioms WOWII180.two_step_dominating_paid_le_two
#print axioms WOWII180.even_pin_dominating_paid_le_two

#print axioms WOWII180.odd_paid_root_dominating_paid_le_two

#print axioms WOWII180.free_neighborhood_dominating_paid_le_one
#print axioms WOWII180.even_pinned_root_dominating_paid_le_one

#print axioms WOWII180.two_even_pins_dominating_budgets

#print axioms WOWII180.parity_dominating_budgets_of_no_independent_triple
