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
