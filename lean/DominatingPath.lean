/-
SPDX-License-Identifier: MIT
Rooted connected domination lemmas for the independence-at-most-two case.
-/
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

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

end WOWII180

#print axioms WOWII180.exists_rooted_two_step
#print axioms WOWII180.two_step_is_connected_dominating
#print axioms WOWII180.exists_rooted_dominating_card_le_three

#print axioms WOWII180.exists_rooted_dominating_paid_le_two
