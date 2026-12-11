/-
SPDX-License-Identifier: MIT
A partial lemma for WOWII #180, not a proof of the conjecture.
-/
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace WOWII180

open SimpleGraph

variable {V : Type*}

/-- The endpoints of any edge of a triangle-free graph can be covered by a
two-edge matching if neither the graph nor its complement has an isolated vertex. -/
theorem edge_covered_by_two_matching_edges
    (H : SimpleGraph V)
    (hn : ∀ v, ∃ u, H.Adj v u)
    (hcn : ∀ v, ∃ u, Hᶜ.Adj v u)
    (ht : ∀ ⦃a b c⦄, H.Adj a b → H.Adj b c → ¬ H.Adj a c)
    {a b : V} (hab : H.Adj a b) :
    ∃ w x y z : V, H.Adj w x ∧ H.Adj y z ∧
      w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z ∧
      (a = w ∨ a = x ∨ a = y ∨ a = z) ∧
      (b = w ∨ b = x ∨ b = y ∨ b = z) := by
  classical
  by_cases h : ∃ c d, H.Adj c d ∧ c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b
  · obtain ⟨c, d, hcd, hca, hcb, hda, hdb⟩ := h
    exact ⟨a, b, c, d, hab, hcd, Ne.symm hca, Ne.symm hda,
      Ne.symm hcb, Ne.symm hdb, Or.inl rfl, Or.inr (Or.inl rfl)⟩
  · have cover : ∀ {c d}, H.Adj c d → c = a ∨ c = b ∨ d = a ∨ d = b := by
      intro c d hcd
      by_contra! hh
      exact h ⟨c, d, hcd, hh.1, hh.2.1, hh.2.2.1, hh.2.2.2⟩
    have other : ∀ {p q}, H.Adj p q →
        (∀ {c d}, H.Adj c d → c = p ∨ c = q ∨ d = p ∨ d = q) →
        ∃ t, H.Adj p t ∧ t ≠ q := by
      intro p q hpq hc
      by_contra! hh
      obtain ⟨t, hqt⟩ := hcn q
      have hqt' := (SimpleGraph.compl_adj H q t).mp hqt
      have htp : t ≠ p := by
        intro he
        exact hqt'.2 (he ▸ hpq.symm)
      obtain ⟨s, hts⟩ := hn t
      rcases hc hts with he | he | he | he
      · exact htp he
      · exact hqt'.1 he.symm
      · have hpt : H.Adj p t := he ▸ hts.symm
        exact hqt'.1 (hh t hpt).symm
      · exact hqt'.2 (he ▸ hts).symm
    obtain ⟨d, had, hdb⟩ := other hab (fun hcd => cover hcd)
    obtain ⟨c, hbc, hca⟩ := other hab.symm (fun hcd => by
      rcases cover hcd with h' | h' | h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inl h'
      · exact Or.inr (Or.inr (Or.inr h'))
      · exact Or.inr (Or.inr (Or.inl h')))
    have hdc : d ≠ c := by
      intro he
      exact ht hab hbc (he ▸ had)
    exact ⟨a, d, b, c, had, hbc, hab.ne, Ne.symm hca, hdb, hdc,
      Or.inl rfl, Or.inr (Or.inr (Or.inl rfl))⟩

/-- Two disjoint nonedges yield an induced bipartite subgraph on four vertices. -/
theorem four_of_two_nonedges (G : SimpleGraph V) [DecidableEq V]
    {a b c d : V} (hab : Gᶜ.Adj a b) (hcd : Gᶜ.Adj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    let T : Finset V := {a, b, c, d}
    T.card = 4 ∧ (G.induce (T : Set V)).IsBipartite := by
  simp only
  have hab' := (SimpleGraph.compl_adj G a b).mp hab
  have hcd' := (SimpleGraph.compl_adj G c d).mp hcd
  constructor
  · simp [hab'.1, hcd'.1, hac, had, hbc, hbd]
  · let T : Finset V := {a, b, c, d}
    refine ⟨Coloring.mk (fun u : (T : Set V) =>
      if u.val = a ∨ u.val = b then (0 : Fin 2) else 1) ?_⟩
    intro u v huv
    obtain ⟨u, hu⟩ := u
    obtain ⟨v, hv⟩ := v
    change G.Adj u v at huv
    change (if u = a ∨ u = b then (0 : Fin 2) else 1) ≠
      (if v = a ∨ v = b then (0 : Fin 2) else 1)
    have hu' : u = a ∨ u = b ∨ u = c ∨ u = d := by simpa [T] using hu
    have hv' : v = a ∨ v = b ∨ v = c ∨ v = d := by simpa [T] using hv
    have hba : ¬ G.Adj b a := fun h => hab'.2 h.symm
    have hdc : ¬ G.Adj d c := fun h => hcd'.2 h.symm
    rcases hu' with rfl | rfl | rfl | rfl <;>
      rcases hv' with rfl | rfl | rfl | rfl <;>
      simp_all [Ne.symm hac, Ne.symm had, Ne.symm hbc, Ne.symm hbd]

/-- Any independent pins in a connected graph of independence number at most
two with connected complement fit inside a four-vertex bipartite witness. -/
theorem four_vertex_bipartite_witness [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (hcG : Gᶜ.Connected)
    (hα : ∀ ⦃a b c⦄, Gᶜ.Adj a b → Gᶜ.Adj b c → ¬ Gᶜ.Adj a c)
    (S : Set V) (hS : G.IsIndepSet S) :
    ∃ T : Finset V, S ⊆ (T : Set V) ∧ T.card = 4 ∧
      (G.induce (T : Set V)).IsBipartite := by
  classical
  have hn (v : V) : ∃ u, Gᶜ.Adj v u := hcG.preconnected.exists_adj_of_nontrivial v
  have hp (v : V) : ∃ u, (Gᶜ)ᶜ.Adj v u := by
    simpa using hG.preconnected.exists_adj_of_nontrivial v
  have hpair : ∃ a b, Gᶜ.Adj a b ∧ ∀ v ∈ S, v = a ∨ v = b := by
    by_cases hs : S.Nonempty
    · obtain ⟨a, ha⟩ := hs
      by_cases hs' : ∃ b ∈ S, a ≠ b
      · obtain ⟨b, hb, hab⟩ := hs'
        have hab' := (SimpleGraph.compl_adj G a b).mpr ⟨hab, hS ha hb hab⟩
        refine ⟨a, b, hab', ?_⟩
        intro v hv
        by_contra! hv'
        have hva := (SimpleGraph.compl_adj G v a).mpr ⟨hv'.1, hS hv ha hv'.1⟩
        have hvb := (SimpleGraph.compl_adj G v b).mpr ⟨hv'.2, hS hv hb hv'.2⟩
        exact hα hva hab' hvb
      · push Not at hs'
        obtain ⟨b, hb⟩ := hn a
        exact ⟨a, b, hb, fun v hv => Or.inl (hs' v hv).symm⟩
    · obtain ⟨a⟩ := ‹Nontrivial V›.to_nonempty
      obtain ⟨b, hb⟩ := hn a
      exact ⟨a, b, hb, fun v hv => (hs ⟨v, hv⟩).elim⟩
  obtain ⟨a, b, hab, hs⟩ := hpair
  obtain ⟨w, x, y, z, hwx, hyz, hwy, hwz, hxy, hxz, ha, hb⟩ :=
    edge_covered_by_two_matching_edges Gᶜ hn hp hα hab
  refine ⟨{w, x, y, z}, ?_, four_of_two_nonedges G hwx hyz hwy hwz hxy hxz⟩
  intro v hv
  rcases hs v hv with rfl | rfl
  · simpa using ha
  · simpa using hb

/-- No induced bipartite subgraph of a graph with no independent triple
has more than four vertices. -/
theorem induced_bipartite_card_le_four (G : SimpleGraph V) [DecidableEq V]
    (hα : ∀ ⦃a b c⦄, Gᶜ.Adj a b → Gᶜ.Adj b c → ¬ Gᶜ.Adj a c)
    (T : Finset V) (hT : (G.induce (T : Set V)).IsBipartite) : T.card ≤ 4 := by
  classical
  obtain ⟨C⟩ := hT
  let t (i : Fin 2) : Finset (T : Set V) := Finset.univ.filter (fun v => C v = i)
  have bound (i : Fin 2) : (t i).card ≤ 2 := by
    by_contra! h
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp h
    have ca : C a = i := (Finset.mem_filter.mp ha).2
    have cb : C b = i := (Finset.mem_filter.mp hb).2
    have cc : C c = i := (Finset.mem_filter.mp hc).2
    have H {u v : (T : Set V)} (hne : u ≠ v) (heq : C u = C v) :
        Gᶜ.Adj u.val v.val := by
      rw [SimpleGraph.compl_adj]
      exact ⟨fun h => hne (Subtype.ext h), fun h => C.valid h heq⟩
    exact hα (H hab (ca.trans cb.symm)) (H hbc (cb.trans cc.symm)) (H hac (ca.trans cc.symm))
  have hu : t 0 ∪ t 1 = Finset.univ := by
    ext x
    simp only [Finset.mem_union, t, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have two (i : Fin 2) : i = 0 ∨ i = 1 := by omega
    exact two (C x)
  have H := Finset.card_union_le (t 0) (t 1)
  rw [hu, Finset.card_univ] at H
  have hcard : Fintype.card ((T : Set V)) = T.card := by
    exact Fintype.card_coe T
  rw [hcard] at H
  have h0 := bound 0
  have h1 := bound 1
  omega

/-- An independent pin set admits a maximum induced bipartite witness of order four. -/
theorem maximum_pinned_bipartite_order_four [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (hcG : Gᶜ.Connected)
    (hα : ∀ ⦃a b c⦄, Gᶜ.Adj a b → Gᶜ.Adj b c → ¬ Gᶜ.Adj a c)
    (S : Set V) (hS : G.IsIndepSet S) :
    ∃ T : Finset V, S ⊆ (T : Set V) ∧ T.card = 4 ∧
      (G.induce (T : Set V)).IsBipartite ∧
      ∀ U : Finset V, (G.induce (U : Set V)).IsBipartite → U.card ≤ T.card := by
  obtain ⟨T, hST, hcard, hT⟩ := four_vertex_bipartite_witness G hG hcG hα S hS
  refine ⟨T, hST, hcard, hT, ?_⟩
  intro U hU
  rw [hcard]
  exact induced_bipartite_card_le_four G hα U hU

end WOWII180

#print axioms WOWII180.edge_covered_by_two_matching_edges
#print axioms WOWII180.four_of_two_nonedges
#print axioms WOWII180.four_vertex_bipartite_witness

#print axioms WOWII180.induced_bipartite_card_le_four
#print axioms WOWII180.maximum_pinned_bipartite_order_four
