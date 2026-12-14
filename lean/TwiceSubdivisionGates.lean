/- SPDX-License-Identifier: MIT -/
import TwiceSubdivisionBipartite

namespace WOWII180
open SimpleGraph

variable {V K : Type*} [Fintype K] [DecidableEq K]

private theorem even_add_offset (a b k : Nat) (h : Even a ↔ Even b) :
    Even (a + k) ↔ Even (b + k) := by
  simp only [Nat.even_iff] at *
  omega

/-- Supplied gate distances transport the core's parity to an ambient graph
whose attachments are not required to be bipartite. -/
theorem twiceSplit_parity_of_gate_distances
    (G : SimpleGraph V) (B : SimpleGraph K) (u v : V)
    (g : V → K) (o : V → Nat)
    (eB : B.Adj (g u) (g v)) (cB : B.Connected) (bB : B.IsBipartite)
    (hSame : ∀ x y, g x = g y →
      (twiceSplit G u v).dist (.inl x) (.inl y) = G.dist x y)
    (hOld : ∀ x y, g x ≠ g y →
      G.dist x y = B.dist (g x) (g y) + (o x + o y))
    (hOldSplit : ∀ x y, g x ≠ g y →
      (twiceSplit G u v).dist (.inl x) (.inl y) =
        (twiceSplit B (g u) (g v)).dist (.inl (g x)) (.inl (g y)) + (o x + o y))
    (hProxy : ∀ b x, G.dist (twiceSplitProjection u v (.inr b)) x =
      B.dist (twiceSplitProjection (g u) (g v) (.inr b)) (g x) + o x)
    (hFlag : ∀ b x, (twiceSplit G u v).dist (.inr b) (.inl x) =
      (twiceSplit B (g u) (g v)).dist (.inr b) (.inl (g x)) + o x) :
    (∀ r x, Even ((twiceSplit G u v).dist r (.inl x)) ↔
      Even (G.dist (twiceSplitProjection u v r) x)) ∧
    (∀ r, ∃ b : Bool, ∀ c : Bool,
      Even ((twiceSplit G u v).dist r (.inr c)) ↔ c = b) := by
  obtain ⟨p,q⟩ := twiceSplit_parity_of_bipartite B (g u) (g v) eB cB bB
  constructor
  · intro r x
    cases r with
    | inl y =>
      change Even ((twiceSplit G u v).dist (.inl y) (.inl x)) ↔ Even (G.dist y x)
      by_cases h : g y = g x
      · rw [hSame y x h]
      · rw [hOldSplit y x h, hOld y x h]
        exact even_add_offset _ _ _ (p (.inl (g y)) (g x))
    | inr b =>
      rw [hFlag, hProxy]
      exact even_add_offset _ _ _ (p (.inr b) (g x))
  · intro r
    cases r with
    | inl x =>
      obtain ⟨b,hb⟩ := q (.inl (g x))
      have aux (c : Bool) :
          (twiceSplit G u v).dist (.inl x) (.inr c) =
            (twiceSplit B (g u) (g v)).dist (.inl (g x)) (.inr c) + o x := by
        calc
          _ = (twiceSplit G u v).dist (.inr c) (.inl x) := SimpleGraph.dist_comm
          _ = _ := (hFlag c x).trans (congrArg (· + o x) SimpleGraph.dist_comm)
      by_cases h : Even (o x)
      · refine ⟨b, fun c => ?_⟩
        rw [aux, ← hb c]
        simp only [Nat.even_iff] at *
        omega
      · refine ⟨!b, fun c => ?_⟩
        rw [aux]
        specialize hb c
        simp only [Nat.even_iff] at *
        cases b <;> cases c <;> simp_all <;> omega
    | inr b =>
      refine ⟨b, fun c => ?_⟩
      by_cases h : c = b
      · subst c
        simp
      · have e : (twiceSplit G u v).Adj (.inr b) (.inr c) := by
          change b ≠ c
          exact Ne.symm h
        have hd := SimpleGraph.dist_eq_one_iff_adj.mpr e
        simp [h, hd]

end WOWII180

#print axioms WOWII180.twiceSplit_parity_of_gate_distances
