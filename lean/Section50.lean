/-
SPDX-License-Identifier: MIT
Combining the two verified certificates in Section 50.
-/
import PinnedFour
import DominatingPath
import JoinCertificates

namespace WOWII180

open SimpleGraph

variable {V : Type*}

/-- Section 50 when both the graph and its complement are connected.
The maximum pinned bipartite order supplies the two domination budgets. -/
theorem alpha_two_with_connected_complement [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (hcG : Gᶜ.Connected)
    (hα : ∀ ⦃a b c⦄, Gᶜ.Adj a b → Gᶜ.Adj b c → ¬ Gᶜ.Adj a c)
    (r : V) (I : Finset V) (hI : G.IsIndepSet (I : Set V))
    (A : V → Prop) [DecidablePred A]
    (hA : A = (fun v => Even (G.dist r v)) ∨ A = (fun v => Odd (G.dist r v))) :
    let S := I.filter A
    let paid := fun v => A v ∨ v ∈ I
    ∃ (B : Finset V) (_ : DecidablePred paid),
      S ⊆ B ∧ B.card = 4 ∧ (G.induce (B : Set V)).IsBipartite ∧
      (∀ U : Finset V, (G.induce (U : Set V)).IsBipartite → U.card ≤ B.card) ∧
      (∃ T : Finset V, (T.filter paid).card ≤ B.card - 1 - S.card ∧
        IsConnectedDominating G (T : Set V)) ∧
      (∃ T : Finset V, r ∈ T ∧
        (T.filter paid).card ≤ B.card - 1 - S.card + (if r ∈ S then 1 else 0) ∧
        IsConnectedDominating G (T : Set V)) := by
  obtain ⟨B, hIB, hb, hB, hmax⟩ := maximum_pinned_bipartite_order_four G hG hcG hα (I : Set V) hI
  obtain ⟨i, hfree, hroot⟩ := parity_dominating_budgets_of_no_independent_triple G hG hα r I hI A hA
  refine ⟨B, i, fun x hx => hIB ((Finset.mem_filter.mp hx).1), hb, hB, hmax, ?_, ?_⟩
  · simpa only [hb] using hfree
  · simpa only [hb] using hroot

/-- Both budgets of Section 50 for every nontrivial connected graph
with no independent triple, whether or not its complement is connected. -/
theorem alpha_two_parity_budgets [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected)
    (hα : ∀ ⦃a b c⦄, Gᶜ.Adj a b → Gᶜ.Adj b c → ¬ Gᶜ.Adj a c)
    (r : V) (I : Finset V) (hI : G.IsIndepSet (I : Set V))
    (A : V → Prop) [d : DecidablePred A]
    (hA : A = (fun v => Even (G.dist r v)) ∨ A = (fun v => Odd (G.dist r v))) :
    let paid := fun v => A v ∨ v ∈ I
    ∃ _ : DecidablePred paid, HasJoinBudget G r (@Finset.filter V A d I) paid := by
  classical
  by_cases hcG : Gᶜ.Connected
  · obtain ⟨B, i, hSB, _, hB, _, hT, hR⟩ :=
      alpha_two_with_connected_complement G hG hcG hα r I hI A hA
    exact ⟨i, B, hSB, hB, hT, hR⟩
  · exact join_budgets_of_compl_not_connected G hcG r I hI A hA

end WOWII180

#print axioms WOWII180.alpha_two_with_connected_complement
#print axioms WOWII180.alpha_two_parity_budgets
