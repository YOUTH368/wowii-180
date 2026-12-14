/- SPDX-License-Identifier: MIT -/
import TwiceSubdivisionLeaves
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

namespace WOWII180
open SimpleGraph

variable {V : Type*}

/-- In a connected two-colored graph, equality of colors characterizes
the parity of distance. -/
theorem even_dist_iff_bool_color_eq
    (G : SimpleGraph V) (h : G.Connected) (c : G.Coloring Bool) (x y : V) :
    Even (G.dist x y) ↔ c x = c y := by
  obtain ⟨p,hp⟩ := h.exists_walk_length_eq_dist x y
  rw [← hp,c.even_length_iff_congr,← Bool.eq_iff_iff]

/-- The canonical old-root projection sends the two new vertices to
the old vertices of their inherited colors. -/
def twiceSplitProjection (u v : V) : V ⊕ Bool → V
  | .inl a => a
  | .inr false => v
  | .inr true => u

variable [Fintype V] [DecidableEq V]

/-- In a connected bipartite graph, subdividing any edge twice
preserves all old root profiles and makes exactly one new vertex even
from each root. The proof uses an explicit inherited two-coloring. -/
theorem twiceSplit_parity_of_bipartite
    (G : SimpleGraph V) (u v : V) (e : G.Adj u v) (hG : G.Connected) (hB : G.IsBipartite) :
    (∀ (r : V ⊕ Bool) (x : V), Even ((twiceSplit G u v).dist r (Sum.inl x)) ↔
      Even (G.dist (twiceSplitProjection u v r) x)) ∧
    (∀ r : V ⊕ Bool, ∃ b : Bool, ∀ c : Bool,
      Even ((twiceSplit G u v).dist r (Sum.inr c)) ↔ c = b) := by
  classical
  let H := twiceSplit G u v
  let p := twiceSplitProjection u v
  obtain ⟨T,hT,ht⟩ := hG.exists_isTree_le
  obtain ⟨T',_,hT',ht',_⟩ := twiceSplit_spanning_tree_leaf_lift G u v e T hT ht
  have hcH : H.Connected := ht'.1.mono hT'
  let c : G.Coloring Bool := recolorOfEquiv G finTwoEquiv hB.some
  have huv : c u ≠ c v := c.valid e
  let C : H.Coloring Bool := Coloring.mk (fun w => c (p w)) (by
    intro x y hxy
    change twiceSplitAdj G u v x y at hxy
    rcases x with x | x <;> rcases y with y | y
    · exact c.valid hxy.1
    · cases y
      · have h : x = u := hxy
        subst x
        exact huv
      · have h : x = v := hxy
        subst x
        exact huv.symm
    · cases x
      · have h : y = u := hxy
        subst y
        exact huv.symm
      · have h : y = v := hxy
        subst y
        exact huv
    · change x ≠ y at hxy
      cases x <;> cases y
      · exact False.elim (hxy rfl)
      · exact huv.symm
      · exact huv
      · exact False.elim (hxy rfl))
  refine ⟨?_,?_⟩
  · intro r x
    exact (even_dist_iff_bool_color_eq H hcH C r (.inl x)).trans
      (even_dist_iff_bool_color_eq G hG c (p r) x).symm
  · intro r
    by_cases h : C r = c u
    · refine ⟨true,fun b => ?_⟩
      rw [even_dist_iff_bool_color_eq H hcH C]
      cases b
      · change (C r = c v) ↔ false = true
        rw [h]
        simp [huv]
      · change (C r = c u) ↔ true = true
        simp [h]
    · have hv : C r = c v := by
        cases hcr : C r <;> cases hu : c u <;> cases hv : c v <;> simp_all
        all_goals exact huv (hu.trans hv.symm)
      refine ⟨false,fun b => ?_⟩
      rw [even_dist_iff_bool_color_eq H hcH C]
      cases b
      · change (C r = c v) ↔ false = false
        simp [hv]
      · change (C r = c u) ↔ true = false
        simp [h]

/-- End-to-end conditional propagation of the old #180 witnesses on a
finite connected bipartite graph, with no distance hypothesis supplied. -/
theorem twiceSplit_transfer_of_bipartite
    (G : SimpleGraph V) (u v : V) (e : G.Adj u v) (hG : G.Connected) (hB : G.IsBipartite)
    (h : subdivisionWitnesses G) : subdivisionWitnesses (twiceSplit G u v) := by
  obtain ⟨hOld,hNew⟩ := twiceSplit_parity_of_bipartite G u v e hG hB
  exact twiceSplit_transfer_of_parity G u v e h (twiceSplitProjection u v) hOld hNew


/-- In the bipartite case no extra metric hypotheses are needed for
the exact maximum even-shell count. -/
theorem twiceSplit_max_even_count_of_bipartite
    (G : SimpleGraph V) (u v : V) (e : G.Adj u v) (hG : G.Connected) (hB : G.IsBipartite) :
    (Finset.univ.sup fun r => (Finset.univ.filter fun x => Even ((twiceSplit G u v).dist r x)).card) =
      (Finset.univ.sup fun r => (Finset.univ.filter fun x => Even (G.dist r x)).card) + 1 := by
  let _ : Nonempty V := hG.nonempty
  obtain ⟨hOld,hNew⟩ := twiceSplit_parity_of_bipartite G u v e hG hB
  exact paired_extension_max_even_count G (twiceSplit G u v) (twiceSplitProjection u v)
    (fun _ => rfl) hOld hNew

end WOWII180

#print axioms WOWII180.even_dist_iff_bool_color_eq
#print axioms WOWII180.twiceSplit_parity_of_bipartite
#print axioms WOWII180.twiceSplit_transfer_of_bipartite
#print axioms WOWII180.twiceSplit_max_even_count_of_bipartite
