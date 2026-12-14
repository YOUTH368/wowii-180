/- SPDX-License-Identifier: MIT -/
import TwiceSubdivision

namespace WOWII180
open SimpleGraph

variable {V : Type*} [DecidableEq V]

private def flipTwo (x : Fin 2) : Fin 2 := if x = 0 then 1 else 0

private theorem flipTwo_ne (x : Fin 2) : flipTwo x ≠ x := by
  fin_cases x <;> decide

/-- Every induced bipartite witness extends by both new vertices
when an edge is replaced by a path of length three. -/
theorem twiceSplit_bipartite_lift (G : SimpleGraph V) (u v : V) (e : G.Adj u v)
    (B : Finset V) (hB : (G.induce (B : Set V)).IsBipartite) :
    ∃ D : Finset (V ⊕ Bool), ((twiceSplit G u v).induce (D : Set (V ⊕ Bool))).IsBipartite
      ∧ D.card = B.card + 2 := by
  classical
  let D := B.disjSum (Finset.univ : Finset Bool)
  obtain ⟨c,hc⟩ := hB
  let f (x : V) : Fin 2 := if h : x ∈ B then c ⟨x,h⟩ else 0
  have hf (x y : V) (hx : x ∈ B) (hy : y ∈ B) (h : G.Adj x y) : f x ≠ f y := by
    simpa [f,hx,hy] using hc (show (G.induce (B : Set V)).Adj ⟨x,hx⟩ ⟨y,hy⟩ from h)
  let base : Fin 2 := if u ∈ B then f u else if v ∈ B then flipTwo (f v) else 0
  let C : V ⊕ Bool → Fin 2 :=
    fun w => match w with
    | .inl x => f x
    | .inr b => if b then base else flipTwo base
  have hedge (x : V) (hx : x ∈ B) (b : Bool) (h : x = (if b then v else u)) :
      C (.inl x) ≠ C (.inr b) := by
    cases b
    · change x = u at h
      subst x
      change f u ≠ flipTwo base
      simpa [base,hx] using (flipTwo_ne (f u)).symm
    · change x = v at h
      subst x
      change f v ≠ base
      by_cases hu : u ∈ B
      · simpa [base,hu] using (hf u v hu hx e).symm
      · simpa [base,hu,hx] using (flipTwo_ne (f v)).symm
  refine ⟨D,⟨(fun w => C w.1),?_⟩,?_⟩
  · rintro ⟨x,hx⟩ ⟨y,hy⟩ hxy
    change C x ≠ C y
    change twiceSplitAdj G u v x y at hxy
    cases x with
    | inl x =>
      have hxB : x ∈ B := by simpa [D] using hx
      cases y with
      | inl y =>
        have hyB : y ∈ B := by simpa [D] using hy
        exact hf x y hxB hyB hxy.1
      | inr b => exact hedge x hxB b hxy
    | inr a =>
      cases y with
      | inl y =>
        have hyB : y ∈ B := by simpa [D] using hy
        exact (hedge y hyB a hxy).symm
      | inr b =>
        change a ≠ b at hxy
        cases a <;> cases b
        · exact False.elim (hxy rfl)
        · exact flipTwo_ne base
        · exact (flipTwo_ne base).symm
        · exact False.elim (hxy rfl)
  · simp [D,Finset.card_disjSum]


variable [Fintype V]

/-- An unpinned fixed-root witness statement for every independent set.
The maximizers over roots and independent sets recover the #180 bound. -/
def subdivisionWitnesses {W : Type*} [Fintype W] (G : SimpleGraph W) : Prop :=
  ∀ (r : W) (I : Finset W), G.IsIndepSet (I : Set W) →
    ∃ (B : Finset W) (T : SimpleGraph W) (_ : DecidableRel T.Adj),
      (G.induce (B : Set W)).IsBipartite ∧ T ≤ G ∧ T.IsTree ∧
      1 + I.card + ((Finset.univ : Finset W).filter (fun w => Even (G.dist r w))).card ≤
        ((Finset.univ : Finset W).filter (fun w => T.degree w = 1)).card + B.card

/-- The checked independence and bipartite transfers assemble a
subdivision proof once the parity profiles and tree transport are
supplied. This does not assert either remaining hypothesis. -/
theorem twiceSplit_transfer_of_parity_and_trees
    (G : SimpleGraph V) (u v : V) (e : G.Adj u v)
    (hG : subdivisionWitnesses G)
    (p : V ⊕ Bool → V)
    (hOld : ∀ r x, Even ((twiceSplit G u v).dist r (Sum.inl x)) ↔ Even (G.dist (p r) x))
    (hNew : ∀ r, ∃ b : Bool, ∀ c, Even ((twiceSplit G u v).dist r (Sum.inr c)) ↔ c = b)
    (hTrees : ∀ (T : SimpleGraph V) [DecidableRel T.Adj], T ≤ G → T.IsTree →
      ∃ (T' : SimpleGraph (V ⊕ Bool)) (_ : DecidableRel T'.Adj),
        T' ≤ twiceSplit G u v ∧ T'.IsTree ∧
        ((Finset.univ : Finset V).filter (fun w => T.degree w = 1)).card ≤
          ((Finset.univ : Finset (V ⊕ Bool)).filter (fun w => T'.degree w = 1)).card) :
    subdivisionWitnesses (twiceSplit G u v) := by
  classical
  intro r J hJ
  obtain ⟨I,hI,hIcard⟩ := twiceSplit_independent_upper G u v J hJ
  obtain ⟨B,T,dec,hB,hsub,ht,hbound⟩ := hG (p r) I hI
  obtain ⟨D,hD,hDcard⟩ := twiceSplit_bipartite_lift G u v e B hB
  obtain ⟨T',dec',hsub',ht',hLeaves⟩ := @hTrees T dec hsub ht
  obtain ⟨b,hb⟩ := hNew r
  have hEven := paired_extension_even_count G (twiceSplit G u v) r (p r) b (hOld r) hb
  refine ⟨D,T',dec',hD,hsub',ht',?_⟩
  rw [hEven,hDcard]
  omega

end WOWII180

#print axioms WOWII180.twiceSplit_bipartite_lift
#print axioms WOWII180.twiceSplit_transfer_of_parity_and_trees
