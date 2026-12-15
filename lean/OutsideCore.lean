/- SPDX-License-Identifier: MIT -/
import CoreSeparation

namespace WOWII180
open SimpleGraph

variable {V K : Type*}

/-- The graph induced on vertices outside a supplied core. -/
abbrev outsideCoreInduced (G : SimpleGraph V) (R : Set V) :
    SimpleGraph {x : V // x ∉ R} :=
  G.induce Rᶜ

/-- Every outside component touches at most one core vertex. -/
def outsideComponentsSingleGate (G : SimpleGraph V) (s : K → V) : Prop :=
  ∀ (k l : K) (a b : {x : V // x ∉ Set.range s}),
    (outsideCoreInduced G (Set.range s)).Reachable a b →
      G.Adj (s k) a.val → G.Adj (s l) b.val → k = l

/-- A walk after removing core-internal edges cannot go from one core
vertex to another when each outside component has a single attachment. -/
theorem core_separation_of_outside_components
    (G : SimpleGraph V) (s : K → V) (hs : outsideComponentsSingleGate G s)
    {k l : K} (reach : (outsideCoreEdges G (Set.range s)).Reachable (s k) (s l)) :
    s k = s l := by
  classical
  let R := Set.range s
  let F := outsideCoreEdges G R
  let Q := outsideCoreInduced G R
  let P : V → Prop := fun x =>
    x = s k ∨ ∃ a b : {x : V // x ∉ R}, b.val = x ∧ G.Adj (s k) a.val ∧ Q.Reachable a b
  have step (x y : V) (e : F.Adj x y) (hx : P x) : P y := by
    have ee : G.Adj x y ∧ ¬ (x ∈ R ∧ y ∈ R) := e
    rcases hx with rfl | ⟨a,b,rfl,ea,ab⟩
    · have hy : y ∉ R := fun h => ee.2 ⟨⟨k,rfl⟩,h⟩
      exact Or.inr ⟨⟨y,hy⟩,⟨y,hy⟩,rfl,ee.1,Reachable.rfl⟩
    · by_cases hy : y ∈ R
      · obtain ⟨j,rfl⟩ := hy
        exact Or.inl (congrArg s (hs k j a b ab ea ee.1.symm).symm)
      · let c : {x : V // x ∉ R} := ⟨y,hy⟩
        have bc : Q.Adj b c := ee.1
        exact Or.inr ⟨a,c,rfl,ea,ab.trans bc.reachable⟩
  have pass {x y : V} (p : F.Walk x y) : P x → P y := by
    induction p with
    | nil => exact id
    | @cons a b c e p ih => exact fun h => ih (step a b e h)
  obtain ⟨p⟩ := reach
  rcases pass p (Or.inl rfl) with h | ⟨_,b,h,_⟩
  · exact h.symm
  · exact False.elim (b.property ⟨l,h.symm⟩)

/-- Conversely, two attachments of an outside component would join
their two gates by a residual walk. -/
theorem outside_components_of_core_separation
    (G : SimpleGraph V) (s : K → V)
    (sep : ∀ k l, (outsideCoreEdges G (Set.range s)).Reachable (s k) (s l) → k = l) :
    outsideComponentsSingleGate G s := by
  intro k l a b hr ea eb
  let F := outsideCoreEdges G (Set.range s)
  let Q := outsideCoreInduced G (Set.range s)
  let inc : Q →g F := {
    toFun := Subtype.val
    map_rel' := by
      intro p q e
      exact ⟨e, fun h => p.property h.1⟩ }
  have e₁ : F.Adj (s k) a.val := ⟨ea,fun h => a.property h.2⟩
  have e₂ : F.Adj b.val (s l) := ⟨eb.symm,fun h => b.property h.1⟩
  exact sep k l (e₁.reachable.trans ((hr.map inc).trans e₂.reachable))

variable [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]

/-- An induced bipartite core with singly attached outside components
supports two-subdivision, without specifying any gate labels. -/
theorem twiceSplit_transfer_of_single_outside_attachments
    (G : SimpleGraph V) (B : SimpleGraph K) (s : B ↪g G)
    (hG : G.Connected) (hB : B.Connected) (bB : B.IsBipartite)
    (h : outsideComponentsSingleGate G s)
    (k l : K) (e : B.Adj k l) (w : subdivisionWitnesses G) :
    subdivisionWitnesses (twiceSplit G (s k) (s l)) :=
  twiceSplit_transfer_of_separated_induced_core G B s hG hB bB
    (fun _ _ hr => s.injective (core_separation_of_outside_components G s h hr)) k l e w

end WOWII180

#print axioms WOWII180.core_separation_of_outside_components
#print axioms WOWII180.outside_components_of_core_separation
#print axioms WOWII180.twiceSplit_transfer_of_single_outside_attachments
