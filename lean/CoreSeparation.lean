/- SPDX-License-Identifier: MIT -/
import GateSplitFiber

namespace WOWII180
open SimpleGraph

variable {V K : Type*}

/-- Delete the edges internal to a supplied vertex set. -/
def outsideCoreEdges (G : SimpleGraph V) (R : Set V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ¬ (x ∈ R ∧ y ∈ R)
  symm := by
    constructor
    intro x y
    rintro ⟨h, hn⟩
    exact ⟨h.symm, fun hm => hn ⟨hm.2,hm.1⟩⟩
  loopless := by
    constructor
    intro x h
    exact G.irrefl h.1

/-- A connected ambient graph has a residual path from each vertex to
some core vertex, after deleting the internal core edges. -/
theorem outsideCoreEdges_reachable_gate
    (G : SimpleGraph V) (s : K → V) (hG : G.Connected) (k₀ : K) (x : V) :
    ∃ k, (outsideCoreEdges G (Set.range s)).Reachable x (s k) := by
  classical
  let F := outsideCoreEdges G (Set.range s)
  have walk {a b : V} (p : G.Walk a b) :
      (∃ k, F.Reachable a (s k)) → ∃ k, F.Reachable b (s k) := by
    induction p with
    | nil => exact id
    | @cons a b c e p ih =>
      intro h
      apply ih
      by_cases h₂ : b ∈ Set.range s
      · obtain ⟨k,rfl⟩ := h₂
        exact ⟨k,Reachable.rfl⟩
      · obtain ⟨k,hk⟩ := h
        have he : F.Adj a b := ⟨e,fun h => h₂ h.2⟩
        exact ⟨k,he.symm.reachable.trans hk⟩
  obtain ⟨p⟩ := hG (s k₀) x
  exact walk p ⟨k₀,Reachable.rfl⟩

/-- If deleting the internal core edges separates distinct core vertices,
the residual components supply the gate labels used for subdivision. -/
theorem exists_gate_map_of_core_separation
    (G : SimpleGraph V) (B : SimpleGraph K) (s : B ↪g G)
    (hG : G.Connected) (k₀ : K)
    (sep : ∀ k l, (outsideCoreEdges G (Set.range s)).Reachable (s k) (s l) → k = l) :
    ∃ g : V → K, (∀ k, g (s k) = k) ∧
      (∀ a b, G.Adj a b → g a ≠ g b →
        a = s (g a) ∧ b = s (g b) ∧ B.Adj (g a) (g b)) := by
  classical
  let F := outsideCoreEdges G (Set.range s)
  have someGate (x : V) : ∃ k, F.Reachable x (s k) :=
    outsideCoreEdges_reachable_gate G s hG k₀ x
  choose g hg using someGate
  have hg₀ (k : K) : g (s k) = k :=
    (sep k (g (s k)) (hg (s k))).symm
  refine ⟨g,hg₀,?_⟩
  intro a b e hab
  have ht : a ∈ Set.range s ∧ b ∈ Set.range s := by
    by_contra hc
    have he : F.Adj a b := ⟨e,hc⟩
    exact hab (sep _ _ ((hg a).symm.trans (he.reachable.trans (hg b))))
  obtain ⟨⟨k,rfl⟩,⟨l,rfl⟩⟩ := ht
  rw [hg₀ k,hg₀ l]
  exact ⟨rfl,rfl,s.map_rel_iff.mp e⟩

/-- The residual separation test is also necessary for the gate
description: a residual walk cannot leave its gate label. -/
theorem core_separation_of_gate_map (G : SimpleGraph V) (B : SimpleGraph K)
    (s : B ↪g G) (g : V → K) (hs : ∀ k, g (s k) = k)
    (cross : ∀ a b, G.Adj a b → g a ≠ g b →
      a = s (g a) ∧ b = s (g b) ∧ B.Adj (g a) (g b))
    {k l : K} (h : (outsideCoreEdges G (Set.range s)).Reachable (s k) (s l)) :
    k = l := by
  let F := outsideCoreEdges G (Set.range s)
  have walk {a b : V} (p : F.Walk a b) : g a = g b := by
    induction p with
    | nil => rfl
    | @cons a b c e p ih =>
      refine Eq.trans ?_ ih
      by_contra hne
      have ee : G.Adj a b ∧ ¬ (a ∈ Set.range s ∧ b ∈ Set.range s) := e
      obtain ⟨ha,hb,_⟩ := cross a b ee.1 hne
      exact ee.2 ⟨⟨g a,ha.symm⟩,⟨g b,hb.symm⟩⟩
  obtain ⟨p⟩ := h
  simpa only [hs] using walk p

variable [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]

/-- An induced connected bipartite core with separated residual
components supports twice-subdivision in a possibly nonbipartite ambient graph. -/
theorem twiceSplit_transfer_of_separated_induced_core
    (G : SimpleGraph V) (B : SimpleGraph K) (s : B ↪g G)
    (hG : G.Connected) (hB : B.Connected) (bB : B.IsBipartite)
    (sep : ∀ k l, (outsideCoreEdges G (Set.range s)).Reachable (s k) (s l) → k = l)
    (k l : K) (e : B.Adj k l) (w : subdivisionWitnesses G) :
    subdivisionWitnesses (twiceSplit G (s k) (s l)) := by
  obtain ⟨g,hg,cross⟩ := exists_gate_map_of_core_separation G B s hG k sep
  have eB : B.Adj (g (s k)) (g (s l)) := by rwa [hg,hg]
  exact twiceSplit_transfer_of_separated_bipartite_gates G B g s.toHom hg
    (s k) (s l) (s.map_rel_iff.mpr e) eB hG hB bB cross w

end WOWII180

#print axioms WOWII180.exists_gate_map_of_core_separation
#print axioms WOWII180.twiceSplit_transfer_of_separated_induced_core

#print axioms WOWII180.core_separation_of_gate_map
