/- SPDX-License-Identifier: MIT -/
import GateMetric

namespace WOWII180
open SimpleGraph

variable {V : Type*}

/-- Attach a path of length n+2, with exactly n+1 new vertices,
between u and v. No other edge touches the new vertices. -/
def corridor (G : SimpleGraph V) (u v : V) (n : ℕ) :
    SimpleGraph (V ⊕ Fin (n + 1)) where
  Adj a b := match a, b with
    | .inl x, .inl y => G.Adj x y
    | .inl x, .inr i | .inr i, .inl x =>
        (x = u ∧ i.val = 0) ∨ (x = v ∧ i.val = n)
    | .inr i, .inr j => i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := by
    constructor
    intro a b h
    cases a <;> cases b
    · exact G.symm.symm _ _ h
    · exact h
    · exact h
    · exact Or.symm h
  loopless := by
    constructor
    intro a
    cases a with
    | inl x => exact G.loopless.irrefl x
    | inr i =>
      change ¬ (i.val + 1 = i.val ∨ i.val + 1 = i.val)
      omega

/-- The original graph embeds by inclusion. -/
def corridorCoreHom (G : SimpleGraph V) (u v : V) (n : ℕ) :
    G →g corridor G u v n where
  toFun := Sum.inl
  map_rel' := fun e => e

/-- Core-root distance candidate: enter the path at the cheaper terminal. -/
noncomputable def corridorCorePotential (G : SimpleGraph V) (u v x : V) (n : ℕ) :
    (V ⊕ Fin (n+1)) → ℕ
  | .inl y => G.dist x y
  | .inr i => min (G.dist x u + i.val + 1) (G.dist x v + (n - i.val) + 1)

/-- With a long enough corridor, the core-root candidate is 1-Lipschitz
along all edges, including both attachment edges. -/
theorem corridor_core_potential_step (G : SimpleGraph V) (u v x : V) (n : ℕ)
    (hG : G.Connected) (hlen : G.dist u v ≤ n + 2)
    {a b : V ⊕ Fin (n+1)} (e : (corridor G u v n).Adj a b) :
    corridorCorePotential G u v x n b ≤ corridorCorePotential G u v x n a + 1 := by
  have huv := hG.dist_triangle (u := x) (v := u) (w := v)
  have hvu := hG.dist_triangle (u := x) (v := v) (w := u)
  rw [SimpleGraph.dist_comm (u := v) (v := u)] at hvu
  cases a with
  | inl y =>
    cases b with
    | inl z =>
      change G.Adj y z at e
      have hz := hG.dist_triangle (u := x) (v := y) (w := z)
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr e] at hz
      exact hz
    | inr j =>
      change (y = u ∧ j.val = 0) ∨ (y = v ∧ j.val = n) at e
      rcases e with ⟨rfl, hj⟩ | ⟨rfl, hj⟩
      · simp [corridorCorePotential, hj, min_def]
        split <;> omega
      · simp [corridorCorePotential, hj, min_def]
        split <;> omega
  | inr i =>
    cases b with
    | inl z =>
      change (z = u ∧ i.val = 0) ∨ (z = v ∧ i.val = n) at e
      rcases e with ⟨rfl, hi⟩ | ⟨rfl, hi⟩
      · simp [corridorCorePotential, hi, min_def]
        split <;> omega
      · simp [corridorCorePotential, hi, min_def]
        split <;> omega
    | inr j =>
      change i.val + 1 = j.val ∨ j.val + 1 = i.val at e
      simp only [corridorCorePotential, min_def]
      split <;> split <;> (rcases e with h | h) <;> omega

/-- The core-root candidate is a lower bound at every reachable vertex. -/
theorem corridor_core_potential_le_dist (G : SimpleGraph V) (u v x : V) (n : ℕ)
    (hG : G.Connected) (hlen : G.dist u v ≤ n + 2)
    {b : V ⊕ Fin (n+1)} (hb : (corridor G u v n).Reachable (.inl x) b) :
    corridorCorePotential G u v x n b ≤ (corridor G u v n).dist (.inl x) b := by
  obtain ⟨p,hp⟩ := hb.exists_walk_length_eq_dist
  have h := walk_potential_le (corridorCorePotential G u v x n)
    (fun _ _ e => corridor_core_potential_step G u v x n hG hlen e) p
  simpa [corridorCorePotential, hp] using h

/-- Adding a corridor no shorter than the old terminal distance preserves
all old-to-old distances, even when the core is not bipartite. -/
theorem corridor_dist_core_core (G : SimpleGraph V) (u v x y : V) (n : ℕ)
    (hG : G.Connected) (hlen : G.dist u v ≤ n + 2) :
    (corridor G u v n).dist (.inl x) (.inl y) = G.dist x y := by
  obtain ⟨p,hp⟩ := hG.exists_walk_length_eq_dist x y
  let q := p.map (corridorCoreHom G u v n)
  apply Nat.le_antisymm
  · have hd := SimpleGraph.dist_le q
    change (corridor G u v n).dist (.inl x) (.inl y) ≤ q.length at hd
    simpa [q, hp] using hd
  · exact corridor_core_potential_le_dist G u v x n hG hlen ⟨q⟩

end WOWII180

#print axioms WOWII180.corridor_core_potential_le_dist
#print axioms WOWII180.corridor_dist_core_core
