/- SPDX-License-Identifier: MIT -/
import TwiceSubdivisionGates

namespace WOWII180
open SimpleGraph

variable {V K : Type*}

/-- A potential which changes by at most one across directed edges
bounds the difference of its values by the walk length. -/
theorem walk_potential_le {G : SimpleGraph V} (f : V → Nat)
    (step : ∀ a b, G.Adj a b → f b ≤ f a + 1) {x y : V} (p : G.Walk x y) :
    f y ≤ f x + p.length := by
  induction p with
  | nil => simp
  | @cons a b c e p ih =>
    have h := step a b e
    simp only [SimpleGraph.Walk.length_cons]
    omega

/-- A retraction which sends edges to edges or equal endpoints does not
increase the distance. -/
theorem dist_le_of_weak_graph_map (G : SimpleGraph V) (B : SimpleGraph K)
    (f : V → K) (hB : B.Connected)
    (hf : ∀ a b, G.Adj a b → f a = f b ∨ B.Adj (f a) (f b))
    {x y : V} (h : G.Reachable x y) : B.dist (f x) (f y) ≤ G.dist x y := by
  obtain ⟨p,hp⟩ := h.exists_walk_length_eq_dist
  have step (a b : V) (e : G.Adj a b) :
      B.dist (f x) (f b) ≤ B.dist (f x) (f a) + 1 := by
    rcases hf a b e with he | he
    · rw [he]
      omega
    · have ht := hB.dist_triangle (u := f x) (v := f a) (w := f b)
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr he] at ht
      exact ht
  simpa [hp] using walk_potential_le (fun a => B.dist (f x) (f a)) step p

/-- Distances between different fibers split as the two gate offsets
and the core distance. Assumptions express only edge separation and the
core embedding, not any formula for ambient distances. -/
theorem dist_eq_add_of_separated_gates (G : SimpleGraph V) (B : SimpleGraph K)
    (g : V → K) (s : B →g G)
    (hG : G.Connected) (hB : B.Connected)
    (cross : ∀ a b, G.Adj a b → g a ≠ g b →
      a = s (g a) ∧ b = s (g b) ∧ B.Adj (g a) (g b))
    {x y : V} (hxy : g x ≠ g y) :
    G.dist x y = G.dist x (s (g x)) + B.dist (g x) (g y) + G.dist (s (g y)) y := by
  classical
  let k := g x
  let d := G.dist x (s k)
  let f := fun z => if g z = k then G.dist x z
    else d + B.dist k (g z) + G.dist (s (g z)) z
  have step (a b : V) (e : G.Adj a b) : f b ≤ f a + 1 := by
    have h1 := SimpleGraph.dist_eq_one_iff_adj.mpr e
    by_cases hab : g a = g b
    · by_cases ha : g a = k
      · have hb : g b = k := hab.symm.trans ha
        simp only [f, ha, hb, if_true]
        have ht := hG.dist_triangle (u := x) (v := a) (w := b)
        omega
      · have hb : g b ≠ k := fun h => ha (hab.trans h)
        simp only [f, ha, hb, if_false]
        rw [← hab]
        have ht := hG.dist_triangle (u := s (g a)) (v := a) (w := b)
        omega
    · obtain ⟨ha,hb,ce⟩ := cross a b e hab
      have oa : G.dist (s (g a)) a = 0 := by rw [← ha]; simp
      have ob : G.dist (s (g b)) b = 0 := by rw [← hb]; simp
      have fa (z : V) (hz : z = s (g z)) (oz : G.dist (s (g z)) z = 0) :
          f z = d + B.dist k (g z) := by
        by_cases h : g z = k
        · simp only [f, h, if_true, SimpleGraph.dist_self, Nat.add_zero]
          rw [hz, h]
        · simp [f,h,oz]
      rw [fa a ha oa, fa b hb ob]
      have ht := hB.dist_triangle (u := k) (v := g a) (w := g b)
      have hc := SimpleGraph.dist_eq_one_iff_adj.mpr ce
      omega
  obtain ⟨p,hp⟩ := hG.exists_walk_length_eq_dist x y
  have lower := walk_potential_le f step p
  have hy : g y ≠ k := hxy.symm
  simp only [f, k, hy, if_false, if_pos rfl, SimpleGraph.dist_self, Nat.zero_add, hp] at lower
  have hcore : G.dist (s (g x)) (s (g y)) ≤ B.dist (g x) (g y) := by
    obtain ⟨q,hq⟩ := hB.exists_walk_length_eq_dist (g x) (g y)
    have hd := SimpleGraph.dist_le (q.map s)
    simpa [hq] using hd
  have hA := hG.dist_triangle (u := x) (v := s (g x)) (w := y)
  have hC := hG.dist_triangle (u := s (g x)) (v := s (g y)) (w := y)
  change G.dist x (s (g x)) + B.dist (g x) (g y) + G.dist (s (g y)) y ≤ _ at lower
  omega

end WOWII180

#print axioms WOWII180.dist_eq_add_of_separated_gates
#print axioms WOWII180.dist_le_of_weak_graph_map
