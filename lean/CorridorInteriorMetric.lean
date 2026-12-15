/- SPDX-License-Identifier: MIT -/
import CorridorTerminalWalks

namespace WOWII180
open SimpleGraph

variable {V : Type*}

theorem corridor_walk_forward (G : SimpleGraph V) (u v : V) (n : ℕ)
    (i j : Fin (n+1)) (hij : i.val ≤ j.val) :
    ∃ p : (corridor G u v n).Walk (.inr i) (.inr j), p.length = j.val-i.val := by
  have aux (k : ℕ) (hk : k < n+1) (hi : i.val ≤ k) :
      ∃ p : (corridor G u v n).Walk (.inr i) (.inr ⟨k,hk⟩), p.length = k-i.val := by
    induction k with
    | zero =>
      have e : i = ⟨0,hk⟩ := Fin.ext (by change i.val = 0; omega)
      exact ⟨SimpleGraph.Walk.nil.copy rfl (congrArg Sum.inr e), by simp only [Walk.length_copy, Walk.length_nil]; omega⟩
    | succ k ih =>
      by_cases he : i.val = k+1
      · have e : i = ⟨k+1,hk⟩ := Fin.ext he
        exact ⟨SimpleGraph.Walk.nil.copy rfl (congrArg Sum.inr e), by simp only [Walk.length_copy, Walk.length_nil]; omega⟩
      · have hk' : k < n+1 := by omega
        obtain ⟨p,hp⟩ := ih hk' (by omega)
        have e : (corridor G u v n).Adj (.inr ⟨k,hk'⟩) (.inr ⟨k+1,hk⟩) :=
          Or.inl rfl
        refine ⟨p.concat e, ?_⟩
        simp only [Walk.length_concat, hp]
        omega
  exact aux j.val j.isLt hij

/-- Distance candidate for a root in the interior of the added path. -/
noncomputable def corridorInteriorPotential (G : SimpleGraph V) (u v : V) (n : ℕ)
    (i : Fin (n+1)) : (V ⊕ Fin (n+1)) → ℕ
  | .inl z => min (G.dist z u + i.val + 1) (G.dist z v + (n-i.val) + 1)
  | .inr j =>
    let a := (i.val-j.val)+(j.val-i.val)
    min a (n+2+G.dist u v-a)

theorem corridor_interior_potential_step (G : SimpleGraph V) (u v : V) (n : ℕ)
    (i : Fin (n+1)) (hG : G.Connected)
    {a b : V ⊕ Fin (n+1)} (e : (corridor G u v n).Adj a b) :
    corridorInteriorPotential G u v n i b ≤ corridorInteriorPotential G u v n i a + 1 := by
  have hi : i.val ≤ n := by omega
  have hzero (j : Fin (n+1)) (hj : j.val=0) :
      corridorInteriorPotential G u v n i (.inr j) ≤
        corridorInteriorPotential G u v n i (.inl u) + 1 ∧
      corridorInteriorPotential G u v n i (.inl u) ≤
        corridorInteriorPotential G u v n i (.inr j) + 1 := by
    simp only [corridorInteriorPotential, hj, Nat.sub_zero, Nat.zero_sub, Nat.add_zero,
      SimpleGraph.dist_self, Nat.zero_add, min_def]
    split <;> split <;> omega
  have hlast (j : Fin (n+1)) (hj : j.val=n) :
      corridorInteriorPotential G u v n i (.inr j) ≤
        corridorInteriorPotential G u v n i (.inl v) + 1 ∧
      corridorInteriorPotential G u v n i (.inl v) ≤
        corridorInteriorPotential G u v n i (.inr j) + 1 := by
    simp only [corridorInteriorPotential, hj, SimpleGraph.dist_self, Nat.zero_add, min_def]
    rw [SimpleGraph.dist_comm (u := v) (v := u)]
    split <;> split <;> omega
  cases a with
  | inl x =>
    cases b with
    | inl y =>
      change G.Adj x y at e
      have h1 := SimpleGraph.dist_eq_one_iff_adj.mpr e.symm
      have hu := hG.dist_triangle (u := y) (v := x) (w := u)
      have hv := hG.dist_triangle (u := y) (v := x) (w := v)
      simp only [corridorInteriorPotential, min_def]
      split <;> split <;> omega
    | inr j =>
      change (x = u ∧ j.val=0) ∨ (x=v ∧ j.val=n) at e
      rcases e with ⟨rfl,hj⟩ | ⟨rfl,hj⟩
      · exact (hzero j hj).1
      · exact (hlast j hj).1
  | inr j =>
    cases b with
    | inl y =>
      change (y = u ∧ j.val=0) ∨ (y=v ∧ j.val=n) at e
      rcases e with ⟨rfl,hj⟩ | ⟨rfl,hj⟩
      · exact (hzero j hj).2
      · exact (hlast j hj).2
    | inr k =>
      change j.val+1=k.val ∨ k.val+1=j.val at e
      simp only [corridorInteriorPotential, min_def]
      split <;> split <;> (rcases e with he | he) <;> omega

/-- The metric between two corridor interiors is the metric on the cycle
formed by the new path and a shortest old terminal route. -/
theorem corridor_dist_interior_interior (G : SimpleGraph V) (u v : V) (n : ℕ)
    (hG : G.Connected) (i j : Fin (n+1)) :
    (corridor G u v n).dist (.inr i) (.inr j) =
      min ((i.val-j.val)+(j.val-i.val)) (n+2+G.dist u v-((i.val-j.val)+(j.val-i.val))) := by
  wlog hij : i.val ≤ j.val generalizing i j
  · rw [SimpleGraph.dist_comm]
    simpa only [Nat.add_comm (i.val-j.val) (j.val-i.val)] using this j i (by omega)
  obtain ⟨p,hp⟩ := corridor_walk_forward G u v n i j hij
  obtain ⟨pmin,hpmin⟩ := (show (corridor G u v n).Reachable (.inr i) (.inr j) from ⟨p⟩).exists_walk_length_eq_dist
  have hlow := walk_potential_le (corridorInteriorPotential G u v n i)
    (fun _ _ e => corridor_interior_potential_step G u v n i hG e) pmin
  have hz : corridorInteriorPotential G u v n i (.inr i) = 0 := by
    simp [corridorInteriorPotential]
  rw [hz, Nat.zero_add, hpmin] at hlow
  refine Nat.le_antisymm (le_min ?_ ?_) hlow
  · have h := SimpleGraph.dist_le p
    omega
  · obtain ⟨l,hl⟩ := corridor_walk_from_left G u v n i
    obtain ⟨r,hr⟩ := corridor_walk_from_right G u v n j
    obtain ⟨q,hq⟩ := hG.exists_walk_length_eq_dist u v
    let q' : (corridor G u v n).Walk (.inl u) (.inl v) := q.map (corridorCoreHom G u v n)
    have hq' : q'.length = G.dist u v := by
      change (q.map (corridorCoreHom G u v n)).length = _
      rw [Walk.length_map, hq]
    have h := SimpleGraph.dist_le ((l.reverse.append q').append r)
    have hw : ((l.reverse.append q').append r).length =
        (i.val+1) + G.dist u v + (n-j.val+1) := by
      rw [Walk.length_append, Walk.length_append, Walk.length_reverse, hl, hq', hr]
    rw [hw] at h
    have hj : j.val ≤ n := by omega
    omega

end WOWII180

#print axioms WOWII180.corridor_dist_interior_interior
