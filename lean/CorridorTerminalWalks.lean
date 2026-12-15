/- SPDX-License-Identifier: MIT -/
import CorridorMetric

namespace WOWII180
open SimpleGraph

variable {V : Type*}

/-- An explicit walk entering the corridor from its first terminal. -/
theorem corridor_walk_from_left (G : SimpleGraph V) (u v : V) (n : ℕ)
    (i : Fin (n+1)) :
    ∃ p : (corridor G u v n).Walk (.inl u) (.inr i), p.length = i.val + 1 := by
  have aux (k : ℕ) (hk : k < n+1) :
      ∃ p : (corridor G u v n).Walk (.inl u) (.inr ⟨k,hk⟩), p.length = k+1 := by
    induction k with
    | zero =>
      have e : (corridor G u v n).Adj (.inl u) (.inr ⟨0,hk⟩) :=
        Or.inl ⟨rfl,rfl⟩
      exact ⟨.cons e .nil,rfl⟩
    | succ k ih =>
      have hk' : k < n+1 := by omega
      obtain ⟨p,hp⟩ := ih hk'
      have e : (corridor G u v n).Adj (.inr ⟨k,hk'⟩) (.inr ⟨k+1,hk⟩) :=
        Or.inl rfl
      exact ⟨p.concat e, by simp [hp]⟩
  exact aux i.val i.isLt

/-- An explicit walk entering the corridor from its last terminal. -/
theorem corridor_walk_from_right (G : SimpleGraph V) (u v : V) (n : ℕ)
    (i : Fin (n+1)) :
    ∃ p : (corridor G u v n).Walk (.inl v) (.inr i), p.length = n - i.val + 1 := by
  have aux (k : ℕ) (hk : k ≤ n) :
      ∃ p : (corridor G u v n).Walk (.inl v) (.inr ⟨n-k,by omega⟩), p.length = k+1 := by
    induction k with
    | zero =>
      have e : (corridor G u v n).Adj (.inl v) (.inr ⟨n-0,by omega⟩) :=
        Or.inr ⟨rfl,Nat.sub_zero n⟩
      exact ⟨.cons e .nil,rfl⟩
    | succ k ih =>
      have hk' : k ≤ n := by omega
      obtain ⟨p,hp⟩ := ih hk'
      have e : (corridor G u v n).Adj (.inr ⟨n-k,by omega⟩) (.inr ⟨n-(k+1),by omega⟩) :=
        Or.inr (by change n - (k+1) + 1 = n-k; omega)
      exact ⟨p.concat e, by simp [hp]⟩
  have hi : i.val ≤ n := by omega
  have eq : (⟨n-(n-i.val),by omega⟩ : Fin (n+1)) = i := by
    apply Fin.ext
    change n - (n - i.val) = i.val
    omega
  obtain ⟨p,hp⟩ := aux (n-i.val) (by omega)
  exact ⟨p.copy rfl (congrArg Sum.inr eq), by simpa only [SimpleGraph.Walk.length_copy] using hp⟩

/-- A core root reaches every interior vertex by the less expensive of
the two terminal routes. When the new corridor is no shorter than the
old terminal distance, these routes give the exact distance. -/
theorem corridor_dist_core_interior (G : SimpleGraph V) (u v x : V) (n : ℕ)
    (hG : G.Connected) (hlen : G.dist u v ≤ n + 2) (i : Fin (n+1)) :
    (corridor G u v n).dist (.inl x) (.inr i) =
      min (G.dist x u + i.val + 1) (G.dist x v + (n-i.val) + 1) := by
  obtain ⟨p,hp⟩ := hG.exists_walk_length_eq_dist x u
  obtain ⟨q,hq⟩ := hG.exists_walk_length_eq_dist x v
  obtain ⟨l,hl⟩ := corridor_walk_from_left G u v n i
  obtain ⟨r,hr⟩ := corridor_walk_from_right G u v n i
  let p' : (corridor G u v n).Walk (.inl x) (.inl u) := p.map (corridorCoreHom G u v n)
  let q' : (corridor G u v n).Walk (.inl x) (.inl v) := q.map (corridorCoreHom G u v n)
  have hleft := SimpleGraph.dist_le (p'.append l)
  have hright := SimpleGraph.dist_le (q'.append r)
  have hpl : p'.length = G.dist x u := by
    change (p.map (corridorCoreHom G u v n)).length = _
    rw [SimpleGraph.Walk.length_map, hp]
  have hql : q'.length = G.dist x v := by
    change (q.map (corridorCoreHom G u v n)).length = _
    rw [SimpleGraph.Walk.length_map, hq]
  simp only [SimpleGraph.Walk.length_append, hpl, hl] at hleft
  simp only [SimpleGraph.Walk.length_append, hql, hr] at hright
  apply Nat.le_antisymm
  · exact le_min (by omega) (by omega)
  · exact corridor_core_potential_le_dist G u v x n hG hlen ⟨p'.append l⟩

end WOWII180

#print axioms WOWII180.corridor_dist_core_interior
