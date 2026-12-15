/- SPDX-License-Identifier: MIT -/
import CorridorLeftEnds

namespace WOWII180
open SimpleGraph

variable {V : Type*}

/-- Reverse the new path while fixing each core vertex. -/
def corridorReflect (n : ℕ) : (V ⊕ Fin (n+1)) ≃ (V ⊕ Fin (n+1)) :=
  Equiv.sumCongr (Equiv.refl V) Fin.revPerm

private theorem corridor_rev_val (n : ℕ) (i : Fin (n+1)) : i.rev.val = n-i.val := by
  change n+1-(i.val+1) = n-i.val
  omega

theorem corridor_dist_reflect (G : SimpleGraph V) (u v : V) (n : ℕ)
    (hG : G.Connected) (hlen : G.dist u v ≤ n+2)
    (a b : V ⊕ Fin (n+1)) :
    (corridor G v u n).dist (corridorReflect n a) (corridorReflect n b) =
      (corridor G u v n).dist a b := by
  have hs : G.dist v u = G.dist u v := SimpleGraph.dist_comm
  have hl' : G.dist v u ≤ n+2 := by omega
  have hc (x : V) (i : Fin (n+1)) :
      (corridor G v u n).dist (.inl x) (.inr i.rev) =
        (corridor G u v n).dist (.inl x) (.inr i) := by
    rw [corridor_dist_core_interior G v u x n hG hl',
      corridor_dist_core_interior G u v x n hG hlen,corridor_rev_val]
    have hi : i.val ≤ n := by omega
    simp only [min_def]
    split <;> split <;> omega
  cases a with
  | inl x =>
    cases b with
    | inl y =>
      change (corridor G v u n).dist (.inl x) (.inl y) =
        (corridor G u v n).dist (.inl x) (.inl y)
      rw [corridor_dist_core_core G v u x y n hG hl',
        corridor_dist_core_core G u v x y n hG hlen]
    | inr j => exact hc x j
  | inr i =>
    cases b with
    | inl y =>
      change (corridor G v u n).dist (.inr i.rev) (.inl y) =
        (corridor G u v n).dist (.inr i) (.inl y)
      rw [SimpleGraph.dist_comm (v := Sum.inl y), SimpleGraph.dist_comm (v := Sum.inl y)]
      exact hc y i
    | inr j =>
      change (corridor G v u n).dist (.inr i.rev) (.inr j.rev) =
        (corridor G u v n).dist (.inr i) (.inr j)
      rw [corridor_dist_interior_interior G v u n hG,
        corridor_dist_interior_interior G u v n hG,hs]
      simp only [corridor_rev_val]
      have hi : i.val ≤ n := by omega
      have hj : j.val ≤ n := by omega
      have he : n-i.val-(n-j.val)+(n-j.val-(n-i.val)) =
          i.val-j.val+(j.val-i.val) := by omega
      rw [he]

theorem corridor_even_count_reflect [Fintype V] (G : SimpleGraph V) (u v : V)
    (n : ℕ) (hG : G.Connected) (hlen : G.dist u v ≤ n+2)
    (a : V ⊕ Fin (n+1)) :
    corridorEvenCount G v u n (corridorReflect n a) = corridorEvenCount G u v n a := by
  classical
  unfold corridorEvenCount
  symm
  apply Finset.card_bij (fun b _ => corridorReflect n b)
  · intro b hb
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and,
      corridor_dist_reflect G u v n hG hlen] using hb
  · intro b _ c _ h
    exact (corridorReflect n).injective h
  · intro b hb
    obtain ⟨c,rfl⟩ := (corridorReflect n).surjective b
    refine ⟨c,?_,rfl⟩
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and,
      corridor_dist_reflect G u v n hG hlen] using hb

private theorem corridor_even_count_grow_near_left [Fintype V] (G : SimpleGraph V)
    (u v : V) (n : ℕ) (hG : G.Connected) (hd : G.dist u v ≤ n)
    (i : Fin (n+4+1)) (hi : i.val ≤ 1) :
    ∃ a : V ⊕ Fin (n+1), corridorEvenCount G u v (n+4) (.inr i) =
      corridorEvenCount G u v n a + 2 := by
  have h : i.val = 0 ∨ i.val = 1 := by omega
  rcases h with h | h
  · have e : i = ⟨0,by omega⟩ := Fin.ext h
    rw [e]
    exact ⟨.inr ⟨0,by omega⟩, corridor_even_count_grow_leftmost G u v n hG hd⟩
  · have e : i = ⟨1,by omega⟩ := Fin.ext h
    rw [e]
    exact ⟨.inl u,corridor_even_count_grow_left_second G u v n hG hd⟩

/-- Every new root has an old root with even-distance count exactly two less. -/
theorem corridor_match_new_root [Fintype V] (G : SimpleGraph V) (u v : V)
    (n : ℕ) (hG : G.Connected) (hd : G.dist u v ≤ n)
    (b : V ⊕ Fin (n+4+1)) :
    ∃ a : V ⊕ Fin (n+1), corridorEvenCount G u v (n+4) b =
      corridorEvenCount G u v n a + 2 := by
  cases b with
  | inl x => exact ⟨.inl x,corridor_even_count_grow_core G u v x n hG hd⟩
  | inr i =>
    by_cases hl : i.val ≤ 1
    · exact corridor_even_count_grow_near_left G u v n hG hd i hl
    by_cases hm : i.val ≤ n+2
    · let a : Fin (n+1) := ⟨i.val-2,by omega⟩
      have ha : (⟨a.val+2,by omega⟩ : Fin (n+4+1)) = i := by
        apply Fin.ext
        change i.val-2+2 = i.val
        omega
      refine ⟨.inr a,?_⟩
      have h := corridor_even_count_grow_centered G u v n hG (by omega) a
      rw [ha] at h
      exact h
    · have hs : G.dist v u = G.dist u v := SimpleGraph.dist_comm
      have hr : i.rev.val ≤ 1 := by rw [corridor_rev_val]; omega
      obtain ⟨a,ha⟩ := corridor_even_count_grow_near_left G v u n hG (by omega) i.rev hr
      have hnew := corridor_even_count_reflect G u v (n+4) hG (by omega) (.inr i)
      have hold := corridor_even_count_reflect G v u n hG (by omega) a
      change corridorEvenCount G v u (n+4) (.inr i.rev) =
        corridorEvenCount G u v (n+4) (.inr i) at hnew
      exact ⟨corridorReflect n a,hnew.symm.trans (ha.trans (congrArg (·+2) hold.symm))⟩

/-- Every old root also has a new root whose shell is two larger. -/
theorem corridor_lift_old_root [Fintype V] (G : SimpleGraph V) (u v : V)
    (n : ℕ) (hG : G.Connected) (hd : G.dist u v ≤ n)
    (a : V ⊕ Fin (n+1)) :
    ∃ b : V ⊕ Fin (n+4+1), corridorEvenCount G u v (n+4) b =
      corridorEvenCount G u v n a + 2 := by
  cases a with
  | inl x => exact ⟨.inl x,corridor_even_count_grow_core G u v x n hG hd⟩
  | inr i =>
    exact ⟨.inr ⟨i.val+2,by omega⟩,corridor_even_count_grow_centered G u v n hG (by omega) i⟩

noncomputable def corridorMaxEven [Fintype V] (G : SimpleGraph V) (u v : V) (n : ℕ) : ℕ :=
  Finset.univ.sup (corridorEvenCount G u v n)

/-- Extending a sufficiently long two-terminal corridor by four
increases the maximum even-distance count exactly by two. -/
theorem corridor_max_even_grow [Fintype V] (G : SimpleGraph V) (u v : V)
    (n : ℕ) (hG : G.Connected) (hd : G.dist u v ≤ n) :
    corridorMaxEven G u v (n+4) = corridorMaxEven G u v n + 2 := by
  unfold corridorMaxEven
  apply Nat.le_antisymm
  · apply Finset.sup_le
    intro b _
    obtain ⟨a,ha⟩ := corridor_match_new_root G u v n hG hd b
    rw [ha]
    exact Nat.add_le_add_right (Finset.le_sup (f := corridorEvenCount G u v n)
      (Finset.mem_univ a)) 2
  · have hn : (Finset.univ : Finset (V ⊕ Fin (n+1))).Nonempty :=
      ⟨.inl u,Finset.mem_univ _⟩
    obtain ⟨a,_,ha⟩ := Finset.exists_mem_eq_sup Finset.univ hn (corridorEvenCount G u v n)
    obtain ⟨b,hb⟩ := corridor_lift_old_root G u v n hG hd a
    have hle := Finset.le_sup (f := corridorEvenCount G u v (n+4)) (Finset.mem_univ b)
    omega

end WOWII180

#print axioms WOWII180.corridor_max_even_grow
