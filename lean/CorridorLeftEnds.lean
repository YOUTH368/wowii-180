/- SPDX-License-Identifier: MIT -/
import CorridorCoreShell

namespace WOWII180
open SimpleGraph

private theorem offset_first_pair (N : ℕ) (l : ℕ) (h : 2*(l+1) ≤ N) :
    evenInterval (corridorOffset N) l (l+1) = 1 := by
  have h0 : corridorOffset N l = l := min_eq_left (by omega)
  have h1 : corridorOffset N (l+1) = l+1 := min_eq_left (by omega)
  apply evenInterval_pair
  rw [h0,h1]
  omega

/-- Interior-vertex count when the first new root is compared to the
first old interior root (rather than its shifted image). -/
theorem corridor_leftmost_offsets_grow (n d : ℕ) (hd : d ≤ n) :
    evenInterval (corridorOffset (n+2+d+4)) 1 (n+4) =
      evenInterval (corridorOffset (n+2+d)) 1 n + 2 := by
  let N := n+2+d
  change evenInterval (corridorOffset (N+4)) 1 (n+4) =
    evenInterval (corridorOffset N) 1 n + 2
  have hfirst := offset_first_pair (N+4) 1 (by omega)
  have hlast : evenInterval (corridorOffset (N+4)) (n+3) (n+4) = 1 := by
    have ha : corridorOffset (N+4) (n+3) = d+3 := by
      unfold corridorOffset
      rw [min_eq_right (by omega)]
      omega
    have hb : corridorOffset (N+4) (n+3+1) = d+2 := by
      unfold corridorOffset
      rw [min_eq_right (by omega)]
      omega
    change evenInterval (corridorOffset (N+4)) (n+3) (n+3+1) = _
    apply evenInterval_pair
    rw [ha,hb]
    omega
  have hshift : evenInterval (corridorOffset (N+4)) 3 (n+2) =
      evenInterval (corridorOffset N) 1 n := by
    apply evenInterval_shift_two
    intro a _ ha
    rw [corridorOffset_shift_two N a (by omega)]
    omega
  rw [evenInterval_add_first_two _ 1 (n+4) (by omega),hfirst]
  rw [show n+4 = n+2+2 by omega, evenInterval_add_last_two _ 3 (n+2) (by omega)]
  have h3 : n+2+1 = n+3 := by omega
  rw [h3,hlast,hshift]
  omega

variable {V : Type*}

private theorem corridorCoreEvenCount_eq_of_parity [Fintype V] (G : SimpleGraph V)
    (u v : V) (n m : ℕ) (i : Fin (n+1)) (j : Fin (m+1))
    (h : ∀ z : V, (corridor G u v n).dist (.inr i) (.inl z) % 2 =
      (corridor G u v m).dist (.inr j) (.inl z) % 2) :
    corridorCoreEvenCount G u v n i = corridorCoreEvenCount G u v m j := by
  classical
  unfold corridorCoreEvenCount
  congr 1
  ext z
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  rw [h z]

/-- The first interior root of the new path has exactly two more
even-distance vertices than the first interior root of the old path. -/
theorem corridor_even_count_grow_leftmost [Fintype V] (G : SimpleGraph V)
    (u v : V) (n : ℕ) (hG : G.Connected) (hd : G.dist u v ≤ n) :
    corridorEvenCount G u v (n+4) (.inr ⟨0,by omega⟩) =
      corridorEvenCount G u v n (.inr ⟨0,by omega⟩) + 2 := by
  have hc : corridorCoreEvenCount G u v (n+4) ⟨0,by omega⟩ =
      corridorCoreEvenCount G u v n ⟨0,by omega⟩ := by
    apply corridorCoreEvenCount_eq_of_parity
    intro z
    have htt := hG.dist_triangle (u := z) (v := v) (w := u)
    rw [SimpleGraph.dist_comm (u := v) (v := u)] at htt
    rw [SimpleGraph.dist_comm (u := Sum.inr (⟨0,by omega⟩ : Fin (n+4+1))) (v := Sum.inl z),
      SimpleGraph.dist_comm (u := Sum.inr (⟨0,by omega⟩ : Fin (n+1))) (v := Sum.inl z),
      corridor_dist_core_interior G u v z (n+4) hG (by omega),
      corridor_dist_core_interior G u v z n hG (by omega)]
    simp only [min_def,Nat.sub_zero,Nat.add_zero]
    split <;> split <;> omega
  rw [corridor_even_count_split,corridor_even_count_split,hc,
    corridor_interior_even_count_eq_runs G u v (n+4) hG,
    corridor_interior_even_count_eq_runs G u v n hG]
  change _ + (evenInterval (corridorOffset (n+4+2+G.dist u v)) 0 0 +
      evenInterval (corridorOffset (n+4+2+G.dist u v)) 1 (n+4)) =
    _ + (evenInterval (corridorOffset (n+2+G.dist u v)) 0 0 +
      evenInterval (corridorOffset (n+2+G.dist u v)) 1 n) + 2
  have hz (D : ℕ) : evenInterval (corridorOffset D) 0 0 = 1 := by
    have he : Finset.Icc (0 : ℕ) 0 = {0} := by decide
    have hh : corridorOffset D 0 % 2 = 0 := by simp [corridorOffset]
    rw [evenInterval,he,Finset.filter_singleton,if_pos hh,Finset.card_singleton]
  have hN : n+4+2+G.dist u v = n+2+G.dist u v+4 := by omega
  rw [hN,hz,hz,corridor_leftmost_offsets_grow n _ hd]
  omega

/-- The second interior root of the new path has two more even-distance
vertices than the old left terminal. -/
theorem corridor_even_count_grow_left_second [Fintype V] (G : SimpleGraph V)
    (u v : V) (n : ℕ) (hG : G.Connected) (hd : G.dist u v ≤ n) :
    corridorEvenCount G u v (n+4) (.inr ⟨1,by omega⟩) =
      corridorEvenCount G u v n (.inl u) + 2 := by
  classical
  let d := G.dist u v
  let N := n+2+d
  have hc : corridorCoreEvenCount G u v (n+4) ⟨1,by omega⟩ =
      (Finset.univ.filter fun z : V => G.dist u z % 2 = 0).card := by
    unfold corridorCoreEvenCount
    congr 1
    ext z
    simp only [Finset.mem_univ,Finset.mem_filter,true_and]
    have ht := hG.dist_triangle (u := z) (v := v) (w := u)
    rw [SimpleGraph.dist_comm (u := v) (v := u)] at ht
    rw [SimpleGraph.dist_comm (u := Sum.inr (⟨1,by omega⟩ : Fin (n+4+1))) (v := Sum.inl z),
      corridor_dist_core_interior G u v z (n+4) hG (by omega),
      SimpleGraph.dist_comm (u := u) (v := z)]
    simp only [min_def]
    split <;> omega
  have ht : evenInterval (terminalOffset (G.dist u u) d (n+2)) 1 (n+1) =
      evenInterval (corridorOffset N) 1 (n+1) := by
    unfold evenInterval
    congr 1
    ext a
    simp only [Finset.mem_filter,Finset.mem_Icc]
    by_cases ha : a ≤ n+1
    · have heq : terminalOffset (G.dist u u) d (n+2) a = corridorOffset N a := by
        simp only [terminalOffset,corridorOffset,dist_self,Nat.zero_add,N]
        congr 1
        omega
      rw [heq]
    · simp [ha]
  have hshift : evenInterval (corridorOffset (N+4)) 3 (n+3) =
      evenInterval (corridorOffset N) 1 (n+1) := by
    apply evenInterval_shift_two
    intro a _ ha
    rw [corridorOffset_shift_two N a (by omega)]
    omega
  have hR : evenInterval (corridorOffset (N+4)) 1 (n+3) =
      evenInterval (corridorOffset N) 1 (n+1) + 1 := by
    rw [evenInterval_add_first_two _ 1 (n+3) (by omega),hshift,
      offset_first_pair (N+4) 1 (by omega)]
    omega
  rw [corridor_even_count_split,hc,corridor_even_count_core_eq G u v u n hG (by omega),ht,
    corridor_interior_even_count_eq_runs G u v (n+4) hG]
  have hN : n+4+2+G.dist u v = N+4 := by dsimp [N,d]; omega
  change _ + (evenInterval (corridorOffset (n+4+2+G.dist u v)) 0 1 +
      evenInterval (corridorOffset (n+4+2+G.dist u v)) 1 (n+4-1)) = _
  rw [hN,offset_first_pair (N+4) 0 (by omega),show n+4-1=n+3 by omega,hR]
  omega

end WOWII180

#print axioms WOWII180.corridor_even_count_grow_leftmost
#print axioms WOWII180.corridor_even_count_grow_left_second
