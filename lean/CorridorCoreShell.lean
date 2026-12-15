/- SPDX-License-Identifier: MIT -/
import CorridorInteriorShell

namespace WOWII180
open SimpleGraph

theorem evenInterval_add_last_two (f : ℕ → ℕ) (l r : ℕ) (h : l ≤ r+1) :
    evenInterval f l (r+2) = evenInterval f l r + evenInterval f (r+1) (r+2) := by
  let A := (Finset.Icc l r).filter fun a => f a % 2 = 0
  let B := (Finset.Icc (r+1) (r+2)).filter fun a => f a % 2 = 0
  have he : (Finset.Icc l (r+2)).filter (fun a => f a % 2 = 0) = A ∪ B := by
    ext a
    simp only [A,B,Finset.mem_filter,Finset.mem_Icc,Finset.mem_union]
    omega
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    simp only [A,B,Finset.mem_filter,Finset.mem_Icc] at ha hb
    omega
  exact (congrArg Finset.card he).trans (Finset.card_union_of_disjoint hd)

theorem evenInterval_linear_grow (A r : ℕ) :
    evenInterval (fun j => A+j) 1 (r+2) =
      evenInterval (fun j => A+j) 1 r + 1 := by
  rw [evenInterval_add_last_two _ _ _ (by omega)]
  congr 1
  apply evenInterval_pair
  omega

def terminalOffset (A B L a : ℕ) : ℕ := min (A+a) (B+(L-a))

/-- Split the terminal-route comparison where the nearer route changes,
reflecting offsets on the right run. -/
theorem terminal_even_split (A B L t : ℕ) (ht : t = (B+L-A)/2)
    (hA : A ≤ B+L) (htL : t < L) :
    evenInterval (terminalOffset A B L) 1 (L-1) =
      evenInterval (fun a => A+a) 1 t + evenInterval (fun a => B+a) 1 (L-t-1) := by
  let f := terminalOffset A B L
  let P := (Finset.Icc 1 t).filter fun a => f a % 2 = 0
  let Q := (Finset.Icc (t+1) (L-1)).filter fun a => f a % 2 = 0
  have hP (a : ℕ) (ha : a ≤ t) : f a = A+a := by
    apply min_eq_left
    omega
  have hQ (a : ℕ) (ha : t < a) (haL : a ≤ L) : f a = B+(L-a) := by
    apply min_eq_right
    omega
  have hP' : P.card = evenInterval (fun a => A+a) 1 t := by
    unfold evenInterval
    congr 1
    ext a
    simp only [P,Finset.mem_filter,Finset.mem_Icc]
    by_cases ha : a ≤ t
    · rw [hP a ha]
    · simp [ha]
  have hQ' : Q.card = evenInterval (fun a => B+a) 1 (L-t-1) := by
    unfold evenInterval
    apply Finset.card_bij (fun a _ => L-a)
    · intro a ha
      simp only [Q,Finset.mem_filter,Finset.mem_Icc] at ha ⊢
      rw [hQ a (by omega) (by omega)] at ha
      exact ⟨⟨by omega,by omega⟩,ha.2⟩
    · intro a ha b hb hab
      simp only [Q,Finset.mem_filter,Finset.mem_Icc] at ha hb
      omega
    · intro b hb
      simp only [Finset.mem_filter,Finset.mem_Icc] at hb
      refine ⟨L-b,?_,by omega⟩
      simp only [Q,Finset.mem_filter,Finset.mem_Icc]
      rw [hQ (L-b) (by omega) (by omega)]
      have he : L-(L-b) = b := by omega
      rw [he]
      exact ⟨⟨by omega,by omega⟩,hb.2⟩
  have he : (Finset.Icc 1 (L-1)).filter (fun a => f a % 2 = 0) = P ∪ Q := by
    ext a
    simp only [P,Q,Finset.mem_filter,Finset.mem_Icc,Finset.mem_union]
    omega
  have hd : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    simp only [P,Q,Finset.mem_filter,Finset.mem_Icc] at ha hb
    omega
  change ((Finset.Icc 1 (L-1)).filter (fun a => f a % 2 = 0)).card = _
  rw [he,Finset.card_union_of_disjoint hd,hP',hQ']

theorem terminal_even_count_grow (A B L : ℕ) (hA : A+2 ≤ B+L)
    (hB : B+2 ≤ A+L) :
    evenInterval (terminalOffset A B (L+4)) 1 (L+4-1) =
      evenInterval (terminalOffset A B L) 1 (L-1) + 2 := by
  let t := (B+L-A)/2
  have ht : t = (B+L-A)/2 := rfl
  have htL : t < L := by omega
  have ht' : t+2 = (B+(L+4)-A)/2 := by omega
  rw [terminal_even_split A B (L+4) (t+2) ht' (by omega) (by omega),
    terminal_even_split A B L t ht (by omega) htL]
  have hr : L+4-(t+2)-1 = L-t-1+2 := by omega
  rw [hr,evenInterval_linear_grow,evenInterval_linear_grow]
  omega

variable {V : Type*}

theorem corridor_even_count_core_eq [Fintype V] (G : SimpleGraph V) (u v x : V)
    (n : ℕ) (hG : G.Connected) (hlen : G.dist u v ≤ n+2) :
    corridorEvenCount G u v n (.inl x) =
      (Finset.univ.filter fun z : V => G.dist x z % 2 = 0).card +
      evenInterval (terminalOffset (G.dist x u) (G.dist x v) (n+2)) 1 (n+1) := by
  classical
  let E (j : Fin (n+1)) := (corridor G u v n).dist (.inl x) (.inr j) % 2 = 0
  let C := Finset.univ.filter fun z : V => G.dist x z % 2 = 0
  let I := Finset.univ.filter E
  let f := terminalOffset (G.dist x u) (G.dist x v) (n+2)
  have hf (j : Fin (n+1)) : E j ↔ f (j.val+1) % 2 = 0 := by
    unfold E f terminalOffset
    rw [corridor_dist_core_interior G u v x n hG hlen]
    have hh : G.dist x u + j.val + 1 = G.dist x u + (j.val+1) := by omega
    have hn : n+2-(j.val+1) = n-j.val+1 := by omega
    rw [hh,hn,Nat.add_assoc (G.dist x v)]
  have hI : I.card = evenInterval f 1 (n+1) := by
    unfold evenInterval
    apply Finset.card_bij (fun j _ => j.val+1)
    · intro j hj
      simp only [I,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Icc] at hj ⊢
      exact ⟨⟨by omega,by omega⟩,(hf j).mp hj⟩
    · intro j _ k _ he
      apply Fin.ext
      omega
    · intro a ha
      simp only [Finset.mem_filter,Finset.mem_Icc] at ha
      let j : Fin (n+1) := ⟨a-1,by omega⟩
      have hj : j.val+1 = a := by dsimp [j]; omega
      refine ⟨j,?_,hj⟩
      simp only [I,Finset.mem_filter,Finset.mem_univ,true_and]
      apply (hf j).mpr
      rw [hj]
      exact ha.2
  have he : (Finset.univ.filter fun z =>
      (corridor G u v n).dist (.inl x) z % 2 = 0) = C.disjSum I := by
    ext z
    cases z with
    | inl y => simp [C,corridor_dist_core_core G u v x y n hG hlen]
    | inr j => simp [I,E]
  unfold corridorEvenCount
  rw [he,Finset.card_disjSum,hI]

/-- Every old core root gains exactly two even-distance vertices when
the original corridor is at least two steps longer than the old route. -/
theorem corridor_even_count_grow_core [Fintype V] (G : SimpleGraph V) (u v x : V)
    (n : ℕ) (hG : G.Connected) (hlen : G.dist u v ≤ n) :
    corridorEvenCount G u v (n+4) (.inl x) =
      corridorEvenCount G u v n (.inl x) + 2 := by
  have huv := hG.dist_triangle (u := x) (v := u) (w := v)
  have hvu := hG.dist_triangle (u := x) (v := v) (w := u)
  rw [SimpleGraph.dist_comm (u := v) (v := u)] at hvu
  rw [corridor_even_count_core_eq G u v x _ hG (by omega),
    corridor_even_count_core_eq G u v x _ hG (by omega)]
  have ht := terminal_even_count_grow (G.dist x u) (G.dist x v) (n+2)
    (by omega) (by omega)
  have hN : n+4+2 = n+2+4 := by omega
  rw [hN]
  change _ + evenInterval (terminalOffset (G.dist x u) (G.dist x v) (n+2+4)) 1 (n+2+4-1) = _
  rw [ht]
  have hn : n+2-1 = n+1 := by omega
  rw [hn]
  omega

end WOWII180

#print axioms WOWII180.corridor_even_count_grow_core
