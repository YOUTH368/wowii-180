/- SPDX-License-Identifier: MIT -/
import CorridorOffsetCounting

namespace WOWII180
open SimpleGraph

variable {V : Type*}

/-- Count only the even-distance vertices on the added path interior. -/
noncomputable def corridorInteriorEvenCount (G : SimpleGraph V) (u v : V) (n : ℕ)
    (i : Fin (n+1)) : ℕ := by
  classical
  exact (Finset.univ.filter fun j : Fin (n+1) =>
    (corridor G u v n).dist (.inr i) (.inr j) % 2 = 0).card

/-- Partition actual interior vertices into two offset intervals,
including the root in the left interval only. -/
theorem corridor_interior_even_count_eq_runs (G : SimpleGraph V) (u v : V) (n : ℕ)
    (hG : G.Connected) (i : Fin (n+1)) :
    corridorInteriorEvenCount G u v n i =
      evenInterval (corridorOffset (n+2+G.dist u v)) 0 i.val +
      evenInterval (corridorOffset (n+2+G.dist u v)) 1 (n-i.val) := by
  classical
  let f := corridorOffset (n+2+G.dist u v)
  let E (j : Fin (n+1)) := (corridor G u v n).dist (.inr i) (.inr j) % 2 = 0
  let A := Finset.univ.filter fun j : Fin (n+1) => j.val ≤ i.val ∧ E j
  let B := Finset.univ.filter fun j : Fin (n+1) => i.val < j.val ∧ E j
  have leform (j : Fin (n+1)) (h : j.val ≤ i.val) :
      E j ↔ f (i.val-j.val) % 2 = 0 := by
    unfold E f
    rw [corridor_dist_interior_interior G u v n hG i j, Nat.sub_eq_zero_of_le h, Nat.add_zero]
    rfl
  have ltform (j : Fin (n+1)) (h : i.val < j.val) :
      E j ↔ f (j.val-i.val) % 2 = 0 := by
    unfold E f
    rw [corridor_dist_interior_interior G u v n hG i j,
      Nat.sub_eq_zero_of_le (Nat.le_of_lt h), Nat.zero_add]
    rfl
  have hA : A.card = evenInterval f 0 i.val := by
    unfold evenInterval
    apply Finset.card_bij (fun j _ => i.val-j.val)
    · intro j hj
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc] at hj ⊢
      exact ⟨⟨by omega,by omega⟩,(leform j hj.1).mp hj.2⟩
    · intro j hj k hk he
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hj hk
      apply Fin.ext
      omega
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_Icc] at ha
      have hi : i.val ≤ n := by omega
      let j : Fin (n+1) := ⟨i.val-a,by omega⟩
      have hj : j.val ≤ i.val := by dsimp [j]; omega
      have he : i.val-j.val = a := by dsimp [j]; omega
      refine ⟨j, ?_, he⟩
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hj,(leform j hj).mpr (he.symm ▸ ha.2)⟩
  have hB : B.card = evenInterval f 1 (n-i.val) := by
    unfold evenInterval
    apply Finset.card_bij (fun j _ => j.val-i.val)
    · intro j hj
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc] at hj ⊢
      have hi : j.val ≤ n := by omega
      exact ⟨⟨by omega,by omega⟩,(ltform j hj.1).mp hj.2⟩
    · intro j hj k hk he
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hj hk
      apply Fin.ext
      omega
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_Icc] at ha
      have hi : i.val ≤ n := by omega
      let j : Fin (n+1) := ⟨i.val+a,by omega⟩
      have hj : i.val < j.val := by dsimp [j]; omega
      have he : j.val-i.val = a := by dsimp [j]; omega
      refine ⟨j, ?_, he⟩
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hj,(ltform j hj).mpr (he.symm ▸ ha.2)⟩
  have he : Finset.univ.filter E = A ∪ B := by
    ext j
    simp only [A,B,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union]
    omega
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro j ha hb
    simp only [A,B,Finset.mem_filter,Finset.mem_univ,true_and] at ha hb
    omega
  change (Finset.univ.filter E).card = _
  rw [he,Finset.card_union_of_disjoint hd,hA,hB]

/-- Extending the corridor by four and shifting an old interior root two
steps increases its actual interior even-distance count by exactly two. -/
theorem corridor_interior_even_count_grow (G : SimpleGraph V) (u v : V) (n : ℕ)
    (hG : G.Connected) (i : Fin (n+1)) :
    corridorInteriorEvenCount G u v (n+4) ⟨i.val+2,by omega⟩ =
      corridorInteriorEvenCount G u v n i + 2 := by
  rw [corridor_interior_even_count_eq_runs G u v (n+4) hG,
    corridor_interior_even_count_eq_runs G u v n hG]
  change evenInterval (corridorOffset (n+4+2+G.dist u v)) 0 (i.val+2) +
    evenInterval (corridorOffset (n+4+2+G.dist u v)) 1 (n+4-(i.val+2)) = _
  have hN : n+4+2+G.dist u v = n+2+G.dist u v+4 := by omega
  have hR : n+4-(i.val+2) = n-i.val+2 := by omega
  rw [hN,hR]
  exact corridor_even_interior_runs_grow (n+2+G.dist u v) i.val (n-i.val)
    (by omega) (by omega) (by omega)

/-- Count even-distance vertices in the entire expanded graph. -/
noncomputable def corridorEvenCount [Fintype V] (G : SimpleGraph V) (u v : V) (n : ℕ)
    (s : V ⊕ Fin (n+1)) : ℕ := by
  classical
  exact (Finset.univ.filter fun z =>
    (corridor G u v n).dist s z % 2 = 0).card

noncomputable def corridorCoreEvenCount [Fintype V] (G : SimpleGraph V) (u v : V) (n : ℕ)
    (i : Fin (n+1)) : ℕ := by
  classical
  exact (Finset.univ.filter fun z : V =>
    (corridor G u v n).dist (.inr i) (.inl z) % 2 = 0).card

theorem corridor_even_count_split [Fintype V] (G : SimpleGraph V) (u v : V) (n : ℕ)
    (i : Fin (n+1)) :
    corridorEvenCount G u v n (.inr i) =
      corridorCoreEvenCount G u v n i + corridorInteriorEvenCount G u v n i := by
  classical
  let E (z : V ⊕ Fin (n+1)) := (corridor G u v n).dist (.inr i) z % 2 = 0
  have he : Finset.univ.filter E =
      (Finset.univ.filter fun z => E (.inl z)).disjSum
        (Finset.univ.filter fun z => E (.inr z)) := by
    ext z
    cases z <;> simp
  change (Finset.univ.filter E).card = _
  rw [he, Finset.card_disjSum]
  rfl

/-- For a corridor at least as long as the old terminal distance, moving
an old interior root two positions into the four-step extension grows
its full even-distance shell by exactly two vertices. -/
theorem corridor_even_count_grow_centered [Fintype V] (G : SimpleGraph V) (u v : V) (n : ℕ)
    (hG : G.Connected) (hlen : G.dist u v ≤ n+2) (i : Fin (n+1)) :
    corridorEvenCount G u v (n+4) (.inr ⟨i.val+2,by omega⟩) =
      corridorEvenCount G u v n (.inr i) + 2 := by
  classical
  let k : Fin (n+4+1) := ⟨i.val+2,by omega⟩
  have hk : k.val = i.val+2 := rfl
  have hnew : G.dist u v ≤ n+4+2 := by omega
  have hc : corridorCoreEvenCount G u v (n+4) k = corridorCoreEvenCount G u v n i := by
    unfold corridorCoreEvenCount
    congr 1
    ext z
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    rw [SimpleGraph.dist_comm (u := Sum.inr k), SimpleGraph.dist_comm (u := Sum.inr i),
      corridor_dist_core_interior G u v z _ hG hnew,
      corridor_dist_core_interior G u v z _ hG hlen,hk]
    simp only [min_def]
    split <;> split <;> omega
  change corridorEvenCount G u v (n+4) (.inr k) = _
  rw [corridor_even_count_split, corridor_even_count_split G u v n i, hc]
  have hg : corridorInteriorEvenCount G u v (n+4) k =
      corridorInteriorEvenCount G u v n i + 2 := corridor_interior_even_count_grow G u v n hG i
  rw [hg]
  omega

end WOWII180

#print axioms WOWII180.corridor_interior_even_count_grow

#print axioms WOWII180.corridor_even_count_grow_centered
