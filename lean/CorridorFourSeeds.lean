/- SPDX-License-Identifier: MIT -/
import CorridorShortening

namespace WOWII180
open SimpleGraph

variable {V : Type*} [Fintype V]

/-- The first length in the same residue class above the distance
threshold, expressed in the corridor's parameter n = L - 2. -/
def corridorSeed (d n : ℕ) : ℕ := d + (n-d) % 4

theorem corridorSeed_bounds (d n : ℕ) (hd : d ≤ n) :
    d ≤ corridorSeed d n ∧ corridorSeed d n < d+4 ∧
      corridorSeed d n ≤ n ∧ corridorSeed d n % 4 = n % 4 := by
  unfold corridorSeed
  omega

/-- Only the first admissible length in the same residue class is needed
to certify an arbitrarily long corridor. -/
theorem corridor_witnesses_of_residue_seed (G : SimpleGraph V) (u v : V)
    (hG : G.Connected) (huv : u ≠ v) (n : ℕ) (hd : G.dist u v ≤ n)
    (hseed : subdivisionWitnesses (corridor G u v (corridorSeed (G.dist u v) n))) :
    subdivisionWitnesses (corridor G u v n) := by
  let d := G.dist u v
  change d ≤ n at hd
  change subdivisionWitnesses (corridor G u v (corridorSeed d n)) at hseed
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n < d+4
    · have he : corridorSeed d n = n := by unfold corridorSeed; omega
      rwa [he] at hseed
    · have he : corridorSeed d (n-4) = corridorSeed d n := by
        unfold corridorSeed
        omega
      have hshort := ih (n-4) (by omega) (by omega) (by rwa [he])
      have hg := corridor_subdivisionWitnesses_grow_four G u v (n-4) hG huv
        (show G.dist u v ≤ n-4 from by change d ≤ n-4; omega) hshort
      have hn : n-4+4 = n := by omega
      exact Eq.mp (congrArg (fun m => subdivisionWitnesses (corridor G u v m)) hn) hg

/-- With the core and terminals fixed, the four seed lengths d+2 through
d+5 suffice for every corridor that is at least two longer than d. -/
theorem corridor_witnesses_of_four_seeds (G : SimpleGraph V) (u v : V)
    (hG : G.Connected) (huv : u ≠ v)
    (hs : ∀ i : Fin 4, subdivisionWitnesses (corridor G u v (G.dist u v+i.val)))
    (n : ℕ) (hd : G.dist u v ≤ n) :
    subdivisionWitnesses (corridor G u v n) := by
  apply corridor_witnesses_of_residue_seed G u v hG huv n hd
  exact hs ⟨(n-G.dist u v)%4,by omega⟩

/-- If the long corridor were a counterexample, its canonical seed in
the same residue class would also be a counterexample. -/
theorem corridor_failure_descends_to_seed (G : SimpleGraph V) (u v : V)
    (hG : G.Connected) (huv : u ≠ v) (n : ℕ) (hd : G.dist u v ≤ n)
    (hf : ¬ subdivisionWitnesses (corridor G u v n)) :
    ¬ subdivisionWitnesses (corridor G u v (corridorSeed (G.dist u v) n)) :=
  fun hs => hf (corridor_witnesses_of_residue_seed G u v hG huv n hd hs)

/-- Any failure with L at least d+6 descends to a strictly smaller graph
with the same core and terminals. -/
theorem corridor_failure_strictly_descends (G : SimpleGraph V) (u v : V)
    (hG : G.Connected) (huv : u ≠ v) (n : ℕ) (hd : G.dist u v+4 ≤ n)
    (hf : ¬ subdivisionWitnesses (corridor G u v n)) :
    ¬ subdivisionWitnesses (corridor G u v (n-4)) ∧
      Fintype.card (V ⊕ Fin (n-4+1)) < Fintype.card (V ⊕ Fin (n+1)) := by
  constructor
  · intro hs
    have hg := corridor_subdivisionWitnesses_grow_four G u v (n-4) hG huv (by omega) hs
    have he : n-4+4 = n := by omega
    exact hf (Eq.mp (congrArg (fun m => subdivisionWitnesses (corridor G u v m)) he) hg)
  · simp only [Fintype.card_sum,Fintype.card_fin]
    omega

end WOWII180

#print axioms WOWII180.corridor_witnesses_of_four_seeds
#print axioms WOWII180.corridor_failure_strictly_descends
