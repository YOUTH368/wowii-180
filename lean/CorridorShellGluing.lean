/- SPDX-License-Identifier: MIT -/
import CorridorParityArithmetic

namespace WOWII180

/-- The two runs around a cycle, with their repeated origin counted once,
give the numerical even-shell formula. -/
theorem corridorEvenRun_zero (n : Nat) :
    corridorEvenRun 0 n = (n+1)/2 := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n ih _ =>
    rw [corridorEvenRun_add_two,ih]
    omega

theorem cyclic_two_run_even_count (n : Nat) (hn : 1 ≤ n) :
    corridorEndpointCount 0 0 n - 1 = cycleEvenShellFormula n := by
  simp only [corridorEndpointCount, Nat.zero_add, Nat.sub_zero, corridorEvenRun_zero,
    cycleEvenShellFormula]
  split <;> omega

/-- Even-shell counts add over a union after correcting for the
intersection, using an arbitrary predicate on vertices. -/
theorem corridor_count_union {V : Type*} [DecidableEq V]
    (A B : Finset V) (p : V → Prop) [DecidablePred p] :
    ((A ∪ B).filter p).card + ((A ∩ B).filter p).card =
      (A.filter p).card + (B.filter p).card := by
  have hu : (A ∪ B).filter p = A.filter p ∪ B.filter p := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_union]
    tauto
  have hi : (A ∩ B).filter p = A.filter p ∩ B.filter p := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_inter]
    tauto
  rw [hu,hi,Finset.card_union_add_card_inter]

/-- Replace the shared reference path by the core: if the core and
overlap shells keep their sizes and the cycle gains two, the union does too. -/
theorem corridor_shell_grow_of_overlap
    {V W : Type*} [DecidableEq V] [DecidableEq W]
    (oldCore oldCycle : Finset V) (newCore newCycle : Finset W)
    (p : V → Prop) (q : W → Prop) [DecidablePred p] [DecidablePred q]
    (core : (newCore.filter q).card = (oldCore.filter p).card)
    (overlap : ((newCore ∩ newCycle).filter q).card =
      ((oldCore ∩ oldCycle).filter p).card)
    (cycle : (newCycle.filter q).card = (oldCycle.filter p).card + 2) :
    ((newCore ∪ newCycle).filter q).card = ((oldCore ∪ oldCycle).filter p).card + 2 := by
  have h₀ := corridor_count_union oldCore oldCycle p
  have h₁ := corridor_count_union newCore newCycle q
  omega

theorem corridorRootProjection_lift_interior (l i : Nat)
    (hi : 0 < i) (hi' : i < l) : corridorRootProjection l (i+2) = i := by
  unfold corridorRootProjection
  split <;> [omega; skip]
  split <;> omega

/-- A root projection preserving the additive gain gives the same
gain in the maximum if every old root has a new representative. -/
theorem corridor_sup_count_grow {A B : Type*} [Fintype A] [Fintype B] [Nonempty A]
    (old : A → Nat) (new : B → Nat) (p : B → A) (hp : Function.Surjective p)
    (h : ∀ b, new b = old (p b) + 2) :
    Finset.univ.sup new = Finset.univ.sup old + 2 := by
  classical
  apply le_antisymm
  · refine Finset.sup_le (fun b _ => ?_)
    rw [h]
    exact Nat.add_le_add_right (Finset.le_sup (Finset.mem_univ (p b))) 2
  · obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ old Finset.univ_nonempty
    obtain ⟨b,rfl⟩ := hp a
    have hb : new b ≤ Finset.univ.sup new := Finset.le_sup (Finset.mem_univ b)
    rw [h] at hb
    exact (Nat.add_le_add_right (Finset.sup_le ha) 2).trans hb

end WOWII180

#print axioms WOWII180.cyclic_two_run_even_count
#print axioms WOWII180.corridor_shell_grow_of_overlap
#print axioms WOWII180.corridor_sup_count_grow
