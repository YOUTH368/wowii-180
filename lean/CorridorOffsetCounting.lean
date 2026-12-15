/- SPDX-License-Identifier: MIT -/
import CorridorInteriorMetric

namespace WOWII180

/-- The number of positions in a closed interval with an even value. -/
def evenInterval (f : ℕ → ℕ) (l r : ℕ) : ℕ :=
  ((Finset.Icc l r).filter fun a => f a % 2 = 0).card

/-- Shift every position by two, when corresponding values retain parity. -/
theorem evenInterval_shift_two (f g : ℕ → ℕ) (l r : ℕ)
    (h : ∀ a, l ≤ a → a ≤ r → g (a+2) % 2 = f a % 2) :
    evenInterval g (l+2) (r+2) = evenInterval f l r := by
  unfold evenInterval
  symm
  apply Finset.card_bij (fun a _ => a+2)
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_Icc] at ha ⊢
    obtain ⟨⟨hl,hr⟩,he⟩ := ha
    exact ⟨⟨by omega,by omega⟩,(h a hl hr).trans he⟩
  · intro a _ b _ hab
    omega
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_Icc] at hb
    obtain ⟨⟨hl,hr⟩,he⟩ := hb
    have hb2 : b - 2 + 2 = b := by omega
    refine ⟨b-2, ?_, hb2⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have hh := h (b-2) (by omega) (by omega)
    rw [hb2,he] at hh
    exact ⟨⟨by omega,by omega⟩,hh.symm⟩

/-- Isolate the two extra positions at the start of an interval. -/
theorem evenInterval_add_first_two (f : ℕ → ℕ) (l r : ℕ) (h : l+1 ≤ r) :
    evenInterval f l r = evenInterval f l (l+1) + evenInterval f (l+2) r := by
  let A := (Finset.Icc l (l+1)).filter fun a => f a % 2 = 0
  let B := (Finset.Icc (l+2) r).filter fun a => f a % 2 = 0
  have he : (Finset.Icc l r).filter (fun a => f a % 2 = 0) = A ∪ B := by
    ext a
    simp only [A,B,Finset.mem_filter,Finset.mem_Icc,Finset.mem_union]
    omega
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    simp only [A,B,Finset.mem_filter,Finset.mem_Icc] at ha hb
    omega
  exact (congrArg Finset.card he).trans (Finset.card_union_of_disjoint hd)

theorem evenInterval_pair (f : ℕ → ℕ) (l : ℕ)
    (hf : (f l % 2 = 0 ↔ f (l+1) % 2 ≠ 0)) :
    evenInterval f l (l+1) = 1 := by
  let a := if f l % 2 = 0 then l else l+1
  have he : ((Finset.Icc l (l+1)).filter fun x => f x % 2 = 0) = {a} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    by_cases hp : f l % 2 = 0
    · simp only [a,hp,if_true]
      constructor
      · rintro ⟨⟨hx,hxx⟩,he⟩
        have hx' : x=l ∨ x=l+1 := by omega
        rcases hx' with rfl | rfl
        · rfl
        · exact False.elim (hf.mp hp he)
      · rintro rfl
        exact ⟨⟨by omega,by omega⟩,hp⟩
    · have hq : f (l+1) % 2 = 0 := by
        by_contra h
        exact hp (hf.mpr h)
      simp only [a,hp,if_false]
      constructor
      · rintro ⟨⟨hx,hxx⟩,he⟩
        have hx' : x=l ∨ x=l+1 := by omega
        rcases hx' with rfl | rfl
        · exact False.elim (hp he)
        · rfl
      · rintro rfl
        exact ⟨⟨by omega,by omega⟩,hq⟩
  rw [evenInterval,he,Finset.card_singleton]

def corridorOffset (N a : ℕ) : ℕ := min a (N-a)

theorem corridorOffset_shift_two (N a : ℕ) (ha : a ≤ N) :
    corridorOffset (N+4) (a+2) = corridorOffset N a + 2 := by
  simp only [corridorOffset,min_def]
  split <;> split <;> omega

/-- Each offset run contributes one extra even position, provided its two
new leading offsets are still in the direct-distance part of the cycle. -/
theorem corridor_even_offset_run_grow (N l r : ℕ) (hl : l ≤ r)
    (hr : r ≤ N) (hsmall : 2*(l+1) ≤ N+4) :
    evenInterval (corridorOffset (N+4)) l (r+2) =
      evenInterval (corridorOffset N) l r + 1 := by
  have hfirst : evenInterval (corridorOffset (N+4)) l (l+1) = 1 := by
    have hv0 : corridorOffset (N+4) l = l := min_eq_left (by omega)
    have hv1 : corridorOffset (N+4) (l+1) = l+1 := min_eq_left (by omega)
    apply evenInterval_pair
    rw [hv0,hv1]
    omega
  have ht : evenInterval (corridorOffset (N+4)) (l+2) (r+2) =
      evenInterval (corridorOffset N) l r := by
    apply evenInterval_shift_two
    intro a _ ha
    rw [corridorOffset_shift_two N a (by omega)]
    omega
  rw [evenInterval_add_first_two _ l (r+2) (by omega), hfirst, ht]
  omega

/-- Split the offsets around an old interior root between its two sides,
count the root only on the left, and grow each side by two positions. -/
theorem corridor_even_interior_runs_grow (N left right : ℕ)
    (hN : 1 ≤ N) (hl : left ≤ N) (hr : right ≤ N) :
    evenInterval (corridorOffset (N+4)) 0 (left+2) +
        evenInterval (corridorOffset (N+4)) 1 (right+2) =
      evenInterval (corridorOffset N) 0 left +
        evenInterval (corridorOffset N) 1 right + 2 := by
  rw [corridor_even_offset_run_grow N 0 left (by omega) hl (by omega)]
  by_cases hp : 1 ≤ right
  · rw [corridor_even_offset_run_grow N 1 right hp hr (by omega)]
    omega
  · have hz : right = 0 := by omega
    subst right
    have hI : evenInterval (corridorOffset N) 1 0 = 0 := by
      unfold evenInterval
      have h : Finset.Icc (1 : ℕ) 0 = ∅ := by decide
      rw [h,Finset.filter_empty,Finset.card_empty]
    have hJ : evenInterval (corridorOffset (N+4)) 1 2 = 1 := by
      have h1 : corridorOffset (N+4) 1 = 1 := min_eq_left (by omega)
      have h2 : corridorOffset (N+4) 2 = 2 := min_eq_left (by omega)
      apply evenInterval_pair
      change (corridorOffset (N+4) 1 % 2 = 0 ↔ corridorOffset (N+4) 2 % 2 ≠ 0)
      rw [h1,h2]
      decide
    rw [hI,hJ]

end WOWII180

#print axioms WOWII180.corridor_even_interior_runs_grow
