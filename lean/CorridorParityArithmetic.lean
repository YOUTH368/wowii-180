/- SPDX-License-Identifier: MIT -/
import TwiceSubdivisionGates

namespace WOWII180

/-- Count even values in a consecutive run beginning at a. -/
def corridorEvenRun (a n : Nat) : Nat :=
  ((List.range n).filter (fun j => (a+j)%2 == 0)).length

theorem corridorEvenRun_add_two (a n : Nat) :
    corridorEvenRun a (n+2) = corridorEvenRun a n + 1 := by
  unfold corridorEvenRun
  rw [show n+2 = (n+1)+1 by omega, List.range_succ, List.range_succ]
  simp only [List.filter_append, List.length_append, List.filter_cons, List.filter_nil,
    beq_iff_eq]
  split <;> split <;> simp_all <;> omega

/-- The two consecutive runs from the nearer endpoint partition the
corridor; this counts both endpoints temporarily. -/
def corridorEndpointCount (a b l : Nat) : Nat :=
  let t := (b + l - a) / 2
  corridorEvenRun a (t+1) + corridorEvenRun b (l-t)

theorem corridorEndpointCount_grow (a b l : Nat) (ha : a ≤ b+l) (hb : b ≤ a+l) :
    corridorEndpointCount a b (l+4) = corridorEndpointCount a b l + 2 := by
  have ht : (b+l-a)/2 ≤ l := by omega
  have h : (b+(l+4)-a)/2 = (b+l-a)/2 + 2 := by omega
  simp only [corridorEndpointCount]
  rw [h]
  have e₁ : (b+l-a)/2 + 2 + 1 = ((b+l-a)/2 + 1) + 2 := by omega
  have e₂ : l + 4 - ((b+l-a)/2 + 2) = (l - (b+l-a)/2) + 2 := by omega
  rw [e₁,e₂,corridorEvenRun_add_two,corridorEvenRun_add_two]
  omega

/-- Numerical shell formula for a cycle: antipode counted once in
even length, all remaining positive distances counted in pairs. -/
def cycleEvenShellFormula (n : Nat) : Nat :=
  if n % 2 = 0 then n/2 else 1 + 2*((n-1)/4)

theorem cycleEvenShellFormula_grow (n : Nat) (hn : 1 ≤ n) :
    cycleEvenShellFormula (n+4) = cycleEvenShellFormula n + 2 := by
  unfold cycleEvenShellFormula
  split <;> split <;> rename_i h₁ h₂ <;> omega

def corridorRootProjection (l i : Nat) : Nat :=
  if i = 1 then 1 else if i = l+3 then l-1 else i-2

def corridorRootDistanceFormula (a b l i : Nat) : Nat :=
  min (i+a) (l-i+b)

/-- The local metric formulas for new corridor roots agree in parity
with those at the projected old coordinates, including endpoints. -/
theorem corridorRootDistanceFormula_grow_parity
    (a b d l i : Nat) (ha : a ≤ b+d) (hb : b ≤ a+d)
    (hl : d+2 ≤ l) (hi : 0 < i) (hi' : i < l+4) :
    Even (corridorRootDistanceFormula a b (l+4) i) ↔
      Even (corridorRootDistanceFormula a b l (corridorRootProjection l i)) := by
  unfold corridorRootProjection corridorRootDistanceFormula
  split
  · rename_i h
    subst i
    rw [min_eq_left (by omega), min_eq_left (by omega)]
  · split
    · rename_i h
      subst i
      rw [min_eq_right (by omega), min_eq_right (by omega)]
      have he : l + 4 - (l + 3) + b = l - (l - 1) + b := by omega
      rw [he]
    · have ea : i+a = i-2+a+2 := by omega
      have eb : l+4-i+b = l-(i-2)+b+2 := by omega
      rw [ea,eb,min_add_add_right]
      simp only [Nat.even_iff]
      omega

end WOWII180

#print axioms WOWII180.corridorEndpointCount_grow
#print axioms WOWII180.cycleEvenShellFormula_grow
#print axioms WOWII180.corridorRootDistanceFormula_grow_parity
