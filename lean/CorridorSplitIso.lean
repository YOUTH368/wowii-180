/- SPDX-License-Identifier: MIT -/
import CorridorMaxShell

namespace WOWII180
open SimpleGraph

variable {V : Type*}

/-- Place the new subdivision vertices in the first two positions and
shift the old interior two positions to the right. -/
def corridorSplitMap (n : ℕ) :
    ((V ⊕ Fin (n+1)) ⊕ Bool) → (V ⊕ Fin (n+2+1))
  | .inl (.inl x) => .inl x
  | .inl (.inr i) => .inr ⟨i.val+2,by omega⟩
  | .inr false => .inr ⟨0,by omega⟩
  | .inr true => .inr ⟨1,by omega⟩

theorem corridorSplitMap_bijective (n : ℕ) :
    Function.Bijective (corridorSplitMap (V := V) n) := by
  constructor
  · intro a b h
    rcases a with (x | i) | a <;> rcases b with (y | j) | b
    · simpa [corridorSplitMap] using h
    · simp [corridorSplitMap] at h
    · cases b <;> simp [corridorSplitMap] at h
    · simp [corridorSplitMap] at h
    · simp only [corridorSplitMap,Sum.inr.injEq,Sum.inl.injEq] at h ⊢
      apply Fin.ext
      have h' := congrArg Fin.val h
      dsimp at h'
      omega
    · cases b <;> simp [corridorSplitMap] at h
    · cases a <;> simp [corridorSplitMap] at h
    · cases a <;> simp [corridorSplitMap] at h
    · cases a <;> cases b <;> simp [corridorSplitMap] at h ⊢
  · rintro (x | i)
    · exact ⟨.inl (.inl x),rfl⟩
    · by_cases h0 : i.val = 0
      · refine ⟨.inr false,congrArg Sum.inr (Fin.ext ?_)⟩
        exact h0.symm
      by_cases h1 : i.val = 1
      · refine ⟨.inr true,congrArg Sum.inr (Fin.ext ?_)⟩
        exact h1.symm
      · let j : Fin (n+1) := ⟨i.val-2,by omega⟩
        refine ⟨.inl (.inr j),congrArg Sum.inr (Fin.ext ?_)⟩
        change i.val-2+2 = i.val
        omega

/-- Subdividing the first edge twice is literally the same corridor with
two extra interior positions, up to the displayed relabeling. -/
noncomputable def corridorSplitIso (G : SimpleGraph V) (u v : V) (n : ℕ) (huv : u ≠ v) :
    twiceSplit (corridor G u v n) (.inl u) (.inr ⟨0,by omega⟩) ≃g
      corridor G u v (n+2) where
  toEquiv := Equiv.ofBijective _ (corridorSplitMap_bijective n)
  map_rel_iff' := by
    intro a b
    change (corridor G u v (n+2)).Adj (corridorSplitMap n a) (corridorSplitMap n b) ↔
      twiceSplitAdj (corridor G u v n) (.inl u) (.inr ⟨0,by omega⟩) a b
    rcases a with (x | i) | a <;> rcases b with (y | j) | b
    · simp [corridorSplitMap,corridor,twiceSplitAdj]
    · by_cases hx : x = u <;> by_cases hx' : x = v <;>
        simp [corridorSplitMap,corridor,twiceSplitAdj,hx,hx',huv,Ne.symm huv]
    · cases b <;>
        simp [corridorSplitMap,corridor,twiceSplitAdj]
    · by_cases hy : y = u <;> by_cases hy' : y = v <;>
        simp [corridorSplitMap,corridor,twiceSplitAdj,hy,hy',huv,Ne.symm huv]
    · simp [corridorSplitMap,corridor,twiceSplitAdj]
    · cases b <;> simp [corridorSplitMap,corridor,twiceSplitAdj]
    · cases a <;> simp [corridorSplitMap,corridor,twiceSplitAdj]
    · cases a <;> simp [corridorSplitMap,corridor,twiceSplitAdj]
    · cases a <;> cases b <;> simp [corridorSplitMap,corridor,twiceSplitAdj]

end WOWII180

#print axioms WOWII180.corridorSplitIso
