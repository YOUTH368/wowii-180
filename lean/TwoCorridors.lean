/- SPDX-License-Identifier: MIT -/
import CorridorFourSeeds

namespace WOWII180
open SimpleGraph

variable {V : Type*}

/-- A corridor appended to a connected core is connected at every length. -/
theorem corridor_connected (G : SimpleGraph V) (u v : V) (n : ℕ)
    (hG : G.Connected) : (corridor G u v n).Connected := by
  let H := corridor G u v n
  have reach (a : V ⊕ Fin (n+1)) : H.Reachable (.inl u) a := by
    cases a with
    | inl x =>
      obtain ⟨p⟩ := hG u x
      exact ⟨p.map (corridorCoreHom G u v n)⟩
    | inr i =>
      obtain ⟨p,_⟩ := corridor_walk_from_left G u v n i
      exact ⟨p⟩
  have : Nonempty (V ⊕ Fin (n+1)) := ⟨.inl u⟩
  exact SimpleGraph.Connected.mk (fun a b => (reach a).symm.trans (reach b))

/-- Append two corridors whose terminals are all in the original core. -/
def twoCorridors (G : SimpleGraph V) (u v s t : V) (n m : ℕ) :
    SimpleGraph ((V ⊕ Fin (n+1)) ⊕ Fin (m+1)) :=
  corridor (corridor G u v n) (.inl s) (.inl t) m

/-- Exchange two disjoint families of interior labels while fixing the core. -/
def corridorExchange (n m : ℕ) :
    ((V ⊕ Fin (n+1)) ⊕ Fin (m+1)) ≃ ((V ⊕ Fin (m+1)) ⊕ Fin (n+1)) where
  toFun
    | .inl (.inl x) => .inl (.inl x)
    | .inl (.inr i) => .inr i
    | .inr j => .inl (.inr j)
  invFun
    | .inl (.inl x) => .inl (.inl x)
    | .inl (.inr j) => .inr j
    | .inr i => .inl (.inr i)
  left_inv := by rintro ((x | i) | j) <;> rfl
  right_inv := by rintro ((x | j) | i) <;> rfl

/-- The order in which the two corridors are appended does not change
the graph, up to the exchange of their interior labels. -/
def twoCorridorsExchangeIso (G : SimpleGraph V) (u v s t : V) (n m : ℕ) :
    twoCorridors G u v s t n m ≃g twoCorridors G s t u v m n where
  toEquiv := corridorExchange n m
  map_rel_iff' := by
    intro a b
    rcases a with (x | i) | j <;> rcases b with (y | k) | l <;>
      simp [twoCorridors,corridorExchange,corridor]

/-- When neither new corridor provides a shortcut between its terminals,
all distances amongst original core vertices remain unchanged, even
when the two corridors share some or all terminals. -/
theorem twoCorridors_dist_core (G : SimpleGraph V) (u v s t x y : V)
    (n m : ℕ) (hG : G.Connected)
    (hn : G.dist u v ≤ n+2) (hm : G.dist s t ≤ m+2) :
    (twoCorridors G u v s t n m).dist (.inl (.inl x)) (.inl (.inl y)) = G.dist x y := by
  have hC := corridor_connected G u v n hG
  have hs : (corridor G u v n).dist (.inl s) (.inl t) ≤ m+2 := by
    rw [corridor_dist_core_core G u v s t n hG hn]
    exact hm
  unfold twoCorridors
  rw [corridor_dist_core_core (corridor G u v n) (.inl s) (.inl t) (.inl x) (.inl y) m hC hs,
    corridor_dist_core_core G u v x y n hG hn]

/-- Keeping the first corridor fixed, the second can be grown from its
residue seed measured in the original core. -/
theorem twoCorridors_witnesses_of_second_seed [Fintype V]
    (G : SimpleGraph V) (u v s t : V) (n m : ℕ) (hG : G.Connected)
    (hst : s ≠ t) (hn : G.dist u v ≤ n+2) (hm : G.dist s t ≤ m)
    (hseed : subdivisionWitnesses
      (twoCorridors G u v s t n (corridorSeed (G.dist s t) m))) :
    subdivisionWitnesses (twoCorridors G u v s t n m) := by
  let H := corridor G u v n
  have hC : H.Connected := corridor_connected G u v n hG
  have he : H.dist (.inl s) (.inl t) = G.dist s t :=
    corridor_dist_core_core G u v s t n hG hn
  have hseed' : subdivisionWitnesses
      (corridor H (.inl s) (.inl t) (corridorSeed (H.dist (.inl s) (.inl t)) m)) := by
    exact Eq.mpr (congrArg (fun d =>
      subdivisionWitnesses (corridor H (.inl s) (.inl t) (corridorSeed d m))) he) hseed
  exact corridor_witnesses_of_residue_seed H (.inl s) (.inl t) hC
    (fun e => hst (Sum.inl.inj e)) m (he.symm ▸ hm) hseed'

end WOWII180

#print axioms WOWII180.twoCorridorsExchangeIso
#print axioms WOWII180.twoCorridors_dist_core
#print axioms WOWII180.twoCorridors_witnesses_of_second_seed
