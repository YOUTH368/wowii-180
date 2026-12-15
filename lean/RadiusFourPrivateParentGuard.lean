/- SPDX-License-Identifier: MIT -/
import RadiusFourGuardedNormalization

namespace WOWII180
open SimpleGraph

variable {V : Type*} [DecidableEq V]

/-- Any independent set containing a vertex with sufficiently many
exclusive parents expands, even when the rest has some deficiency. -/
theorem independent_parent_expansion_of_private_surplus
    (G : SimpleGraph V) [DecidableRel G.Adj] (W U T P : Finset V) (y : V) (d : Nat)
    (hT : T ⊆ W) (hi : G.IsIndepSet (T : Set V)) (hy : y ∈ T)
    (bound : ∀ A ⊆ W, G.IsIndepSet (A : Set V) →
      A.card ≤ (exchangeParents G U A).card + d)
    (privateP : ∀ p ∈ P, p ∈ U ∧ G.Adj p y ∧
      ∀ x ∈ W, x ≠ y → ¬ G.Adj p x)
    (large : d + 2 ≤ P.card) :
    T.card < (exchangeParents G U T).card := by
  classical
  let A := T.erase y
  let N := exchangeParents G U
  have ha : A ⊆ T := Finset.erase_subset _ _
  have hAW := ha.trans hT
  have ia : G.IsIndepSet (A : Set V) :=
    fun _ hx _ hz hne e => hi (ha hx) (ha hz) hne e
  have hd : Disjoint P (N A) := Finset.disjoint_left.mpr (by
    intro p hp hpa
    obtain ⟨_,x,hx,e⟩ := Finset.mem_filter.mp hpa
    exact (privateP p hp).2.2 x (hAW hx) (Finset.mem_erase.mp hx).1 e)
  have hsub : P ∪ N A ⊆ N T := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨hu,e,_⟩ := privateP p hp
      exact Finset.mem_filter.mpr ⟨hu,y,hy,e⟩
    · obtain ⟨hu,x,hx,e⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hu,x,ha hx,e⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd] at hc
  have he : A.card = T.card - 1 := Finset.card_erase_of_mem hy
  have hBT : A.card ≤ (N A).card + d := bound A hAW ia
  have ht : 0 < T.card := Finset.card_pos.mpr ⟨y,hy⟩
  change T.card < (N T).card
  omega

variable [Fintype V] [Nontrivial V]

/-- An unsupported edge at a marked hole is also harmless when its
other end has a private-parent surplus, since that end cannot enter a
nonexpanding exchange. -/
theorem conjecture180_witnesses_of_private_parent_guard
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I Bad : Finset V) (d : Nat)
    (hI : G.IsIndepSet (I : Set V)) (hW : (radius4W G r I).Nonempty)
    (hBad : ∀ x ∈ Bad, ∀ y ∈ I, G.dist r y = 4 → ¬ G.Adj x y) :
    let W := radius4W G r I
    let U := radius4U G r I
    (∀ A ⊆ W, G.IsIndepSet (A : Set V) →
      A.card ≤ (exchangeParents G U A).card + d) →
    (∀ x ∈ Bad, x ∈ W → ∀ y ∈ W, G.Adj x y →
      (∃ p ∈ U, G.Adj p x ∧ G.Adj p y) ∨
      (∃ P : Finset V, d + 2 ≤ P.card ∧
        ∀ p ∈ P, p ∈ U ∧ G.Adj p y ∧ ∀ z ∈ W, z ≠ y → ¬ G.Adj p z)) →
    (∀ x ∈ W, x ∉ Bad →
      ∃ p ∈ U, G.Adj p x ∧ ∀ w ∈ W, G.Adj x w → G.Adj p w) →
    RadiusFourWitnesses G r I := by
  classical
  intro W U bound guard repl
  refine conjecture180_witnesses_of_guarded_anchored_replacement G hG r hr I Bad
    hI hW hBad ?_ repl
  intro H hh hi small x hx hw he
  obtain ⟨y,hy,e⟩ := he
  rcases guard x hx hw y (hh hy) e with ⟨p,hp,ex,ey⟩ | ⟨P,hp,hpriv⟩
  · exact ⟨p,hp,ex,y,hy,ey⟩
  · exact False.elim ((not_lt_of_ge small)
      (independent_parent_expansion_of_private_surplus G W U H P y d hh hi hy bound hpriv hp))

end WOWII180

#print axioms WOWII180.independent_parent_expansion_of_private_surplus
#print axioms WOWII180.conjecture180_witnesses_of_private_parent_guard
