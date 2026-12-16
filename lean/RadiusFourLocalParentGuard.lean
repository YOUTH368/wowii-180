/- SPDX-License-Identifier: MIT -/
import RadiusFourPrivateParentGuard

namespace WOWII180
open SimpleGraph

variable {V : Type*} [DecidableEq V]

/-- Vertices that could accompany y in an independent exchange which
does not spend a hard parent of x. -/
noncomputable def radius4GuardRemainder (G : SimpleGraph V) (W U : Finset V)
    (x y : V) : Finset V := by
  classical
  exact W.filter fun z => z ≠ y ∧ ¬ G.Adj y z ∧
    ∀ p ∈ U, G.Adj p x → ¬ G.Adj p z

theorem mem_radius4GuardRemainder (G : SimpleGraph V) (W U : Finset V)
    (x y z : V) : z ∈ radius4GuardRemainder G W U x y ↔
      z ∈ W ∧ z ≠ y ∧ ¬ G.Adj y z ∧ ∀ p ∈ U, G.Adj p x → ¬ G.Adj p z := by
  classical
  simp only [radius4GuardRemainder,Finset.mem_filter]

/-- A local deficiency bound suffices, and reserve parents need be
exclusive only relative to possible companions in the exchange. -/
theorem independent_parent_expansion_of_local_reserve
    (G : SimpleGraph V) [DecidableRel G.Adj] (U T Q P : Finset V) (y : V) (d : ℕ)
    (hy : y ∈ T) (hi : G.IsIndepSet (T : Set V)) (rest : T.erase y ⊆ Q)
    (bound : ∀ A ⊆ Q, G.IsIndepSet (A : Set V) →
      A.card ≤ (exchangeParents G U A).card + d)
    (reserve : ∀ p ∈ P, p ∈ U ∧ G.Adj p y ∧ ∀ z ∈ Q, ¬ G.Adj p z)
    (large : d+2 ≤ P.card) :
    T.card < (exchangeParents G U T).card := by
  classical
  let A := T.erase y
  let N := exchangeParents G U
  have ha : A ⊆ T := Finset.erase_subset _ _
  have ia : G.IsIndepSet (A : Set V) :=
    fun _ hx _ hz hne e => hi (ha hx) (ha hz) hne e
  have hd : Disjoint P (N A) := Finset.disjoint_left.mpr (by
    intro p hp hpa
    obtain ⟨_,x,hx,e⟩ := Finset.mem_filter.mp hpa
    exact (reserve p hp).2.2 x (rest hx) e)
  have hsub : P ∪ N A ⊆ N T := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact Finset.mem_filter.mpr ⟨(reserve p hp).1,y,hy,(reserve p hp).2.1⟩
    · obtain ⟨hu,x,hx,e⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hu,x,ha hx,e⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd] at hc
  have he : A.card = T.card - 1 := Finset.card_erase_of_mem hy
  have hBT : A.card ≤ (N A).card + d := bound A rest ia
  have ht : 0 < T.card := Finset.card_pos.mpr ⟨y,hy⟩
  change T.card < (N T).card
  omega

variable [Fintype V] [Nontrivial V]

/-- For an unsupported edge from a marked hole x, only possible
companions of y that avoid all parents of x need be controlled.
This is an original-instance condition, prior to normalization. -/
theorem conjecture180_witnesses_of_local_parent_guard
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I Bad : Finset V)
    (hI : G.IsIndepSet (I : Set V)) (hW : (radius4W G r I).Nonempty)
    (hBad : ∀ x ∈ Bad, ∀ y ∈ I, G.dist r y = 4 → ¬ G.Adj x y) :
    let W := radius4W G r I
    let U := radius4U G r I
    (∀ x ∈ Bad, x ∈ W → ∀ y ∈ W, G.Adj x y →
      (∃ p ∈ U, G.Adj p x ∧ G.Adj p y) ∨
      (∃ (d : ℕ) (P : Finset V),
        let Q := radius4GuardRemainder G W U x y
        (∀ A ⊆ Q, G.IsIndepSet (A : Set V) →
          A.card ≤ (exchangeParents G U A).card + d) ∧
        d+2 ≤ P.card ∧
        ∀ p ∈ P, p ∈ U ∧ G.Adj p y ∧ ∀ z ∈ Q, ¬ G.Adj p z)) →
    (∀ x ∈ W, x ∉ Bad →
      ∃ p ∈ U, G.Adj p x ∧ ∀ w ∈ W, G.Adj x w → G.Adj p w) →
    RadiusFourWitnesses G r I := by
  classical
  intro W U guard repl
  refine conjecture180_witnesses_of_guarded_anchored_replacement G hG r hr I Bad
    hI hW hBad ?_ repl
  intro H hH hi small x hx hw ex
  by_contra! hnone
  obtain ⟨y,hy,ey⟩ := ex
  rcases guard x hx hw y (hH hy) ey with ⟨p,hp,ex,ey'⟩ | ⟨d,P,bd,large,exclusive⟩
  · exact hnone p hp ex y hy ey'
  · have rest : H.erase y ⊆ radius4GuardRemainder G W U x y := by
      intro z hz
      obtain ⟨hne,hz⟩ := Finset.mem_erase.mp hz
      refine (mem_radius4GuardRemainder G W U x y z).mpr ⟨hH hz,hne,hi hy hz hne.symm,?_⟩
      intro p hp ep ez
      exact hnone p hp ep z hz ez
    exact (not_lt_of_ge small)
      (independent_parent_expansion_of_local_reserve G U H _ P y d hy hi rest bd exclusive large)

end WOWII180

#print axioms WOWII180.conjecture180_witnesses_of_local_parent_guard
