/- SPDX-License-Identifier: MIT -/
import RadiusFourLocalParentGuard

namespace WOWII180
open SimpleGraph

variable {V : Type*} [DecidableEq V]

theorem exchangeParents_insert_card
    (G : SimpleGraph V) [DecidableRel G.Adj] (U A : Finset V) (y : V) :
    (exchangeParents G U (insert y A)).card =
      (exchangeParents G U {y}).card +
      (exchangeParents G (U \ exchangeParents G U {y}) A).card := by
  let P := exchangeParents G U {y}
  let R := exchangeParents G (U \ P) A
  have h : exchangeParents G U (insert y A) = P ∪ R := by
    ext p
    constructor
    · intro hp
      obtain ⟨hu,z,hz,e⟩ := Finset.mem_filter.mp hp
      by_cases hP : p ∈ P
      · exact Finset.mem_union_left _ hP
      · have hza : z ∈ A := by
          rcases Finset.mem_insert.mp hz with rfl | hza
          · exact False.elim (hP (Finset.mem_filter.mpr ⟨hu,z,by simp,e⟩))
          · exact hza
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hu,hP⟩,z,hza,e⟩)
    · intro hp
      rcases Finset.mem_union.mp hp with hp | hp
      · obtain ⟨hu,z,hz,e⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨hu,z,Finset.mem_insert.mpr
          (Or.inl (Finset.mem_singleton.mp hz)),e⟩
      · obtain ⟨hu,z,hz,e⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu).1,z,
          Finset.mem_insert_of_mem hz,e⟩
  have hd : Disjoint P R := Finset.disjoint_left.mpr (by
    intro p hp hr
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hr).1).2 hp)
  rw [h,Finset.card_union_of_disjoint hd]

/-- The guarded-exchange condition is exactly a local Hall budget on
potential companions, after removing the parents already counted at y. -/
theorem exchange_parent_guard_iff_local_deficiency
    (G : SimpleGraph V) [DecidableRel G.Adj] (W U Bad : Finset V) :
    (∀ H ⊆ W, G.IsIndepSet (H : Set V) →
      (exchangeParents G U H).card ≤ H.card →
      ∀ x ∈ Bad, x ∈ W → (∃ y ∈ H, G.Adj x y) →
        ∃ p ∈ U, G.Adj p x ∧ ∃ z ∈ H, G.Adj p z) ↔
    (∀ x ∈ Bad, x ∈ W → ∀ y ∈ W, G.Adj x y →
      (¬ ∃ p ∈ U, G.Adj p x ∧ G.Adj p y) →
      ∀ A ⊆ radius4GuardRemainder G W U x y, G.IsIndepSet (A : Set V) →
        let P := exchangeParents G U {y}
        A.card + 2 ≤ P.card + (exchangeParents G (U \ P) A).card) := by
  constructor
  · intro guard x hx hw y hy e unsupported A hA iA
    let H := insert y A
    have hyA : y ∉ A := fun h => ((mem_radius4GuardRemainder G W U x y y).mp (hA h)).2.1 rfl
    have hHW : H ⊆ W := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hy
      · exact ((mem_radius4GuardRemainder G W U x y z).mp (hA hz)).1
    have iH : G.IsIndepSet (H : Set V) := by
      intro u hu v hv hn ev
      rcases Finset.mem_insert.mp (show u ∈ H from hu) with rfl | hu
      · rcases Finset.mem_insert.mp (show v ∈ H from hv) with rfl | hv
        · exact hn rfl
        · exact ((mem_radius4GuardRemainder G W U x u v).mp (hA hv)).2.2.1 ev
      · rcases Finset.mem_insert.mp (show v ∈ H from hv) with hvy | hvA
        · exact ((mem_radius4GuardRemainder G W U x y u).mp (hA hu)).2.2.1 (hvy ▸ ev.symm)
        · exact iA hu hvA hn ev
    have hc : H.card = A.card + 1 := Finset.card_insert_of_notMem hyA
    have hn := exchangeParents_insert_card G U A y
    change (exchangeParents G U H).card = _ at hn
    by_contra! small
    obtain ⟨p,hp,ep,z,hz,ez⟩ :=
      guard H hHW iH (by omega) x hx hw ⟨y,Finset.mem_insert_self _ _,e⟩
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact unsupported ⟨p,hp,ep,ez⟩
    · exact ((mem_radius4GuardRemainder G W U x y z).mp (hA hz)).2.2.2 p hp ep ez
  · intro guard H hH iH small x hx hw ex
    by_contra! none
    obtain ⟨y,hy,e⟩ := ex
    have uns : ¬ ∃ p ∈ U, G.Adj p x ∧ G.Adj p y := by
      rintro ⟨p,hp,ep,ey⟩
      exact none p hp ep y hy ey
    let A := H.erase y
    have sub : A ⊆ H := Finset.erase_subset _ _
    have hA : A ⊆ radius4GuardRemainder G W U x y := by
      intro z hz
      obtain ⟨hne,hz⟩ := Finset.mem_erase.mp hz
      exact (mem_radius4GuardRemainder G W U x y z).mpr
        ⟨hH hz,hne,iH hy hz hne.symm,fun p hp ep => none p hp ep z hz⟩
    have bd := guard x hx hw y (hH hy) e uns A hA
      (fun _ hu _ hv hne ev => iH (sub hu) (sub hv) hne ev)
    have he : insert y A = H := Finset.insert_erase hy
    have hc : H.card = A.card + 1 := by
      rw [← he,Finset.card_insert_of_notMem (Finset.notMem_erase _ _)]
    have hn := exchangeParents_insert_card G U A y
    rw [he] at hn
    dsimp only at bd
    omega

variable [Fintype V] [Nontrivial V]

theorem conjecture180_witnesses_of_local_deficiency_guard
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I Bad : Finset V)
    (hI : G.IsIndepSet (I : Set V)) (hW : (radius4W G r I).Nonempty)
    (hBad : ∀ x ∈ Bad, ∀ y ∈ I, G.dist r y = 4 → ¬ G.Adj x y) :
    let W := radius4W G r I
    let U := radius4U G r I
    (∀ x ∈ Bad, x ∈ W → ∀ y ∈ W, G.Adj x y →
      (¬ ∃ p ∈ U, G.Adj p x ∧ G.Adj p y) →
      ∀ A ⊆ radius4GuardRemainder G W U x y, G.IsIndepSet (A : Set V) →
        let P := exchangeParents G U {y}
        A.card + 2 ≤ P.card + (exchangeParents G (U \ P) A).card) →
    (∀ x ∈ W, x ∉ Bad →
      ∃ p ∈ U, G.Adj p x ∧ ∀ w ∈ W, G.Adj x w → G.Adj p w) →
    RadiusFourWitnesses G r I := by
  intro W U guard repl
  exact conjecture180_witnesses_of_guarded_anchored_replacement G hG r hr I Bad
    hI hW hBad ((exchange_parent_guard_iff_local_deficiency G W U Bad).mpr guard) repl

end WOWII180

#print axioms WOWII180.exchange_parent_guard_iff_local_deficiency
#print axioms WOWII180.conjecture180_witnesses_of_local_deficiency_guard
