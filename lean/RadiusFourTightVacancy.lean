/- SPDX-License-Identifier: MIT -/
import RadiusFourTightReachability

namespace WOWII180
open SimpleGraph

variable {V : Type*} [DecidableEq V]

/-- If a single parent is removed, only a tight subset using that parent
can violate the parent lower bound. -/
theorem exchangeParents_erase_parent
    (G : SimpleGraph V) [DecidableRel G.Adj] (U T : Finset V) (p : V) :
    exchangeParents G (U.erase p) T = (exchangeParents G U T).erase p := by
  ext w
  simp only [exchangeParents,Finset.mem_filter,Finset.mem_erase]
  tauto

/-- A matching for all but z that avoids the parent originally owned by
y exists exactly when every tight set containing y also contains z. -/
theorem parent_matching_with_vacancy_iff
    (G : SimpleGraph V) [DecidableRel G.Adj] (U H : Finset V) (y z : V)
    (f : V → V) (inj : Set.InjOn f (H : Set V))
    (edges : ∀ a ∈ H, f a ∈ U ∧ G.Adj (f a) a)
    (onto : exchangeParents G U H = H.image f)
    (hy : y ∈ H) :
    (∃ m : V → V, Set.InjOn m ((H.erase z : Finset V) : Set V) ∧
      ∀ a ∈ H.erase z, m a ∈ U.erase (f y) ∧ G.Adj (m a) a) ↔
    (∀ T ⊆ H, y ∈ T → (exchangeParents G U T).card = T.card → z ∈ T) := by
  constructor
  · rintro ⟨m,hm,he⟩ T hT hyT tight
    by_contra hzt
    have sub : T ⊆ H.erase z := by
      intro a ha
      exact Finset.mem_erase.mpr ⟨fun eq => hzt (eq ▸ ha),hT ha⟩
    have subImage : T.image m ⊆ (exchangeParents G U T).erase (f y) := by
      intro p hp
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hu,e⟩ := he a (sub ha)
      obtain ⟨hne,hpu⟩ := Finset.mem_erase.mp hu
      exact Finset.mem_erase.mpr ⟨hne,Finset.mem_filter.mpr ⟨hpu,a,ha,e⟩⟩
    have hyN : f y ∈ exchangeParents G U T :=
      Finset.mem_filter.mpr ⟨(edges y hy).1,y,hyT,(edges y hy).2⟩
    have hc := Finset.card_le_card subImage
    rw [Finset.card_image_of_injOn (fun _ ha _ hb eq => hm (sub ha) (sub hb) eq),
      Finset.card_erase_of_mem hyN,tight] at hc
    have hp : 0 < T.card := Finset.card_pos.mpr ⟨y,hyT⟩
    omega
  · intro forceZ
    apply parent_matching_of_hall G (H.erase z) (U.erase (f y))
    intro T hTE
    have hT : T ⊆ H := hTE.trans (Finset.erase_subset _ _)
    let N := exchangeParents G U T
    have base : T.card ≤ N.card := by
      have sub : T.image f ⊆ N := by
        intro p hp
        obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
        exact Finset.mem_filter.mpr ⟨(edges a (hT ha)).1,a,ha,(edges a (hT ha)).2⟩
      have b := Finset.card_le_card sub
      rw [Finset.card_image_of_injOn (fun _ ha _ hb eq => inj (hT ha) (hT hb) eq)] at b
      exact b
    change T.card ≤ (exchangeParents G (U.erase (f y)) T).card
    rw [exchangeParents_erase_parent]
    change T.card ≤ (N.erase (f y)).card
    by_cases hp : f y ∈ N
    · rw [Finset.card_erase_of_mem hp]
      by_contra! err
      have tight : N.card = T.card := by omega
      have closed :=
        (tight_iff_closed_under_parent_owners G U H T f inj edges onto hT).mp tight
      obtain ⟨_,a,ha,e⟩ := Finset.mem_filter.mp hp
      exact (Finset.mem_erase.mp (hTE (forceZ T hT (closed a ha y hy e) tight))).1 rfl
    · simpa only [Finset.erase_eq_of_notMem hp] using base

/-- In a smallest tight support for y, the matched parent of y can be
left unused while any prescribed hole is the unmatched hole. -/
theorem smallest_tight_support_movable_vacancy
    (G : SimpleGraph V) [DecidableRel G.Adj] (U S : Finset V) (y : V)
    (hy : y ∈ S)
    (hall : ∀ T ⊆ S, T.card ≤ (exchangeParents G U T).card)
    (tight : (exchangeParents G U S).card = S.card)
    (least : ∀ T ⊆ S, y ∈ T →
      (exchangeParents G U T).card = T.card → S ⊆ T) :
    ∃ p ∈ U, G.Adj p y ∧ ∀ z ∈ S,
      ∃ m : V → V, Set.InjOn m ((S.erase z : Finset V) : Set V) ∧
        ∀ a ∈ S.erase z, m a ∈ U.erase p ∧ G.Adj (m a) a := by
  obtain ⟨f,inj,edges,onto⟩ := exchangeParents_perfect_matching_of_tight G U S hall tight
  refine ⟨f y,(edges y hy).1,(edges y hy).2,?_⟩
  intro z hz
  exact (parent_matching_with_vacancy_iff G U S y z f inj edges onto hy).mpr
    (fun T hT hyT tT => least T hT hyT tT hz)

end WOWII180

#print axioms WOWII180.parent_matching_with_vacancy_iff
#print axioms WOWII180.smallest_tight_support_movable_vacancy
