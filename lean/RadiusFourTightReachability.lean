/- SPDX-License-Identifier: MIT -/
import RadiusFourTightSupport

namespace WOWII180
open SimpleGraph

variable {V : Type*} [DecidableEq V]

/-- In a perfect parent matching, tight subsets are exactly the subsets
closed under taking owners of their neighboring parents. -/
theorem tight_iff_closed_under_parent_owners
    (G : SimpleGraph V) [DecidableRel G.Adj] (U S T : Finset V)
    (f : V → V) (inj : Set.InjOn f (S : Set V))
    (matchEdge : ∀ z ∈ S, f z ∈ U ∧ G.Adj (f z) z)
    (onto : exchangeParents G U S = S.image f) (hT : T ⊆ S) :
    (exchangeParents G U T).card = T.card ↔
      ∀ a ∈ T, ∀ b ∈ S, G.Adj (f b) a → b ∈ T := by
  let N := exchangeParents G U
  have incl : T.image f ⊆ N T := by
    intro p hp
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hu,e⟩ := matchEdge a (hT ha)
    exact Finset.mem_filter.mpr ⟨hu,a,ha,e⟩
  have cardImage : (T.image f).card = T.card :=
    Finset.card_image_of_injOn (fun _ ha _ hb eq => inj (hT ha) (hT hb) eq)
  constructor
  · intro tight a ha b hb e
    have eq : T.image f = N T := Finset.eq_of_subset_of_card_le incl (by rw [tight,cardImage])
    have hm : f b ∈ N T := Finset.mem_filter.mpr ⟨(matchEdge b hb).1,a,ha,e⟩
    obtain ⟨z,hz,hf⟩ := Finset.mem_image.mp (eq.symm ▸ hm)
    exact inj (hT hz) hb hf ▸ hz
  · intro closed
    have rev : N T ⊆ T.image f := by
      intro p hp
      have hs : p ∈ exchangeParents G U S := exchangeParents_monotone_in_holes G U hT hp
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp (onto ▸ hs)
      obtain ⟨_,a,ha,e⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_image_of_mem _ (closed a ha b hb e)
    change (N T).card = T.card
    rw [← Finset.Subset.antisymm incl rev,cardImage]

/-- The unique smallest tight support is reachability from the
designated hole in the directed matching-dependency relation. -/
theorem smallest_tight_support_iff_reachable
    (G : SimpleGraph V) [DecidableRel G.Adj] (U H S : Finset V) (y : V)
    (f : V → V) (inj : Set.InjOn f (H : Set V))
    (matchEdge : ∀ z ∈ H, f z ∈ U ∧ G.Adj (f z) z)
    (onto : exchangeParents G U H = H.image f)
    (hS : S ⊆ H) (hy : y ∈ S)
    (tight : (exchangeParents G U S).card = S.card)
    (least : ∀ T ⊆ H, y ∈ T →
      (exchangeParents G U T).card = T.card → S ⊆ T) (z : V) :
    z ∈ S ↔ Relation.ReflTransGen (fun a b => b ∈ H ∧ G.Adj (f b) a) y z := by
  classical
  let R : V → V → Prop := fun a b => b ∈ H ∧ G.Adj (f b) a
  let T := H.filter (Relation.ReflTransGen R y)
  have hT : T ⊆ H := Finset.filter_subset _ _
  have hyT : y ∈ T := Finset.mem_filter.mpr ⟨hS hy,Relation.ReflTransGen.refl⟩
  have ht : (exchangeParents G U T).card = T.card :=
    (tight_iff_closed_under_parent_owners G U H T f inj matchEdge onto hT).mpr
      (fun a ha b hb e => Finset.mem_filter.mpr
        ⟨hb,(Finset.mem_filter.mp ha).2.tail ⟨hb,e⟩⟩)
  have closed := (tight_iff_closed_under_parent_owners G U H S f inj matchEdge onto hS).mp tight
  constructor
  · intro hz
    exact (Finset.mem_filter.mp (least T hT hyT ht hz)).2
  · intro hz
    change Relation.ReflTransGen R y z at hz
    induction hz with
    | refl => exact hy
    | tail _ e ih => exact closed _ ih _ e.1 e.2

/-- A tight Hall-feasible exchange has a matching onto all its parents. -/
theorem exchangeParents_perfect_matching_of_tight
    (G : SimpleGraph V) [DecidableRel G.Adj] (U H : Finset V)
    (hall : ∀ K ⊆ H, K.card ≤ (exchangeParents G U K).card)
    (tight : (exchangeParents G U H).card = H.card) :
    ∃ f : V → V, Set.InjOn f (H : Set V) ∧
      (∀ z ∈ H, f z ∈ U ∧ G.Adj (f z) z) ∧
      exchangeParents G U H = H.image f := by
  obtain ⟨f,inj,edges⟩ := parent_matching_of_hall G H U hall
  refine ⟨f,inj,edges,(Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
  · intro p hp
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hu,e⟩ := edges a ha
    exact Finset.mem_filter.mpr ⟨hu,a,ha,e⟩
  · rw [tight,Finset.card_image_of_injOn inj]

end WOWII180

#print axioms WOWII180.exchangeParents_perfect_matching_of_tight

#print axioms WOWII180.tight_iff_closed_under_parent_owners
#print axioms WOWII180.smallest_tight_support_iff_reachable
