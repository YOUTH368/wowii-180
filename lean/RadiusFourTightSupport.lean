/- SPDX-License-Identifier: MIT -/
import RadiusFourUnanchoredGuard

namespace WOWII180
open SimpleGraph

variable {V : Type*} [DecidableEq V]

theorem exchangeParents_union_exact
    (G : SimpleGraph V) [DecidableRel G.Adj] (U A B : Finset V) :
    exchangeParents G U (A ∪ B) = exchangeParents G U A ∪ exchangeParents G U B := by
  ext p
  constructor
  · intro hp
    obtain ⟨hu,z,hz,e⟩ := Finset.mem_filter.mp hp
    rcases Finset.mem_union.mp hz with hz | hz
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu,z,hz,e⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu,z,hz,e⟩)
  · intro hp
    rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨hu,z,hz,e⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hu,z,Finset.mem_union_left _ hz,e⟩
    · obtain ⟨hu,z,hz,e⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hu,z,Finset.mem_union_right _ hz,e⟩

omit [DecidableEq V] in
theorem exchangeParents_monotone_in_holes
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    Monotone (exchangeParents G U) := by
  intro A B h p hp
  obtain ⟨hu,z,hz,e⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hu,z,h hz,e⟩

/-- Tight sets within one Hall-feasible set are closed under union and
intersection. No independence of a union of unrelated exchanges is used. -/
theorem exchangeParents_tight_inter_union
    (G : SimpleGraph V) [DecidableRel G.Adj] (U H A B : Finset V)
    (hall : ∀ K ⊆ H, K.card ≤ (exchangeParents G U K).card)
    (hA : A ⊆ H) (hB : B ⊆ H)
    (tA : (exchangeParents G U A).card = A.card)
    (tB : (exchangeParents G U B).card = B.card) :
    (exchangeParents G U (A ∩ B)).card = (A ∩ B).card ∧
    (exchangeParents G U (A ∪ B)).card = (A ∪ B).card := by
  have subI : A ∩ B ⊆ H := fun _ hx => hA (Finset.mem_inter.mp hx).1
  have subU : A ∪ B ⊆ H := Finset.union_subset hA hB
  have loI := hall _ subI
  have loU := hall _ subU
  let N := exchangeParents G U
  have sub : N (A ∩ B) ⊆ N A ∩ N B := by
    intro p hp
    exact Finset.mem_inter.mpr
      ⟨exchangeParents_monotone_in_holes G U Finset.inter_subset_left hp,
       exchangeParents_monotone_in_holes G U Finset.inter_subset_right hp⟩
  have hi := Finset.card_le_card sub
  have h1 := Finset.card_union_add_card_inter A B
  have h2 := Finset.card_union_add_card_inter (N A) (N B)
  have hu : N (A ∪ B) = N A ∪ N B := exchangeParents_union_exact G U A B
  have tsum : (N (A ∪ B)).card + (N A ∩ N B).card = A.card + B.card := by
    rw [hu,h2]
    exact congrArg₂ (· + ·) tA tB
  change (N (A ∩ B)).card = _ ∧ (N (A ∪ B)).card = _
  change (A ∩ B).card ≤ (N (A ∩ B)).card at loI
  change (A ∪ B).card ≤ (N (A ∪ B)).card at loU
  omega

/-- Within each fixed tight exchange H, a designated hole has a
canonical smallest tight support, contained in every tight subset
of H that contains it. -/
theorem exchangeParents_exists_smallest_tight
    (G : SimpleGraph V) [DecidableRel G.Adj] (U H : Finset V) (y : V)
    (hy : y ∈ H)
    (hall : ∀ K ⊆ H, K.card ≤ (exchangeParents G U K).card)
    (tight : (exchangeParents G U H).card = H.card) :
    ∃ S ⊆ H, y ∈ S ∧ (exchangeParents G U S).card = S.card ∧
      ∀ T ⊆ H, y ∈ T → (exchangeParents G U T).card = T.card → S ⊆ T := by
  classical
  let Good (S : Finset V) :=
    S ⊆ H ∧ y ∈ S ∧ (exchangeParents G U S).card = S.card
  have ex : ∃ n : ℕ, ∃ S : Finset V, Good S ∧ S.card = n :=
    ⟨H.card,H,⟨fun _ h => h,hy,tight⟩,rfl⟩
  obtain ⟨S,hS,hs⟩ := Nat.find_spec ex
  refine ⟨S,hS.1,hS.2.1,hS.2.2,?_⟩
  intro T hT hyT tT
  have hST : Good (S ∩ T) := ⟨fun _ h => hS.1 (Finset.mem_inter.mp h).1,
    Finset.mem_inter.mpr ⟨hS.2.1,hyT⟩,
    (exchangeParents_tight_inter_union G U H S T hall hS.1 hT hS.2.2 tT).1⟩
  have lo : S.card ≤ (S ∩ T).card := hs.symm ▸ Nat.find_min' ex ⟨_,hST,rfl⟩
  have he : S ∩ T = S := Finset.eq_of_subset_of_card_le Finset.inter_subset_left lo
  exact he ▸ Finset.inter_subset_right

/-- At maximum I every failed marked-edge exchange has a smaller,
canonical tight support for the selected neighbor inside that exchange. -/
theorem radius4_tight_edge_support_of_maximum
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (r : V) (hr : ∀ v, G.dist r v ≤ 4) (I H : Finset V) (x y : V)
    (hI : G.IsIndepSet (I : Set V))
    (maximum : ∀ J : Finset V, G.IsIndepSet (J : Set V) → J.card ≤ I.card)
    (hH : H ⊆ radius4Unanchored G r I) (iH : G.IsIndepSet (H : Set V))
    (hy : y ∈ H) (edge : G.Adj x y) :
    let U := radius4U G r I
    (exchangeParents G U H).card ≤ H.card →
    (∀ p ∈ exchangeParents G U H, ¬ G.Adj p x) →
    ∃ S ⊆ H, y ∈ S ∧ G.Adj x y ∧ (exchangeParents G U S).card = S.card ∧
      (∀ p ∈ exchangeParents G U S, ¬ G.Adj p x) ∧
      ∀ T ⊆ H, y ∈ T → (exchangeParents G U T).card = T.card → S ⊆ T := by
  intro U nonexp avoids
  have hall : ∀ K ⊆ H, K.card ≤ (exchangeParents G U K).card := by
    intro K hK
    exact radius4_unanchored_parent_hall_of_maximum G hG r hr I K hI maximum
      (hK.trans hH) (fun _ ha _ hb hn e => iH (hK ha) (hK hb) hn e)
  obtain ⟨S,hS,hyS,tS,minS⟩ := exchangeParents_exists_smallest_tight G U H y hy hall
    (Nat.le_antisymm nonexp (hall H (fun _ h => h)))
  exact ⟨S,hS,hyS,edge,tS,
    fun p hp => avoids p (exchangeParents_monotone_in_holes G U hS hp),minS⟩

end WOWII180

#print axioms WOWII180.exchangeParents_exists_smallest_tight
#print axioms WOWII180.radius4_tight_edge_support_of_maximum
