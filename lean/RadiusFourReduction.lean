/-
SPDX-License-Identifier: MIT
Exchange minimization and two-cover repairs for fourth-layer hard holes.
-/
import RadiusFour

namespace WOWII180
open SimpleGraph

variable {V : Type*}

/-- Among independent sets with at least the original size and retaining
the original pins, choose one with the fewest hard holes. A hole that
misses the fourth layer of the chosen independent set cannot have just one
hard parent: the singleton exchange would strictly decrease the count. -/
theorem radius4_exists_singleton_reduced [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4)
    (I : Finset V) (hI : G.IsIndepSet (I : Set V)) :
    ∃ K : Finset V, G.IsIndepSet (K : Set V) ∧ I.card ≤ K.card ∧
      I.filter (fun v => Even (G.dist r v)) ⊆ K.filter (fun v => Even (G.dist r v)) ∧
      ∀ s ∈ radius4W G r K,
        (∃ v ∈ K, G.dist r v = 4 ∧ G.Adj s v) ∨
        ∃ u ∈ radius4U G r K, ∃ v ∈ radius4U G r K,
          u ≠ v ∧ G.Adj u s ∧ G.Adj v s := by
  classical
  let pins := fun x : Finset V => x.filter (fun v => Even (G.dist r v))
  let Good := fun x : Finset V =>
    G.IsIndepSet (x : Set V) ∧ I.card ≤ x.card ∧ pins I ⊆ pins x
  have ex : ∃ n : ℕ, ∃ K : Finset V, Good K ∧ (radius4W G r K).card = n :=
    ⟨_, I, ⟨hI, le_rfl, fun _ h => h⟩, rfl⟩
  obtain ⟨K, hK, hmin⟩ := Nat.find_spec ex
  refine ⟨K, hK.1, hK.2.1, hK.2.2, ?_⟩
  intro s hs
  by_cases hanchor : ∃ v ∈ K, G.dist r v = 4 ∧ G.Adj s v
  · exact Or.inl hanchor
  right
  by_contra hn
  obtain ⟨_, _, u, hu, e⟩ := radius4W_has_parent G hG r K hK.1 s hs
  obtain ⟨his, hc, hpin, hW⟩ := radius4_exchange_hard_hole G hG r hr K hK.1 s u hs hu
    (fun v hv es => by by_contra! he; exact hn ⟨v,hv,u,hu,he,es,e⟩)
    (fun v hv hd es => hanchor ⟨v,hv,hd,es⟩)
  let L := insert s (K.erase u)
  have gL : Good L := ⟨his, hK.2.1.trans (le_of_eq hc.symm), hK.2.2.trans hpin⟩
  have hle : Nat.find ex ≤ (radius4W G r L).card :=
    Nat.find_min' ex ⟨L,gL,rfl⟩
  have hsub : radius4W G r L ⊆ radius4W G r K :=
    fun {v} hv => ((hW v).mp hv).1
  have hs' : s ∉ radius4W G r L := fun h => ((hW s).mp h).2 e
  have hlt : (radius4W G r L).card < (radius4W G r K).card := by
    apply Finset.card_lt_card
    exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun he => hs' (he ▸ hs)⟩
  omega

/-- Two disjoint parent covers of an independent dominating set of hard
holes suffice. Retain the smaller cover and omit the larger cover's
predecessor demands, now handled by the selected fourth-layer holes. -/
theorem conjecture180_witnesses_of_dist_le_four_of_two_parent_covers
    [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I X A B : Finset V)
    (hI : G.IsIndepSet (I : Set V))
    (hX : X ⊆ radius4W G r I) (hXn : X.Nonempty) (hiX : G.IsIndepSet (X : Set V))
    (hW : ∀ w ∈ radius4W G r I, w ∈ X ∨ ∃ x ∈ X, G.Adj x w)
    (hA : A ⊆ radius4U G r I) (hB : B ⊆ radius4U G r I) (hd : Disjoint A B)
    (ha : ∀ x ∈ X, ∃ p ∈ A, G.Adj p x) (hb : ∀ x ∈ X, ∃ p ∈ B, G.Adj p x)
    (huseA : ∀ p ∈ A, ∃ x ∈ X, G.Adj x p)
    (huseB : ∀ p ∈ B, ∃ x ∈ X, G.Adj x p) :
    ∃ (B : Finset V) (T : SimpleGraph V) (_ : DecidableRel T.Adj),
      I.filter (fun v => Even (G.dist r v)) ⊆ B ∧
      (G.induce (B : Set V)).IsBipartite ∧ T ≤ G ∧ T.IsTree ∧
      1 + I.card + (Finset.univ.filter (fun v => Even (G.dist r v))).card ≤
        (Finset.univ.filter (fun v => T.degree v = 1)).card + B.card := by
  classical
  have work (P O : Finset V) (hp : P ⊆ radius4U G r I) (ho : O ⊆ radius4U G r I)
      (hdis : Disjoint P O) (hle : P.card ≤ O.card)
      (hconn : ∀ x ∈ X, ∃ p ∈ P, G.Adj p x)
      (hdom : ∀ p ∈ O, ∃ x ∈ X, G.Adj x p) :
      ∃ (B : Finset V) (T : SimpleGraph V) (_ : DecidableRel T.Adj),
        I.filter (fun v => Even (G.dist r v)) ⊆ B ∧
        (G.induce (B : Set V)).IsBipartite ∧ T ≤ G ∧ T.IsTree ∧
        1 + I.card + (Finset.univ.filter (fun v => Even (G.dist r v))).card ≤
          (Finset.univ.filter (fun v => T.degree v = 1)).card + B.card := by
    have hP' : P ⊆ radius4U G r I \ O := fun {v} hv =>
      Finset.mem_sdiff.mpr ⟨hp hv, fun he => Finset.disjoint_left.mp hdis hv he⟩
    apply conjecture180_witnesses_of_dist_le_four_of_repair G hG r hr I O P X X hI
    · exact ho
    · exact hP'
    · exact hdom
    · obtain ⟨x,hx⟩ := hXn
      obtain ⟨p,hh,_⟩ := hconn x hx
      exact ⟨p,hP' hh⟩
    · intro x
      obtain ⟨p,hp,e⟩ := hconn x.1 x.2
      exact ⟨x,Reachable.rfl,p,Finset.mem_union_right _ hp,e⟩
    · intro w hw
      rcases hW w hw with h | ⟨x,hx,e⟩
      · exact Or.inl h
      · exact Or.inr ⟨x,Finset.mem_union_right _ hx,e⟩
    · exact hX
    · exact hiX
    · exact hXn
    · omega
  rcases le_total A.card B.card with h | h
  · exact work A B hA hB hd h ha huseB
  · exact work B A hB hA hd.symm h hb huseA

/-- Original WOWII #180 for a maximizing root satisfying the two-cover criterion. -/
theorem conjecture180_of_max_even_root_dist_le_four_of_two_parent_covers [Fintype V] [Nontrivial V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4)
    (I X A B : Finset V)
    (hI : G.IsIndepSet (I : Set V)) (hcard : I.card = G.indepNum)
    (hX : X ⊆ radius4W G r I) (hXn : X.Nonempty) (hiX : G.IsIndepSet (X : Set V))
    (hW : ∀ w ∈ radius4W G r I, w ∈ X ∨ ∃ x ∈ X, G.Adj x w)
    (hA : A ⊆ radius4U G r I) (hB : B ⊆ radius4U G r I) (hd : Disjoint A B)
    (ha : ∀ x ∈ X, ∃ p ∈ A, G.Adj p x) (hb : ∀ x ∈ X, ∃ p ∈ B, G.Adj p x)
    (huseA : ∀ p ∈ A, ∃ x ∈ X, G.Adj x p)
    (huseB : ∀ p ∈ B, ∃ x ∈ X, G.Adj x p)
    (hmax : ∀ x : V, (Finset.univ.filter (fun v => Even (G.dist x v))).card ≤
      (Finset.univ.filter (fun v => Even (G.dist r v))).card) :
    let sizes := Finset.univ.image
      (fun x : V => (Finset.univ.filter (fun v => Even (G.dist x v))).card)
    ∃ (B : Finset V) (T : SimpleGraph V) (_ : DecidableRel T.Adj),
      (G.induce (B : Set V)).IsBipartite ∧ T ≤ G ∧ T.IsTree ∧
      1 + G.indepNum + sizes.max' (by simp [sizes]) ≤
        (Finset.univ.filter (fun v => T.degree v = 1)).card + B.card := by
  classical
  let evenSize := fun x : V => (Finset.univ.filter (fun v => Even (G.dist x v))).card
  let sizes := Finset.univ.image evenSize
  let M := sizes.max' (by simp [sizes])
  obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (show M ∈ sizes from Finset.max'_mem _ _)
  obtain ⟨B, T, i, _, hb, hTG, ht, hbound⟩ :=
    conjecture180_witnesses_of_dist_le_four_of_two_parent_covers G hG r hr I X A B
      hI hX hXn hiX hW hA hB hd ha hb huseA huseB
  refine ⟨B, T, i, hb, hTG, ht, ?_⟩
  change 1 + G.indepNum + M ≤ _
  rw [← hx, ← hcard]
  exact (Nat.add_le_add_left (hmax x) (1 + I.card)).trans hbound

end WOWII180

#print axioms WOWII180.radius4_exists_singleton_reduced
#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_two_parent_covers

#print axioms WOWII180.conjecture180_of_max_even_root_dist_le_four_of_two_parent_covers
