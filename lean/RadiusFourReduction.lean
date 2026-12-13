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

/-- Every independent family of holes missing the fourth-layer pins can
replace all its hard parents, without creating any new hard holes. -/
theorem radius4_exchange_hard_holes [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I H P : Finset V)
    (hI : G.IsIndepSet (I : Set V)) (hiH : G.IsIndepSet (H : Set V))
    (hH : H ⊆ radius4W G r I)
    (hP : ∀ u, u ∈ P ↔ u ∈ radius4U G r I ∧ ∃ x ∈ H, G.Adj u x)
    (hno : ∀ x ∈ H, ∀ y ∈ I, G.dist r y = 4 → ¬ G.Adj x y) :
    let K := (I \ P) ∪ H
    G.IsIndepSet (K : Set V) ∧
      K.card + P.card = I.card + H.card ∧
      I.filter (fun v => Even (G.dist r v)) ⊆ K.filter (fun v => Even (G.dist r v)) ∧
      (∀ w, w ∈ radius4W G r K ↔
        w ∈ radius4W G r I ∧ ¬ ∃ u ∈ P, G.Adj u w) := by
  classical
  let K := (I \ P) ∪ H
  let Q := radius4Q G r I
  let J := radius4J G r I
  have pData (u : V) (hu : u ∈ P) :
      u ∈ I ∧ G.dist r u = 3 ∧ ¬ ∃ q ∈ Q, G.Adj u q := by
    simpa only [Q,radius4U,Finset.mem_filter] using ((hP u).mp hu).1
  have xData (x : V) (hx : x ∈ H) : G.dist r x = 4 ∧ x ∉ I := by
    have h := radius4W_has_parent G hG r I hI x (hH hx)
    exact ⟨h.1,h.2.1⟩
  have hsep (x : V) (hx : x ∈ H) (y : V) (hy : y ∈ I \ P) : ¬ G.Adj x y := by
    intro e
    have hd := (xData x hx).1
    have hlo := layer_distance_le_succ_of_adj G hG r e.symm
    have hhi := hr y
    have ⟨hyI, hyP⟩ := Finset.mem_sdiff.mp hy
    by_cases hd₄ : G.dist r y = 4
    · exact hno x hx y hyI hd₄ e
    have hd₃ : G.dist r y = 3 := by omega
    have hbad : ¬ ∃ z ∈ Q ∪ J, G.Adj z x := by
      have hh : G.dist r x = 4 ∧ ¬ ∃ z ∈ Q ∪ J, G.Adj z x := by
        simpa [radius4W,Q,J] using hH hx
      exact hh.2
    have hyQ : ¬∃ q ∈ Q, G.Adj y q := by
      intro hn
      have hyJ : y ∈ J := by
        simpa only [J,radius4J,Finset.mem_filter] using And.intro hyI (And.intro hd₃ hn)
      exact hbad ⟨y,Finset.mem_union_right _ hyJ,e.symm⟩
    have hyU : y ∈ radius4U G r I := by
      simpa only [Q,radius4U,Finset.mem_filter] using And.intro hyI (And.intro hd₃ hyQ)
    exact hyP ((hP y).mpr ⟨hyU,x,hx,e.symm⟩)
  have hiK : G.IsIndepSet (K : Set V) := by
    intro v hv w hw hne e
    rcases Finset.mem_union.mp hv with hv | hv <;> rcases Finset.mem_union.mp hw with hw | hw
    · exact hI (Finset.mem_sdiff.mp hv).1 (Finset.mem_sdiff.mp hw).1 hne e
    · exact hsep w hw v hv e.symm
    · exact hsep v hv w hw e
    · exact hiH hv hw hne e
  have hpI : P ⊆ I := fun {v} h => (pData v h).1
  have hdis : Disjoint (I \ P) H := Finset.disjoint_left.mpr (by
    intro v hv hx
    exact (xData v hx).2 (Finset.mem_sdiff.mp hv).1)
  have hc : K.card + P.card = I.card + H.card := by
    change ((I \ P) ∪ H).card + P.card = _
    rw [Finset.card_union_of_disjoint hdis, Finset.card_sdiff_of_subset hpI]
    have := Finset.card_le_card hpI
    omega
  have hpin : I.filter (fun v => Even (G.dist r v)) ⊆
      K.filter (fun v => Even (G.dist r v)) := by
    intro v hv
    obtain ⟨hi, he⟩ := Finset.mem_filter.mp hv
    have hn : v ∉ P := by
      intro h
      rw [(pData v h).2.1] at he
      exact (by decide : ¬ Even (3 : ℕ)) he
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi,hn⟩),he⟩
  have hmem (v : V) (hd : G.dist r v = 3) : v ∈ K ↔ v ∈ I ∧ v ∉ P := by
    have hn : v ∉ H := fun h => by have := (xData v h).1; omega
    simp [K,hn]
  have qeq : radius4Q G r K = Q ∪ P := by
    ext v
    by_cases h : G.dist r v = 3
    · by_cases hi : v ∈ I <;> simp [Q,radius4Q,h,hmem v h,hi]
    · have hn : v ∉ P := fun hv => h (pData v hv).2.1
      simp [Q,radius4Q,h,hn]
  have jeq : radius4J G r K = J := by
    ext v
    simp only [J,radius4J,Finset.mem_filter,qeq]
    constructor
    · rintro ⟨hv,hd,q,hq,e⟩
      obtain ⟨hi,_⟩ := (hmem v hd).mp hv
      rcases Finset.mem_union.mp hq with hq | hq
      · exact ⟨hi,hd,q,hq,e⟩
      · exact (hI hi (pData q hq).1 e.ne e).elim
    · rintro ⟨hi,hd,q,hq,e⟩
      have hn : v ∉ P := fun hp => (pData v hp).2.2 ⟨q,hq,e⟩
      exact ⟨(hmem v hd).mpr ⟨hi,hn⟩,hd,q,Finset.mem_union_left _ hq,e⟩
  refine ⟨hiK,hc,hpin,?_⟩
  intro w
  change radius4Q G r ((I \ P) ∪ H) = _ at qeq
  change radius4J G r ((I \ P) ∪ H) = _ at jeq
  simp only [radius4W,Finset.mem_filter,Finset.mem_univ,true_and,qeq,jeq]
  constructor
  · rintro ⟨hd,hn⟩
    refine ⟨⟨hd,?_⟩,?_⟩
    · rintro ⟨v,hv,e⟩
      exact hn ⟨v,(Finset.mem_union.mp hv).elim
        (fun hq => Finset.mem_union_left _ (Finset.mem_union_left _ hq))
        (Finset.mem_union_right _),e⟩
    · rintro ⟨v,hv,e⟩
      exact hn ⟨v,Finset.mem_union_left _ (Finset.mem_union_right _ hv),e⟩
  · rintro ⟨⟨hd,hn⟩,hp⟩
    refine ⟨hd,?_⟩
    rintro ⟨v,hv,e⟩
    rcases Finset.mem_union.mp hv with hv | hv
    · rcases Finset.mem_union.mp hv with hv | hv
      · exact hn ⟨v,Finset.mem_union_left _ hv,e⟩
      · exact hp ⟨v,hv,e⟩
    · exact hn ⟨v,Finset.mem_union_right _ hv,e⟩

/-- Descent can retain the original hard-hole set as an upper bound.
Every nonempty independent family missing the fourth layer of the
resulting independent set then has a strict surplus of hard parents. -/
theorem radius4_exists_strict_parent_surplus [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4)
    (I : Finset V) (hI : G.IsIndepSet (I : Set V)) :
    ∃ K : Finset V, G.IsIndepSet (K : Set V) ∧ I.card ≤ K.card ∧
      I.filter (fun v => Even (G.dist r v)) ⊆ K.filter (fun v => Even (G.dist r v)) ∧
      radius4W G r K ⊆ radius4W G r I ∧
      ∀ H P : Finset V,
        H.Nonempty → H ⊆ radius4W G r K → G.IsIndepSet (H : Set V) →
        (∀ x ∈ H, ∀ y ∈ K, G.dist r y = 4 → ¬ G.Adj x y) →
        (∀ u, u ∈ P ↔ u ∈ radius4U G r K ∧ ∃ x ∈ H, G.Adj u x) →
        H.card < P.card := by
  classical
  let pins := fun x : Finset V => x.filter (fun v => Even (G.dist r v))
  let Good := fun x : Finset V =>
    G.IsIndepSet (x : Set V) ∧ I.card ≤ x.card ∧ pins I ⊆ pins x ∧
      radius4W G r x ⊆ radius4W G r I
  have ex : ∃ n : ℕ, ∃ K : Finset V, Good K ∧ (radius4W G r K).card = n :=
    ⟨_, I, ⟨hI,le_rfl,fun _ h => h,fun _ h => h⟩,rfl⟩
  obtain ⟨K, hK, hmin⟩ := Nat.find_spec ex
  refine ⟨K,hK.1,hK.2.1,hK.2.2.1,hK.2.2.2,?_⟩
  intro H P hHn hH hiH hno hP
  by_contra! hn
  obtain ⟨hiL,hc,hpins,hw⟩ := radius4_exchange_hard_holes G hG r hr K H P
    hK.1 hiH hH hP hno
  let L := (K \ P) ∪ H
  have hsub : radius4W G r L ⊆ radius4W G r K := fun {v} hv => ((hw v).mp hv).1
  have hcard : K.card ≤ L.card := by
    change L.card + P.card = K.card + H.card at hc
    omega
  have gL : Good L := ⟨hiL,hK.2.1.trans hcard,hK.2.2.1.trans hpins,hsub.trans hK.2.2.2⟩
  have hle : Nat.find ex ≤ (radius4W G r L).card :=
    Nat.find_min' ex ⟨L,gL,rfl⟩
  obtain ⟨x,hx⟩ := hHn
  obtain ⟨_,_,u,hu,e⟩ := radius4W_has_parent G hG r K hK.1 x (hH hx)
  have hp := (hP u).mpr ⟨hu,x,hx,e⟩
  have hnL : x ∉ radius4W G r L := fun he => ((hw x).mp he).2 ⟨u,hp,e⟩
  have hlt : (radius4W G r L).card < (radius4W G r K).card := by
    apply Finset.card_lt_card
    exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun he => hnL (he ▸ hH hx)⟩
  omega

end WOWII180

#print axioms WOWII180.radius4_exists_singleton_reduced
#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_two_parent_covers

#print axioms WOWII180.conjecture180_of_max_even_root_dist_le_four_of_two_parent_covers

#print axioms WOWII180.radius4_exchange_hard_holes

#print axioms WOWII180.radius4_exists_strict_parent_surplus
