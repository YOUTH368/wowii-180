/- SPDX-License-Identifier: MIT -/
import RadiusFourFreeCover

namespace WOWII180
open SimpleGraph
variable {V : Type*} [Fintype V] [Nontrivial V] [DecidableEq V]

/-- A separated cluster of the free third layer can be moved to the
other color class, preserving the whole independent set and making
room for both the root and a free second-layer point. -/
theorem conjecture180_witnesses_of_dist_le_four_of_closed_cluster
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I : Finset V)
    (hI : G.IsIndepSet (I : Set V)) (hri : r ∉ I)
    (h3 : ∀ i ∈ I, G.dist r i ≠ 3)
    (h4 : ∀ d, G.dist r d = 4 → ∃ q ∈ radius4Q G r I, G.Adj q d)
    (Q0 : Finset V)
    (hSep₂ : ∀ i ∈ I, G.dist r i = 2 → ∀ q ∈ Q0, ¬ G.Adj i q)
    (hSep₄ : ∀ i ∈ I, G.dist r i = 4 → (∃ q ∈ Q0, G.Adj i q) →
      ∀ q ∈ radius4Q G r I, q ∉ Q0 → ¬ G.Adj i q)
    (a : V) (ha : G.dist r a = 2) (hai : a ∉ I)
    (haSep : ∀ q ∈ radius4Q G r I, q ∉ Q0 → ¬ G.Adj a q) :
    RadiusFourWitnesses G r I := by
  classical
  let Q := radius4Q G r I
  have hq (v : V) (hv : v ∈ Q) : G.dist r v = 3 ∧ v ∉ I := by
    simpa [Q, radius4Q] using hv
  have hI3 : I.filter (fun v => G.dist r v = 3) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    exact h3 v (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hv).2
  have hJU := radius4J_add_radius4U_card G r I
  rw [hI3, Finset.card_empty] at hJU
  have hJ : radius4J G r I = ∅ := Finset.card_eq_zero.mp (by omega)
  have hU : radius4U G r I = ∅ := Finset.card_eq_zero.mp (by omega)
  have hW : radius4W G r I = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro d hd
    have hd' : G.dist r d = 4 ∧ ¬ ∃ q ∈ Q, G.Adj q d := by
      simpa [radius4W, Q, hJ] using hd
    exact hd'.2 (h4 d hd'.1)
  obtain ⟨R, hRQ, hiR, hR⟩ := exists_independent_component_representatives G Q
  obtain ⟨T, hTcard, hTdist, hTcov⟩ := exists_predecessor_cover G hG r R
    (fun q h => (hq q (hRQ h)).1)
  obtain ⟨D, hD, hcost⟩ := radius_four_standard_budget G hG r hr I ∅ ∅ R T ∅
    (by simp) (by simp) hR hTdist (by simpa [hU] using hTcov)
    (by simp) (by simp [hW]) 1 (Or.inl rfl)
  simp only [hJ, Finset.card_empty, Nat.add_zero] at hcost
  let S := I.filter (fun v => G.dist r v = 4 ∧ ∃ q ∈ Q0, G.Adj v q)
  let R0 := R ∩ Q0
  let R1 := R \ Q0
  let Y : Finset V := {r,a}
  have ds (v : V) (hv : v ∈ S) : v ∈ I ∧ G.dist r v = 4 ∧ ∃ q ∈ Q0, G.Adj v q :=
    Finset.mem_filter.mp hv
  have gap {x y : V} (h : G.dist r x + 1 < G.dist r y) : ¬ G.Adj x y :=
    fun e => by have := layer_distance_le_succ_of_adj G hG r e; omega
  have cross0 (q : V) (hq0 : q ∈ R0) (v : V) (hv : v ∈ I \ S) : ¬ G.Adj q v := by
    obtain ⟨hqR,hq0⟩ := Finset.mem_inter.mp hq0
    obtain ⟨hvi,hvs⟩ := Finset.mem_sdiff.mp hv
    have hp := (hq q (hRQ hqR)).1
    have hv0 : G.dist r v ≠ 0 := by
      intro he
      exact hri ((hG.dist_eq_zero_iff.mp he) ▸ hvi)
    have hv3 := h3 v hvi
    have hv4 := hr v
    intro e
    by_cases h2 : G.dist r v = 2
    · exact hSep₂ v hvi h2 q hq0 e.symm
    · have hv1 : G.dist r v = 1 ∨ G.dist r v = 4 := by omega
      rcases hv1 with h1 | h4'
      · exact gap (show G.dist r v + 1 < G.dist r q by omega) e.symm
      · exact hvs (Finset.mem_filter.mpr ⟨hvi,h4',q,hq0,e.symm⟩)
  have cross1 (v : V) (hv : v ∈ S) (q : V) (hq1 : q ∈ R1) : ¬ G.Adj v q := by
    obtain ⟨hvi,hv4,hmeet⟩ := ds v hv
    obtain ⟨hqR,hq0⟩ := Finset.mem_sdiff.mp hq1
    exact hSep₄ v hvi hv4 hmeet q (hRQ hqR) hq0
  have hiL : G.IsIndepSet (((I \ S) ∪ R0 : Finset V) : Set V) := by
    intro x hx y hy hne e
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · exact hI (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1 hne e
    · exact cross0 y hy x hx e.symm
    · exact cross0 x hx y hy e
    · exact hiR (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1 hne e
  have hiR' : G.IsIndepSet ((R1 ∪ S : Finset V) : Set V) := by
    intro x hx y hy hne e
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · exact hiR (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1 hne e
    · exact cross1 y hy x hx e.symm
    · exact cross1 x hx y hy e
    · exact hI (ds x hx).1 (ds y hy).1 hne e
  have hra : r ≠ a := by intro e; subst a; simp at ha
  have hY (v : V) (hv : v ∈ Y) : v = r ∨ v = a := by simpa [Y] using hv
  have sepY (y : V) (hy : y ∈ Y) (v : V) (hv : v ∈ R1 ∪ S) : ¬ G.Adj y v := by
    rcases hY y hy with eh | eh <;> subst y <;> rcases Finset.mem_union.mp hv with hv | hv
    · exact gap (by have h := (hq v (hRQ (Finset.mem_sdiff.mp hv).1)).1; simp [h])
    · exact gap (by have h := (ds v hv).2.1; simp [h])
    · exact haSep v (hRQ (Finset.mem_sdiff.mp hv).1) (Finset.mem_sdiff.mp hv).2
    · exact gap (by have h := (ds v hv).2.1; omega)
  have hiM : G.IsIndepSet (((R1 ∪ S) ∪ Y : Finset V) : Set V) := by
    intro x hx y hy hne e
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · exact hiR' hx hy hne e
    · exact sepY y hy x hx e.symm
    · exact sepY x hx y hy e
    · rcases hY x hx with ex | ex <;> subst x <;> rcases hY y hy with ey | ey <;> subst y
      · exact hne rfl
      · exact gap (by simp [ha]) e
      · exact gap (by simp [ha]) e.symm
      · exact hne rfl
  let B := ((I \ S) ∪ R0) ∪ ((R1 ∪ S) ∪ Y)
  have beq : B = (I ∪ R) ∪ Y := by
    ext v
    have subS : v ∈ S → v ∈ I := fun hv => (ds v hv).1
    simp only [B,R0,R1,Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter]
    tauto
  have dIR : Disjoint I R := Finset.disjoint_left.mpr
    (fun v hi hv => (hq v (hRQ hv)).2 hi)
  have dRY : Disjoint (I ∪ R) Y := Finset.disjoint_left.mpr (by
    intro v hv hy
    rcases hY v hy with he | he <;> subst v <;> rcases Finset.mem_union.mp hv with hv | hv
    · exact hri hv
    · have h := (hq r (hRQ hv)).1
      simp at h
    · exact hai hv
    · have h := (hq a (hRQ hv)).1
      omega)
  have hcard : B.card = I.card + R.card + 2 := by
    rw [beq, Finset.card_union_of_disjoint dRY, Finset.card_union_of_disjoint dIR]
    simp [Y, hra]
  have hBI : I ⊆ B := by
    rw [beq]
    exact Finset.subset_union_left.trans Finset.subset_union_left
  exact radius_four_witnesses_of_budget G hG r I hI D B (R.card + 1)
    hD (bipartite_finset_union_of_indepSets G hiL hiM)
    ((Finset.filter_subset _ _).trans hBI) (by omega) (by omega)

/-- Remove one paid first-layer vertex, using a supplied joint attachment
of layers three and four to second-layer vertices with safe predecessors. -/
theorem conjecture180_witnesses_of_dist_le_four_of_drop_paid_first
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I : Finset V)
    (hI : G.IsIndepSet (I : Set V)) (hri : r ∉ I)
    (h3 : ∀ i ∈ I, G.dist r i ≠ 3)
    (h4 : ∀ d, G.dist r d = 4 → ∃ q ∈ radius4Q G r I, G.Adj q d)
    (h2 : ∀ d, G.dist r d = 2 → d ∉ I → ∃ q ∈ radius4Q G r I, G.Adj q d)
    (p : V) (hpi : p ∈ I) (hpr : G.Adj r p)
    (R T F : Finset V)
    (hRQ : R ⊆ radius4Q G r I) (hiR : G.IsIndepSet (R : Set V))
    (hT : ∀ t ∈ T, ∃ u, G.Adj r u ∧ u ≠ p ∧ G.Adj u t)
    (hAttach : ∀ y : ((radius4Q G r I ∪ F : Finset V) : Set V),
      ∃ x : ((radius4Q G r I ∪ F : Finset V) : Set V),
        (G.induce ((radius4Q G r I ∪ F : Finset V) : Set V)).Reachable y x ∧
          ∃ t ∈ T, G.Adj t x.1)
    (hcard : T.card + F.card ≤ R.card) :
    RadiusFourWitnesses G r I := by
  classical
  let Q := radius4Q G r I
  let N := (Finset.univ.filter (G.Adj r)).erase p
  let Z := Q ∪ F
  let D := (insert r N ∪ T) ∪ Z
  let rr : (D : Set V) := ⟨r, by simp [D]⟩
  have nmem (u : V) (e : G.Adj r u) (h : u ≠ p) : u ∈ D :=
    by simp [D,N,e,h]
  have tmem (t : V) (ht : t ∈ T) : t ∈ D := by simp [D,ht]
  have zmem (z : V) (hz : z ∈ Z) : z ∈ D := by simp [D,hz]
  have treach (t : V) (ht : t ∈ T) : (G.induce (D : Set V)).Reachable rr ⟨t,tmem t ht⟩ := by
    obtain ⟨u,eru,hup,eut⟩ := hT t ht
    let uu : (D : Set V) := ⟨u,nmem u eru hup⟩
    exact (show (G.induce (D : Set V)).Adj rr uu from eru).reachable.trans
      (show (G.induce (D : Set V)).Adj uu ⟨t,tmem t ht⟩ from eut).reachable
  let emb : G.induce (Z : Set V) →g G.induce (D : Set V) :=
    ⟨fun x => ⟨x.1,zmem x.1 x.2⟩,fun e => e⟩
  have zreach (z : (Z : Set V)) : (G.induce (D : Set V)).Reachable rr (emb z) := by
    obtain ⟨x,hx,t,ht,e⟩ := hAttach z
    exact (treach t ht).trans
      ((show (G.induce (D : Set V)).Adj ⟨t,tmem t ht⟩ (emb x) from e).reachable.trans (hx.symm.map emb))
  have reach (v : (D : Set V)) : (G.induce (D : Set V)).Reachable rr v := by
    rcases Finset.mem_union.mp v.2 with hv | hz
    · rcases Finset.mem_union.mp hv with hv | ht
      · rcases Finset.mem_insert.mp hv with hv | hN
        · rw [show v = rr from Subtype.ext hv]
        · exact (show (G.induce (D : Set V)).Adj rr v from
            (Finset.mem_filter.mp (Finset.mem_erase.mp hN).2).2).reachable
      · exact treach v.1 ht
    · exact zreach ⟨v.1,hz⟩
  have qmem (q : V) (hq : q ∈ Q) : q ∈ D := zmem q (Finset.mem_union_left _ hq)
  have hD : IsConnectedDominating G (D : Set V) := by
    have : Nonempty (D : Set V) := ⟨rr⟩
    refine ⟨SimpleGraph.Connected.mk (fun x y => (reach x).symm.trans (reach y)),?_⟩
    intro v
    by_cases hv0 : G.dist r v = 0
    · obtain rfl := hG.dist_eq_zero_iff.mp hv0
      exact Or.inl rr.2
    by_cases hv1 : G.dist r v = 1
    · have e := dist_eq_one_iff_adj.mp hv1
      by_cases he : v = p
      · exact Or.inr ⟨r,rr.2,e⟩
      · exact Or.inl (nmem v e he)
    by_cases hv2 : G.dist r v = 2
    · obtain ⟨u,e,hu⟩ := exists_previous_layer G hG r v (by omega)
      have e' : G.Adj r u := dist_eq_one_iff_adj.mp (by omega)
      by_cases he : u = p
      · have hn : v ∉ I := fun h => hI hpi h (he ▸ e.ne) (he ▸ e)
        obtain ⟨q,hq,e⟩ := h2 v hv2 hn
        exact Or.inr ⟨q,qmem q hq,e⟩
      · exact Or.inr ⟨u,nmem u e' he,e⟩
    by_cases hv3 : G.dist r v = 3
    · have hvi : v ∉ I := fun h => h3 v h hv3
      exact Or.inl (qmem v (by simp [Q,radius4Q,hv3,hvi]))
    have hv4 : G.dist r v = 4 := by have := hr v; omega
    obtain ⟨q,hq,e⟩ := h4 v hv4
    exact Or.inr ⟨q,qmem q hq,e⟩
  let P := I.filter (G.Adj r)
  have hpP : p ∈ P := Finset.mem_filter.mpr ⟨hpi,hpr⟩
  have hs : D.filter (fun v => Even (G.dist r v) ∨ v ∈ I) ⊆
      (insert r (P.erase p) ∪ T) ∪ F := by
    intro v hv
    obtain ⟨hv,paid⟩ := Finset.mem_filter.mp hv
    rcases Finset.mem_union.mp hv with hleft | hz
    · apply Finset.mem_union_left F
      rcases Finset.mem_union.mp hleft with hv | ht
      · apply Finset.mem_union_left T
        rcases Finset.mem_insert.mp hv with rfl | hN
        · exact Finset.mem_insert_self _ _
        · obtain ⟨hvne,hn⟩ := Finset.mem_erase.mp hN
          have e := (Finset.mem_filter.mp hn).2
          have hodd : ¬ Even (G.dist r v) := by rw [dist_eq_one_iff_adj.mpr e]; decide
          exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
            ⟨hvne,Finset.mem_filter.mpr ⟨paid.resolve_left hodd,e⟩⟩)
      · exact Finset.mem_union_right _ ht
    · rcases Finset.mem_union.mp hz with hq | hf
      · have hq' : G.dist r v = 3 ∧ v ∉ I := by simpa [Q,radius4Q] using hq
        have hodd : ¬ Even (G.dist r v) := by rw [hq'.1]; decide
        exact (hq'.2 (paid.resolve_left hodd)).elim
      · exact Finset.mem_union_right _ hf
  have hcost : (D.filter (fun v => Even (G.dist r v) ∨ v ∈ I)).card ≤ P.card + R.card := by
    have h₁ := Finset.card_le_card hs
    have h₂ := Finset.card_union_le (insert r (P.erase p) ∪ T) F
    have h₃ := Finset.card_union_le (insert r (P.erase p)) T
    have h₄ := Finset.card_insert_le (s := P.erase p) (a := r)
    have h₅ := Finset.card_erase_of_mem hpP
    have h₆ := Finset.card_pos.mpr ⟨p,hpP⟩
    omega
  obtain ⟨B,hBI,hB,hBc⟩ := radius4_bipartite_of_low_extension G hG r I R ∅ {r}
    hI hRQ hiR (by simp) (by simp) (by simp) (by simpa using hri) (by simp)
  simp only [Finset.card_empty,Finset.card_singleton,Nat.add_zero] at hBc
  exact radius_four_witnesses_of_budget G hG r I hI D B R.card hD hB
    ((Finset.filter_subset _ _).trans hBI) (by omega) (by simpa [P] using hcost.trans (by omega :
      P.card + R.card ≤ P.card + (I.filter (fun v => G.dist r v = 3)).card + R.card))

end WOWII180

#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_closed_cluster

#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_drop_paid_first
