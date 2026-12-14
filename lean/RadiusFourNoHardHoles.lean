/- SPDX-License-Identifier: MIT -/
import RadiusFourClosedCluster
import RadiusFourHall

namespace WOWII180
open SimpleGraph

variable {V : Type*} [Fintype V] [Nontrivial V] [DecidableEq V]

/-- Safe attachment to layer one, or a closed free upper-layer cluster,
covers the residual no-hard-hole case. -/
theorem conjecture180_witnesses_of_dist_le_four_of_no_hard_holes_residual
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I : Finset V)
    (hI : G.IsIndepSet (I : Set V)) (hri : r ∉ I)
    (h3 : ∀ i ∈ I, G.dist r i ≠ 3)
    (h4 : ∀ d, G.dist r d = 4 → ∃ q ∈ radius4Q G r I, G.Adj q d)
    (h2 : ∀ d, G.dist r d = 2 → d ∉ I → ∃ q ∈ radius4Q G r I, G.Adj q d)
    (hnoShared : ¬ RadiusFourSharedFreePredecessor G r I)
    (p : V) (hpi : p ∈ I) (hpr : G.Adj r p) :
    RadiusFourWitnesses G r I := by
  classical
  let Q := radius4Q G r I
  obtain ⟨R,_,hRQ,hiR,hR,huniq⟩ :=
    exists_component_representatives_containing G Q ∅ (by simp) (by simp)
  let rep (q : (Q : Set V)) : (Q : Set V) := Classical.choose (hR q)
  have repR (q : (Q : Set V)) : (rep q).1 ∈ R := (Classical.choose_spec (hR q)).1
  have reachRep (q : (Q : Set V)) : (G.induce (Q : Set V)).Reachable q (rep q) :=
    (Classical.choose_spec (hR q)).2
  have eqRep (q s : (Q : Set V)) (e : (G.induce (Q : Set V)).Reachable q s) :
      rep q = rep s :=
    huniq _ _ (repR q) (repR s) ((reachRep q).symm.trans (e.trans (reachRep s)))
  have selfRep (b : (Q : Set V)) (hb : b.1 ∈ R) : rep b = b :=
    huniq _ _ (repR b) hb (reachRep b).symm
  let Safe (b : V) : Prop := ∃ q : (Q : Set V), (rep q).1 = b ∧ ∃ a,
    G.dist r a = 2 ∧ G.Adj a q.1 ∧ ∃ u, G.Adj r u ∧ u ≠ p ∧ G.Adj u a
  let Bridge (b c : V) : Prop := ∃ q s : (Q : Set V), (rep q).1 = b ∧ (rep s).1 = c ∧
    ∃ d, G.dist r d = 4 ∧ G.Adj d q.1 ∧ G.Adj d s.1
  let Reach := Relation.ReflTransGen Bridge
  let Can (b : V) : Prop := ∃ c ∈ R, Safe c ∧ Reach b c
  have bridgeR (b c : V) (e : Bridge b c) : c ∈ R := by
    obtain ⟨_,s,_,hs,_⟩ := e
    exact hs ▸ repR s
  have safeCan (q : (Q : Set V)) (h : Safe (rep q).1) : Can (rep q).1 :=
    ⟨_,repR q,h,Relation.ReflTransGen.refl⟩
  by_cases allCan : ∀ b ∈ R, Can b
  · let D := R.filter (fun b => ¬ Safe b)
    have exit (S : Finset V) (hS : S.Nonempty) (hSD : S ⊆ D) :
        ∃ b ∈ S, ∃ c ∈ R \ S, Bridge b c := by
      by_contra! hn
      obtain ⟨b,hb⟩ := hS
      obtain ⟨c,hc,hcs,hrc⟩ := allCan b (Finset.mem_filter.mp (hSD hb)).1
      have closed : ∀ v, Reach b v → v ∈ S := by
        intro v e
        induction e with
        | refl => exact hb
        | tail _ e ih =>
          by_contra h
          exact hn _ ih _ (Finset.mem_sdiff.mpr ⟨bridgeR _ _ e,h⟩) e
      exact (Finset.mem_filter.mp (hSD (closed c hrc))).2 hcs
    obtain ⟨f,d,hz,hd,hf⟩ := parent_exit_depth R D Bridge exit
    let A := R.filter (fun b => d b = 0)
    let B := R.filter (fun b => d b ≠ 0)
    have chosen (b : V) (hb : b ∈ A) : Safe b := by
      have h := (hz b (Finset.mem_filter.mp hb).1).mp (Finset.mem_filter.mp hb).2
      by_contra hn
      exact h (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).1,hn⟩)
    have edge (b : V) (hb : b ∈ B) : Bridge b (f b) :=
      (hf b (Finset.mem_filter.mp hb).1 (Nat.pos_of_ne_zero (Finset.mem_filter.mp hb).2)).2
    have edgeQ (b : V) (hb : b ∈ B) : ∃ z : V, ∃ q s : (Q : Set V),
        (rep q).1 = b ∧ (rep s).1 = f b ∧ G.Adj z q.1 ∧ G.Adj z s.1 := by
      obtain ⟨q,s,hq,hs,z,_,ezq,ezs⟩ := edge b hb
      exact ⟨z,q,s,hq,hs,ezq,ezs⟩
    have pred (b : V) (hb : b ∈ A) : ∃ a : V, ∃ q : (Q : Set V), (rep q).1 = b ∧
        G.Adj a q.1 ∧ ∃ u, G.Adj r u ∧ u ≠ p ∧ G.Adj u a := by
      obtain ⟨q,hq,a,_,ea,u,eu,hn,eu'⟩ := chosen b hb
      exact ⟨a,q,hq,ea,u,eu,hn,eu'⟩
    let t (b : V) := if h : b ∈ A then Classical.choose (pred b h) else r
    let g (b : V) := if h : b ∈ B then Classical.choose (edgeQ b h) else r
    have ht (b : V) (hb : b ∈ A) : ∃ q : (Q : Set V), (rep q).1 = b ∧
        G.Adj (t b) q.1 ∧ ∃ u, G.Adj r u ∧ u ≠ p ∧ G.Adj u (t b) := by
      simpa [t,hb] using Classical.choose_spec (pred b hb)
    have hg (b : V) (hb : b ∈ B) : ∃ q s : (Q : Set V),
        (rep q).1 = b ∧ (rep s).1 = f b ∧ G.Adj (g b) q.1 ∧ G.Adj (g b) s.1 := by
      simpa [g,hb] using Classical.choose_spec (edgeQ b hb)
    let T := A.image t
    let F := B.image g
    let Z := Q ∪ F
    let emb : G.induce (Q : Set V) →g G.induce (Z : Set V) :=
      ⟨fun x => ⟨x.1,Finset.mem_union_left _ x.2⟩,fun e => e⟩
    have reachEnd (b : (Q : Set V)) (hb : b.1 ∈ R) :
        ∃ x : (Z : Set V), (G.induce (Z : Set V)).Reachable (emb b) x ∧
          ∃ a ∈ T, G.Adj a x.1 := by
      generalize hn : d b.1 = n
      induction n using Nat.strong_induction_on generalizing b with
      | h n ih =>
        by_cases h0 : d b.1 = 0
        · have hbA : b.1 ∈ A := Finset.mem_filter.mpr ⟨hb,h0⟩
          obtain ⟨q,hq,e,_⟩ := ht b.1 hbA
          have eq : rep q = b := Subtype.ext hq
          have ep : (G.induce (Z : Set V)).Reachable (emb b) (emb q) :=
            (show (G.induce (Q : Set V)).Reachable b q from eq ▸ (reachRep q).symm).map emb
          exact ⟨emb q,ep,t b.1,Finset.mem_image_of_mem _ hbA,e⟩
        · have hbB : b.1 ∈ B := Finset.mem_filter.mpr ⟨hb,h0⟩
          obtain ⟨q,s,hq,hs,e1,e2⟩ := hg b.1 hbB
          let u : (Z : Set V) := ⟨g b.1,Finset.mem_union_right _ (Finset.mem_image_of_mem _ hbB)⟩
          have qlink : (G.induce (Z : Set V)).Reachable (emb b) (emb q) :=
            (show (G.induce (Q : Set V)).Reachable b q from (Subtype.ext hq : rep q = b) ▸ (reachRep q).symm).map emb
          have fromb : (G.induce (Z : Set V)).Reachable (emb b) (emb (rep s)) :=
            qlink.trans ((show (G.induce (Z : Set V)).Adj (emb q) u from e1.symm).reachable.trans
              ((show (G.induce (Z : Set V)).Adj u (emb s) from e2).reachable.trans ((reachRep s).map emb)))
          have hdown := hd b.1 (Nat.pos_of_ne_zero h0)
          have hlt : d (rep s).1 < n := by rw [hs]; omega
          obtain ⟨x,hx,a,ha,e⟩ := ih _ hlt (rep s) (repR s) rfl
          exact ⟨x,fromb.trans hx,a,ha,e⟩
    have hT (a : V) (ha : a ∈ T) : ∃ u, G.Adj r u ∧ u ≠ p ∧ G.Adj u a := by
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
      exact (ht b hb).choose_spec.2.2
    have hAttach (y : (Z : Set V)) :
        ∃ x : (Z : Set V), (G.induce (Z : Set V)).Reachable y x ∧ ∃ a ∈ T, G.Adj a x.1 := by
      have qAttach (q : (Q : Set V)) :
          ∃ x : (Z : Set V), (G.induce (Z : Set V)).Reachable (emb q) x ∧ ∃ a ∈ T, G.Adj a x.1 := by
        obtain ⟨x,hx,a,ha,e⟩ := reachEnd (rep q) (repR q)
        exact ⟨x,((reachRep q).map emb).trans hx,a,ha,e⟩
      rcases Finset.mem_union.mp y.2 with hq | hf
      · exact qAttach ⟨y.1,hq⟩
      · obtain ⟨b,hb,hgb⟩ := Finset.mem_image.mp hf
        obtain ⟨q,s,hq,hs,e1,e2⟩ := hg b hb
        obtain ⟨x,hx,a,ha,e⟩ := qAttach q
        have ey : (G.induce (Z : Set V)).Adj y (emb q) := by
          change G.Adj y.1 q.1
          exact hgb ▸ e1
        exact ⟨x,ey.reachable.trans hx,a,ha,e⟩
    have hcard : T.card + F.card ≤ R.card := by
      have h₁ : T.card ≤ A.card := Finset.card_image_le
      have h₂ : F.card ≤ B.card := Finset.card_image_le
      have h := Finset.card_filter_add_card_filter_not (s := R) (p := fun b => d b = 0)
      change A.card + B.card = R.card at h
      omega
    exact conjecture180_witnesses_of_dist_le_four_of_drop_paid_first G hG r hr I hI hri
      h3 h4 h2 p hpi hpr R T F hRQ hiR hT hAttach hcard
  · push Not at allCan
    obtain ⟨b,hb,hbc⟩ := allCan
    let bb : (Q : Set V) := ⟨b,hRQ hb⟩
    have hrepb : (rep bb).1 = b := congrArg Subtype.val (selfRep bb hb)
    let Q0 := Q.filter (fun q => ∃ hq : q ∈ Q, ¬ Can (rep ⟨q,hq⟩).1)
    have hq0 (q : (Q : Set V)) : q.1 ∈ Q0 ↔ ¬ Can (rep q).1 := by
      simp [Q0]
    have hb3 : G.dist r b = 3 := (show G.dist r b = 3 ∧ b ∉ I by
      simpa [Q,radius4Q] using hRQ hb).1
    obtain ⟨a,ea,ha'⟩ := exists_previous_layer G hG r b (by omega)
    have ha : G.dist r a = 2 := by omega
    obtain ⟨u,eu,hu⟩ := exists_previous_layer G hG r a (by omega)
    have eru : G.Adj r u := dist_eq_one_iff_adj.mp (by omega)
    have hup : u = p := by
      by_contra h
      exact hbc ⟨b,hb,⟨bb,hrepb,a,ha,ea,u,eru,h,eu⟩,Relation.ReflTransGen.refl⟩
    have hai : a ∉ I := fun h => hI hpi h (hup ▸ eu.ne) (hup ▸ eu)
    refine conjecture180_witnesses_of_dist_le_four_of_closed_cluster G hG r hr I
      hI hri h3 h4 Q0 ?_ ?_ a ha hai ?_
    · intro i hi hi2 q hq e
      obtain ⟨hqQ,_⟩ := Finset.mem_filter.mp hq
      obtain ⟨v,ev,hv⟩ := exists_previous_layer G hG r i (by omega)
      have e' : G.Adj r v := dist_eq_one_iff_adj.mp (by omega)
      have hne : v ≠ p := fun h => hI hpi hi (h ▸ ev.ne) (h ▸ ev)
      exact (hq0 ⟨q,hqQ⟩).mp hq (safeCan _ ⟨⟨q,hqQ⟩,rfl,i,hi2,e,v,e',hne,ev⟩)
    · intro i _ hi4 hmeet q hq hno e
      obtain ⟨v,hv,ev⟩ := hmeet
      have hvQ : v ∈ Q := (Finset.mem_filter.mp hv).1
      have hcan : Can (rep ⟨q,hq⟩).1 := by
        by_contra hn
        exact hno ((hq0 ⟨q,hq⟩).mpr hn)
      obtain ⟨c,hc,hcs,hreach⟩ := hcan
      have eb : Bridge (rep ⟨v,hvQ⟩).1 (rep ⟨q,hq⟩).1 :=
        ⟨⟨v,hvQ⟩,⟨q,hq⟩,rfl,rfl,i,hi4,ev,e⟩
      exact (hq0 ⟨v,hvQ⟩).mp hv ⟨c,hc,hcs,(Relation.ReflTransGen.single eb).trans hreach⟩
    · intro q hq hno e
      have hreach : (G.induce (Q : Set V)).Reachable bb ⟨q,hq⟩ := by
        by_contra hn
        exact hnoShared ⟨a,bb,⟨q,hq⟩,ha,ea,e,hn⟩
      have eq := congrArg Subtype.val (eqRep bb ⟨q,hq⟩ hreach)
      exact hno ((hq0 ⟨q,hq⟩).mpr (by rw [← eq,hrepb]; exact hbc))

/-- Radius four with no hard fourth-layer holes, with no restriction
on the first layer, the independent set, or the sizes of the layers. -/
theorem conjecture180_witnesses_of_dist_le_four_of_empty_hard_holes
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I : Finset V)
    (hI : G.IsIndepSet (I : Set V)) (hW : radius4W G r I = ∅) :
    RadiusFourWitnesses G r I := by
  classical
  by_contra hnone
  have h63 := conjecture180_witnesses_of_dist_le_four_of_no_hard_holes G hG r hr I hI hW
  have hri : r ∉ I := fun h => hnone (h63 (Or.inl h))
  have hU : radius4U G r I = ∅ := by
    apply Finset.not_nonempty_iff_eq_empty.mp
    exact fun hu => hnone (h63 (Or.inr (Or.inl hu)))
  have h4 (v : V) (hv : G.dist r v = 4) : ∃ q ∈ radius4Q G r I, G.Adj q v := by
    by_contra! hn
    exact hnone (h63 (Or.inr (Or.inr ⟨v,hv,hn⟩)))
  have h71 := conjecture180_witnesses_of_dist_le_four_of_free_cover G hG r hr I hI hU h4
  have h3 (i : V) (hi : i ∈ I) (hd : G.dist r i = 3) : False :=
    hnone (h71 (Or.inl ⟨i,Finset.mem_filter.mpr ⟨hi,hd⟩⟩))
  have hN : ¬ (G.induce {u | G.Adj r u}).Connected :=
    fun h => hnone (h71 (Or.inr (Or.inl h)))
  have hNoShared : ¬ RadiusFourSharedFreePredecessor G r I :=
    fun h => hnone (conjecture180_witnesses_of_dist_le_four_of_free_cover_or_shared
      G hG r hr I hI hU h4 (Or.inl h))
  have low (x y : V) (hne : x ≠ y) (hxy : ¬ G.Adj x y)
      (hx : x ∉ I) (hy : y ∉ I) (hdx : G.dist r x ≤ 2) (hdy : G.dist r y ≤ 2)
      (sx : G.dist r x = 2 → ∀ q ∈ radius4Q G r I, ¬ G.Adj x q)
      (sy : G.dist r y = 2 → ∀ q ∈ radius4Q G r I, ¬ G.Adj y q) : False := by
    let Y : Finset V := {x,y}
    have hY (v : V) (hv : v ∈ Y) : v = x ∨ v = y := by simpa [Y] using hv
    have hiY : G.IsIndepSet (Y : Set V) := by
      intro v hv w hw hnv e
      rcases hY v hv with h | h <;> subst v <;> rcases hY w hw with h | h <;> subst w
      · exact hnv rfl
      · exact hxy e
      · exact hxy e.symm
      · exact hnv rfl
    apply hnone (h71 (Or.inr (Or.inr ⟨Y,by simp [Y,hne],hiY,?_,?_⟩)))
    · intro z hz
      rcases hY z hz with h | h <;> subst z
      · exact ⟨hx,hdx⟩
      · exact ⟨hy,hdy⟩
    · intro z hz
      rcases hY z hz with h | h <;> subst z
      · exact sx
      · exact sy
  have h2 (v : V) (hv : G.dist r v = 2) (hvi : v ∉ I) :
      ∃ q ∈ radius4Q G r I, G.Adj q v := by
    by_contra! hn
    have hne : r ≠ v := by intro e; subst v; simp at hv
    have e : ¬ G.Adj r v := by
      intro h
      have := dist_eq_one_iff_adj.mpr h
      omega
    exact low r v hne e hri hvi (by simp) (by omega) (by simp)
      (fun _ q hq e => hn q hq e.symm)
  obtain ⟨p,hpi,hpr⟩ : ∃ p ∈ I, G.Adj r p := by
    by_contra! hNo
    obtain ⟨z,hz⟩ := exists_ne r
    have hz0 : G.dist z r ≠ 0 := fun h => hz ((hG.dist_eq_zero_iff).mp h)
    obtain ⟨u,e,_⟩ := exists_previous_layer G hG z r (by omega)
    have : Nonempty ({v | G.Adj r v} : Set V) := ⟨⟨u,e.symm⟩⟩
    apply hN
    apply SimpleGraph.Connected.mk
    intro x y
    by_cases eq : x = y
    · subst y
      exact Reachable.rfl
    · have e' : G.Adj x.1 y.1 := by
        by_contra e
        have dx := dist_eq_one_iff_adj.mpr x.2
        have dy := dist_eq_one_iff_adj.mpr y.2
        exact low x.1 y.1 (fun h => eq (Subtype.ext h)) e
          (fun hi => hNo _ hi x.2) (fun hi => hNo _ hi y.2)
          (by omega) (by omega) (by omega) (by omega)
      exact (show (G.induce {v | G.Adj r v}).Adj x y from e').reachable
  exact hnone (conjecture180_witnesses_of_dist_le_four_of_no_hard_holes_residual
    G hG r hr I hI hri h3 h4 h2 hNoShared p hpi hpr)

end WOWII180

#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_no_hard_holes_residual

#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_empty_hard_holes
