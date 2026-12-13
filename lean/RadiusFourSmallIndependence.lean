/- SPDX-License-Identifier: MIT -/
import RadiusFourCliqueParts

namespace WOWII180
open SimpleGraph

variable {V : Type*} [Fintype V] [Nontrivial V] [DecidableEq V]

/-- In a normalized radius-four instance, a dominating hard-hole pivot
set with a matching to parents suffices, within the witness budget. -/
theorem radius4_witnesses_of_matched_dominating_holes
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I X Y : Finset V)
    (hI : G.IsIndepSet (I : Set V)) (hWn : (radius4W G r I).Nonempty)
    (hstrict : RadiusFourStrict G r I)
    (hX : X ⊆ radius4W G r I) (hY : Y ⊆ radius4W G r I)
    (hiY : G.IsIndepSet (Y : Set V)) (hcard : X.card ≤ Y.card)
    (hCover : ∀ w ∈ radius4W G r I, w ∈ X ∨ ∃ x ∈ X, G.Adj x w)
    (m : V → V) (hinj : Set.InjOn m (X : Set V))
    (hm : ∀ x ∈ X, m x ∈ radius4U G r I ∧ G.Adj (m x) x) :
    RadiusFourWitnesses G r I := by
  classical
  let U := radius4U G r I
  let L := U.filter (fun p => ∃ x ∈ X, G.Adj p x)
  let no (x : V) := ∀ u ∈ I, G.dist r u = 4 → ¬ G.Adj x u
  let X0 := X.filter no
  have hX0 : X0 ⊆ X := Finset.filter_subset _ _
  have hL : L ⊆ U := Finset.filter_subset _ _
  have hm' (x : V) (hx : x ∈ X) : m x ∈ L ∧ G.Adj (m x) x :=
    ⟨Finset.mem_filter.mpr ⟨(hm x hx).1,x,hx,(hm x hx).2⟩,(hm x hx).2⟩
  have hHall (H : Finset V) (hn : H.Nonempty) (hH : H ⊆ X0)
      (hi : G.IsIndepSet (H : Set V)) :
      H.card < (L.filter (fun p => ∃ x ∈ H, G.Adj p x)).card := by
    refine hstrict H _ hn (hH.trans (hX0.trans hX)) hi
      (fun v hv => (Finset.mem_filter.mp (hH hv)).2) ?_
    intro p
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hp,v,hv,e⟩
      exact ⟨hL hp,v,hv,e⟩
    · rintro ⟨hp,v,hv,e⟩
      exact ⟨Finset.mem_filter.mpr ⟨hp,v,hX0 (hH hv),e⟩,v,hv,e⟩
  obtain ⟨f,d,hf,hd,he,hb⟩ := parent_hall_depth_with_internal_roots
    G X X0 L hX0 m hinj hm' hHall
  have hAnch (v : V) (hv : v ∈ X) (hn : v ∉ X0) :
      ∃ a, G.Adj v a ∧ ∃ q ∈ radius4Q G r I ∪ radius4J G r I, G.Adj q a := by
    have hd : ¬ no v := fun h => hn (Finset.mem_filter.mpr ⟨hv,h⟩)
    dsimp [no] at hd
    push Not at hd
    obtain ⟨a,ha,ha₄,e⟩ := hd
    obtain ⟨q,eq,hq⟩ := exists_previous_layer G hG r a (by omega)
    have hq3 : G.dist r q = 3 := by omega
    have hqI : q ∉ I := fun h => hI h ha eq.ne eq
    have hqQ : q ∈ radius4Q G r I := by simp [radius4Q,hq3,hqI]
    exact ⟨a,e,q,Finset.mem_union_left _ hqQ,eq⟩
  let a (v : V) := if h : v ∈ X ∧ v ∉ X0 then Classical.choose (hAnch v h.1 h.2) else r
  have ha (v : V) (hv : v ∈ X) (hn : v ∉ X0) :
      G.Adj v (a v) ∧ ∃ q ∈ radius4Q G r I ∪ radius4J G r I, G.Adj q (a v) := by
    have hh : v ∈ X ∧ v ∉ X0 := ⟨hv,hn⟩
    simpa [a,hh] using Classical.choose_spec (hAnch v hv hn)
  refine conjecture180_witnesses_of_dist_le_four_of_mixed_root_forest
    G hG r hr I X X Y L ∅ (X \ X0) hI hY hiY (by simpa using hcard) (by rfl)
    hL (by simp) (by simp) hWn (by simp) (by simpa using hCover) ?_
    m f a d hinj hm' hf hd he (fun x hx _ hk => ha x hx (Finset.mem_sdiff.mp hk).2) ?_
  · intro p hp
    obtain ⟨_,v,hv,e⟩ := Finset.mem_filter.mp hp
    exact ⟨v,hv,e.symm⟩
  · intro x hx hd' hk
    have hx0 : x ∈ X0 := by
      by_contra hn
      exact hk (Finset.mem_sdiff.mpr ⟨hx,hn⟩)
    obtain ⟨y,hy,hdy,e⟩ := hb x hx hd' hx0
    exact ⟨y,hX0 hy,hdy,e⟩

/-- The fourth-layer hard-hole graph has independence number at most
two if it contains no three pairwise nonadjacent distinct vertices. -/
def RadiusFourNoIndependentTriple (G : SimpleGraph V) (W : Finset V) : Prop :=
  ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W, x ≠ y → x ≠ z → y ≠ z →
    ¬ G.Adj x y → ¬ G.Adj x z → ¬ G.Adj y z → False

/-- For a nonempty hard-hole graph of independence number at most two,
one shared parent or at most two matched pivots suffice. -/
theorem conjecture180_witnesses_of_dist_le_four_of_hole_independence_at_most_two
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I : Finset V)
    (hI : G.IsIndepSet (I : Set V)) (hWn : (radius4W G r I).Nonempty)
    (hAlpha : RadiusFourNoIndependentTriple G (radius4W G r I)) :
    RadiusFourWitnesses G r I := by
  classical
  rcases radius4_witnesses_or_nonempty_strict G hG r hr I hI hWn with h | ⟨K,hi,hk,hpin,hs,hn,hstr⟩
  · exact h
  let W := radius4W G r K
  let U := radius4U G r K
  have hA : RadiusFourNoIndependentTriple G W := by
    intro x hx y hy z hz
    exact hAlpha x (hs hx) y (hs hy) z (hs hz)
  have hp (x : V) (hx : x ∈ W) : ∃ p ∈ U, G.Adj p x := by
    obtain ⟨p,hp,e⟩ := (radius4W_has_parent G hG r K hi x hx).2.2
    exact ⟨p,hp,e⟩
  have run : RadiusFourWitnesses G r K := by
    by_cases hall : ∃ x ∈ W, ∀ z ∈ W, z = x ∨ G.Adj x z
    · obtain ⟨x,hx,hdom⟩ := hall
      obtain ⟨p,hp,ep⟩ := hp x hx
      have hX : ({x} : Finset V) ⊆ W := by simpa using hx
      refine radius4_witnesses_of_matched_dominating_holes G hG r hr K {x} {x}
        hi hn hstr hX hX (by simp) le_rfl ?_ (fun _ => p) ?_ ?_
      · intro z hz
        rcases hdom z hz with rfl | e
        · exact Or.inl (by simp)
        · exact Or.inr ⟨x,by simp,e⟩
      · intro z hz z' hz' _
        exact (Finset.mem_singleton.mp hz).trans (Finset.mem_singleton.mp hz').symm
      · intro z hz
        have h : z = x := Finset.mem_singleton.mp hz
        exact h.symm ▸ And.intro hp ep
    · obtain ⟨u,hu⟩ := hn
      have hpair (x : V) (hx : x ∈ W) : ∃ y ∈ W, x ≠ y ∧ ¬ G.Adj x y := by
        by_contra! h
        apply hall
        refine ⟨x,hx,?_⟩
        intro z hz
        by_cases e : z = x
        · exact Or.inl e
        · exact Or.inr (h z hz (Ne.symm e))
      obtain ⟨v,hv,huv,hnuv⟩ := hpair u hu
      let Y : Finset V := {u,v}
      have hY : Y ⊆ W := by
        intro z hz
        have h : z = u ∨ z = v := by simpa [Y] using hz
        exact h.elim (fun e => e.symm ▸ hu) (fun e => e.symm ▸ hv)
      have hiY : G.IsIndepSet (Y : Set V) := by
        intro x hx y hy hne e
        have hx' : x = u ∨ x = v := by simpa [Y] using hx
        have hy' : y = u ∨ y = v := by simpa [Y] using hy
        rcases hx' with hx' | hx' <;> subst x <;> rcases hy' with hy' | hy' <;> subst y
        · exact hne rfl
        · exact hnuv e
        · exact hnuv e.symm
        · exact hne rfl
      have hYc : Y.card = 2 := by simp [Y,huv]
      let data (x y : V) :=
        ∃ p ∈ U, ∃ q ∈ U, p ≠ q ∧ G.Adj p x ∧ G.Adj q y
      have usePair (x y : V) (hx : x ∈ W) (hy : y ∈ W) (hxy : x ≠ y) (hd : data x y)
          (hdom : ∀ z ∈ W, z ≠ x → z ≠ y → ¬ G.Adj x z → G.Adj y z) :
          RadiusFourWitnesses G r K := by
        obtain ⟨p,hp,q,hq,hne,ep,eq⟩ := hd
        let X : Finset V := {x,y}
        let m (z : V) := if z = x then p else q
        have hxv (z : V) (hz : z ∈ X) : z = x ∨ z = y := by simpa [X] using hz
        have hX : X ⊆ W := fun z hz => (hxv z hz).elim (fun e => e.symm ▸ hx) (fun e => e.symm ▸ hy)
        have hinj : Set.InjOn m (X : Set V) := by
          intro z hz z' hz' he
          rcases hxv z hz with e | e <;> subst z <;> rcases hxv z' hz' with e | e <;> subst z'
          · rfl
          · exact (hne (by simpa [m,hxy.symm] using he)).elim
          · exact (hne (by simpa [m,hxy.symm] using he.symm)).elim
          · rfl
        have hm (z : V) (hz : z ∈ X) : m z ∈ U ∧ G.Adj (m z) z := by
          rcases hxv z hz with e | e <;> subst z
          · simpa [m] using And.intro hp ep
          · simpa [m,hxy.symm] using And.intro hq eq
        refine radius4_witnesses_of_matched_dominating_holes G hG r hr K X Y
          hi ⟨u,hu⟩ hstr hX hY hiY (by simp [X,hxy,hYc]) ?_ m hinj hm
        intro z hz
        by_cases eh : z = x ∨ z = y
        · exact Or.inl (by simpa [X] using eh)
        · push Not at eh
          by_cases e : G.Adj x z
          · exact Or.inr ⟨x,by simp [X],e⟩
          · exact Or.inr ⟨y,by simp [X],hdom z hz eh.1 eh.2 e⟩
      by_cases hmatch : ∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧ ¬ G.Adj x y ∧ data x y
      · obtain ⟨x,hx,y,hy,hxy,he,hdata⟩ := hmatch
        refine usePair x y hx hy hxy hdata ?_
        intro z hz ezx ezy ex
        by_contra ey
        exact hA x hx y hy z hz hxy ezx.symm ezy.symm he ex ey
      · have compat (x : V) (hx : x ∈ W) (y : V) (hy : y ∈ W)
            (hne : x ≠ y) (he : ¬ G.Adj x y)
            (p : V) (hp : p ∈ U) (ep : G.Adj p x)
            (q : V) (hq : q ∈ U) (eq : G.Adj q y) : p = q := by
          by_contra hd
          exact hmatch ⟨x,hx,y,hy,hne,he,p,hp,q,hq,hd,ep,eq⟩
        obtain ⟨p,hpU,ep⟩ := hp u hu
        by_cases hc : ∀ z ∈ W, G.Adj p z
        · exact conjecture180_witnesses_of_dist_le_four_of_parent_cover G hG r hr K
            {p} Y hi (by simpa using hpU) (by simp)
            (fun z hz => ⟨p,by simp,hc z hz⟩) hY hiY (by simp [hYc])
        · push Not at hc
          obtain ⟨z,hz,ez⟩ := hc
          obtain ⟨q,hq,eq⟩ := hp z hz
          have hn : p ≠ q := fun e => ez (e.symm ▸ eq)
          have huz : u ≠ z := fun e => ez (e ▸ ep)
          refine usePair u z hu hz huz ⟨p,hpU,q,hq,hn,ep,eq⟩ ?_
          intro w hw ewu ewz enu
          by_contra enz
          obtain ⟨s,hs,es⟩ := hp w hw
          have hps := compat u hu w hw ewu.symm enu p hpU ep s hs es
          have hqs := compat z hz w hw ewz.symm enz q hq eq s hs es
          exact hn (hps.trans hqs.symm)
  obtain ⟨B,T,dec,hp,hb,hle,ht,hbnd⟩ := run
  exact ⟨B,T,dec,hpin.trans hp,hb,hle,ht,(Nat.add_le_add_right (Nat.add_le_add_left hk 1) _).trans hbnd⟩

end WOWII180

#print axioms WOWII180.radius4_witnesses_of_matched_dominating_holes
#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_hole_independence_at_most_two
