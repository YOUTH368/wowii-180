/- SPDX-License-Identifier: MIT -/
import RadiusFourHall

namespace WOWII180

variable {V : Type*}

/-- Promote a root in every sink without a route to an existing root.
A mate in the same sink can then reach a root and is never itself
promoted. The chosen sets are finite; no SCC quotient is necessary. -/
theorem parent_terminal_selection [DecidableEq V]
    (L D : Finset V) (R M : V → V → Prop) (hDL : D ⊆ L)
    (hSink : ∀ S : Finset V, S.Nonempty → S ⊆ D →
      (∀ p ∈ S, ∀ q ∈ L, R p q → q ∈ S) →
      ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ M p q) :
    ∃ D' : Finset V, D' ⊆ D ∧
      (∀ p ∈ D \ D', ∃ q ∈ D', M p q) ∧
      ∀ S : Finset V, S.Nonempty → S ⊆ D' →
        ∃ p ∈ S, ∃ q ∈ L \ S, R p q := by
  classical
  let Step (p q : V) := q ∈ L ∧ R p q
  let Reach := Relation.ReflTransGen Step
  let Can (A : Finset V) (p : V) := ∃ q ∈ L \ A, Reach p q
  have mono (A B : Finset V) (h : A ⊆ B) (p : V) (hp : Can B p) : Can A p := by
    obtain ⟨q,hq,e⟩ := hp
    obtain ⟨hL,hB⟩ := Finset.mem_sdiff.mp hq
    exact ⟨q,Finset.mem_sdiff.mpr ⟨hL,fun hq => hB (h hq)⟩,e⟩
  let good (A : Finset V) : Prop :=
    ∀ p ∈ D \ A, ∃ q ∈ A, M p q ∧ Can A q
  let candidates := D.powerset.filter good
  have hn : candidates.Nonempty := ⟨D,Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),by intro p hp; exact ((Finset.mem_sdiff.mp hp).2 (Finset.mem_sdiff.mp hp).1).elim⟩⟩
  obtain ⟨A,hA,hmin⟩ := Finset.exists_min_image candidates Finset.card hn
  have hAsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
  have hgood := (Finset.mem_filter.mp hA).2
  have allCan (p : V) (hp : p ∈ L) : Can A p := by
    by_contra hbad
    let U := L.filter (fun q => ¬ Can A q)
    have hUn : U.Nonempty := ⟨p,Finset.mem_filter.mpr ⟨hp,hbad⟩⟩
    have hUA : U ⊆ A := by
      intro u hu
      obtain ⟨huL,hno⟩ := Finset.mem_filter.mp hu
      by_contra he
      exact hno ⟨u,Finset.mem_sdiff.mpr ⟨huL,he⟩,Relation.ReflTransGen.refl⟩
    let rs (u : V) := L.filter (fun v => Reach u v)
    obtain ⟨u,hu,hminU⟩ := Finset.exists_min_image U (fun u => (rs u).card) hUn
    let S := rs u
    have huS : u ∈ S := Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hu).1,Relation.ReflTransGen.refl⟩
    have hSU : S ⊆ U := by
      intro v hv
      obtain ⟨hvL,hreach⟩ := Finset.mem_filter.mp hv
      refine Finset.mem_filter.mpr ⟨hvL,?_⟩
      rintro ⟨w,hw,e⟩
      exact (Finset.mem_filter.mp hu).2 ⟨w,hw,hreach.trans e⟩
    have hClosed (v : V) (hv : v ∈ S) (w : V) (hw : w ∈ L) (e : R v w) :
        w ∈ S :=
      Finset.mem_filter.mpr ⟨hw,(Finset.mem_filter.mp hv).2.tail ⟨hw,e⟩⟩
    obtain ⟨v,hv,w,hw,hne,hM⟩ := hSink S ⟨u,huS⟩ ((hSU.trans hUA).trans hAsub) hClosed
    have hrs (z : V) (hz : z ∈ S) : rs z = S := by
      have hsub : rs z ⊆ S := by
        intro y hy
        obtain ⟨hyl,e⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨hyl,(Finset.mem_filter.mp hz).2.trans e⟩
      have hle := hminU z (hSU hz)
      exact Finset.eq_of_subset_of_card_le hsub hle
    have hwv : Reach w v := by
      have hp : v ∈ rs w := (hrs w hw).symm ▸ hv
      exact (Finset.mem_filter.mp hp).2
    let B := A.erase v
    have hBA : B ⊆ A := Finset.erase_subset _ _
    have hBsub : B ⊆ D := hBA.trans hAsub
    have hBg : good B := by
      intro z hz
      obtain ⟨hzD,hzB⟩ := Finset.mem_sdiff.mp hz
      by_cases he : z = v
      · subst z
        have hwB : w ∈ B := Finset.mem_erase.mpr ⟨hne.symm,hUA (hSU hw)⟩
        have hvL := (Finset.mem_filter.mp hv).1
        exact ⟨w,hwB,hM,v,Finset.mem_sdiff.mpr ⟨hvL,by simp [B]⟩,hwv⟩
      · have hzA : z ∉ A := fun h => hzB (Finset.mem_erase.mpr ⟨he,h⟩)
        obtain ⟨y,hy,hm,hcan⟩ := hgood z (Finset.mem_sdiff.mpr ⟨hzD,hzA⟩)
        have hyne : y ≠ v := by
          intro e
          subst y
          exact (Finset.mem_filter.mp (hSU hv)).2 hcan
        exact ⟨y,Finset.mem_erase.mpr ⟨hyne,hy⟩,hm,mono B A hBA y hcan⟩
    have hBc : B ∈ candidates :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hBsub,hBg⟩
    have hlt : B.card < A.card := Finset.card_erase_lt_of_mem (hUA (hSU hv))
    exact (Nat.not_le_of_gt hlt) (hmin B hBc)
  refine ⟨A,hAsub,fun p hp => ?_,?_⟩
  · obtain ⟨q,hq,hm,_⟩ := hgood p hp
    exact ⟨q,hq,hm⟩
  · intro S hSn hSA
    by_contra! hno
    obtain ⟨p,hp⟩ := hSn
    have hSL : S ⊆ L := (hSA.trans hAsub).trans hDL
    obtain ⟨q,hq,hr⟩ := allCan p (hSL hp)
    have reachClosed : ∀ v, Reach p v → v ∈ S := by
      intro v e
      induction e with
      | refl => exact hp
      | tail _ e ih =>
        by_contra hn
        exact hno _ ih _ (Finset.mem_sdiff.mpr ⟨e.1,hn⟩) e.2
    exact (Finset.mem_sdiff.mp hq).2 (hSA (reachClosed q hr))

/-- On a matched parent system, strict expansion is needed only on
independent unanchored pivots. A closed set that prevents descent
supplies adjacent pivots, one of which can be made an internal root. -/
theorem parent_hall_depth_with_internal_roots {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (X X0 L : Finset V) (hX0 : X0 ⊆ X)
    (m : V → V) (hinj : Set.InjOn m (X : Set V))
    (hm : ∀ x ∈ X, m x ∈ L ∧ G.Adj (m x) x)
    (hHall : ∀ H : Finset V, H.Nonempty → H ⊆ X0 → G.IsIndepSet (H : Set V) →
      H.card < (L.filter (fun p => ∃ x ∈ H, G.Adj p x)).card) :
    ∃ (f : V → V) (d : V → ℕ),
      (∀ p ∈ L, 0 < d p → f p ∈ L) ∧
      (∀ p, 0 < d p → d (f p) + 1 = d p) ∧
      (∀ x ∈ X, 0 < d (m x) → G.Adj (f (m x)) x) ∧
      ∀ x ∈ X, d (m x) = 0 → x ∈ X0 → ∃ y ∈ X0, 0 < d (m y) ∧ G.Adj x y := by
  classical
  let D := X0.image m
  let R (p q : V) := ∃ x ∈ X0, m x = p ∧ G.Adj q x
  let M (p q : V) := ∃ x ∈ X0, ∃ y ∈ X0, m x = p ∧ m y = q ∧ G.Adj x y
  have hDL : D ⊆ L := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    exact (hm x (hX0 hx)).1
  have sink (S : Finset V) (hsn : S.Nonempty) (hsD : S ⊆ D)
      (closed : ∀ p ∈ S, ∀ q ∈ L, R p q → q ∈ S) :
      ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ M p q := by
    let H := X0.filter (fun x => m x ∈ S)
    have hHS : H.image m = S := by
      ext p
      constructor
      · intro hp
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
        exact (Finset.mem_filter.mp hx).2
      · intro hp
        obtain ⟨x,hx,he⟩ := Finset.mem_image.mp (hsD hp)
        exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,he.symm ▸ hp⟩,he⟩
    have hHn : H.Nonempty := by
      obtain ⟨p,hp⟩ := hsn
      have hp' : p ∈ H.image m := hHS.symm ▸ hp
      obtain ⟨x,hx,_⟩ := Finset.mem_image.mp hp'
      exact ⟨x,hx⟩
    have hiH : Set.InjOn m (H : Set V) := fun _ hx _ hy e =>
      hinj (hX0 (Finset.mem_filter.mp hx).1) (hX0 (Finset.mem_filter.mp hy).1) e
    have hc : H.card = S.card := by rw [← hHS,Finset.card_image_of_injOn hiH]
    have hsub : L.filter (fun p => ∃ x ∈ H, G.Adj p x) ⊆ S := by
      intro p hp
      obtain ⟨hpL,x,hx,e⟩ := Finset.mem_filter.mp hp
      obtain ⟨hx0,hxs⟩ := Finset.mem_filter.mp hx
      exact closed (m x) hxs p hpL ⟨x,hx0,rfl,e⟩
    by_contra! hn
    have hInd : G.IsIndepSet (H : Set V) := by
      intro x hx y hy hne e
      obtain ⟨hx0,hxs⟩ := Finset.mem_filter.mp hx
      obtain ⟨hy0,hys⟩ := Finset.mem_filter.mp hy
      exact hn (m x) hxs (m y) hys (fun eq => hne (hiH hx hy eq)) ⟨x,hx0,y,hy0,rfl,rfl,e⟩
    have hlt := hHall H hHn (Finset.filter_subset _ _) hInd
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨D',hDD,hmate,hexit⟩ := parent_terminal_selection L D R M hDL sink
  obtain ⟨f,d,hz,hd,hf⟩ := parent_exit_depth L D' R hexit
  refine ⟨f,d,(fun p hp hp' => (hf p hp hp').1),hd,?_,?_⟩
  · intro x hx hd'
    obtain ⟨y,hy,hm',e⟩ := (hf (m x) (hm x hx).1 hd').2
    have he : y = x := hinj (hX0 hy) hx hm'
    exact he ▸ e
  · intro x hx hzero hx0
    have hx' : m x ∈ D \ D' :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem m hx0,(hz (m x) (hm x hx).1).mp hzero⟩
    obtain ⟨q,hq,u,hu,y,hy,eu,ey,e⟩ := hmate (m x) hx'
    have hux : u = x := hinj (hX0 hu) hx eu
    have hypos : 0 < d (m y) := by
      apply Nat.pos_of_ne_zero
      intro h
      exact (hz (m y) (hm y (hX0 hy)).1).mp h (ey.symm ▸ hq)
    exact ⟨y,hy,hypos,hux ▸ e⟩

end WOWII180

#print axioms WOWII180.parent_terminal_selection

#print axioms WOWII180.parent_hall_depth_with_internal_roots
