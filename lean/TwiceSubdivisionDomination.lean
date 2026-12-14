/- SPDX-License-Identifier: MIT -/
import TwiceSubdivisionTransfer

namespace WOWII180
open SimpleGraph

variable {V : Type*} [DecidableEq V]

/-- Replace each removed old edge on a walk by the three-edge detour. -/
private theorem twiceSplit_old_reach
    (G : SimpleGraph V) (u v : V) (D : Finset V) (E : Finset (V ⊕ Bool))
    (hE : ∀ x ∈ D, Sum.inl x ∈ E)
    (hDetour : u ∈ D → v ∈ D → Sum.inr false ∈ E ∧ Sum.inr true ∈ E)
    (x y : (D : Set V)) (h : (G.induce (D : Set V)).Reachable x y) :
    ((twiceSplit G u v).induce (E : Set (V ⊕ Bool))).Reachable
      ⟨Sum.inl x.1,hE _ x.2⟩ ⟨Sum.inl y.1,hE _ y.2⟩ := by
  classical
  let K := (twiceSplit G u v).induce (E : Set (V ⊕ Bool))
  let f : {x : V // x ∈ D} → {x : V ⊕ Bool // x ∈ E} := fun z => ⟨.inl z.1,hE _ z.2⟩
  have step (a b : (D : Set V)) (e : (G.induce (D : Set V)).Adj a b) :
      K.Reachable (f a) (f b) := by
    by_cases hn : (a.1 = u ∧ b.1 = v) ∨ (a.1 = v ∧ b.1 = u)
    · have chain (hu : u ∈ D) (hv : v ∈ D) :
          K.Reachable (f ⟨u,hu⟩) (f ⟨v,hv⟩) := by
        obtain ⟨ha,hb⟩ := hDetour hu hv
        let a' : (E : Set (V ⊕ Bool)) := ⟨.inr false,ha⟩
        let b' : (E : Set (V ⊕ Bool)) := ⟨.inr true,hb⟩
        have e1 : K.Adj (f ⟨u,hu⟩) a' := by rfl
        have e2 : K.Adj a' b' := by change false ≠ true; decide
        have e3 : K.Adj b' (f ⟨v,hv⟩) := by rfl
        exact e1.reachable.trans (e2.reachable.trans e3.reachable)
      obtain ⟨a,ha⟩ := a
      obtain ⟨b,hb⟩ := b
      rcases hn with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact chain ha hb
      · exact (chain hb ha).symm
    · have he : K.Adj (f a) (f b) := ⟨e,hn⟩
      exact he.reachable
  change K.Reachable (f x) (f y)
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Reachable.rfl
  | cons e _ ih => exact (step _ _ e).trans ih

/-- The connected domination number can grow by at most two when an
edge is replaced by a path of length three. -/
theorem twiceSplit_connected_dominating_lift
    (G : SimpleGraph V) (u v : V)
    (D : Finset V) (hD : IsConnectedDominating G (D : Set V)) :
    ∃ E : Finset (V ⊕ Bool), IsConnectedDominating (twiceSplit G u v) (E : Set (V ⊕ Bool)) ∧
      E.card = D.card + 2 := by
  classical
  let H := twiceSplit G u v
  have inside (E : Finset (V ⊕ Bool)) (hOld : ∀ x ∈ D, Sum.inl x ∈ E)
      (hDetour : u ∈ D → v ∈ D → Sum.inr false ∈ E ∧ Sum.inr true ∈ E)
      (hExtra : ∀ y : (E : Set (V ⊕ Bool)), ∃ (d : V) (hd : d ∈ D),
        (H.induce (E : Set (V ⊕ Bool))).Reachable y ⟨Sum.inl d,hOld d hd⟩) :
      (H.induce (E : Set (V ⊕ Bool))).Connected := by
    obtain ⟨d⟩ := hD.1.nonempty
    let z : (E : Set (V ⊕ Bool)) := ⟨.inl d.1,hOld _ d.2⟩
    have : Nonempty (E : Set (V ⊕ Bool)) := ⟨z⟩
    refine SimpleGraph.Connected.mk (fun a b => ?_)
    obtain ⟨p,hp,hap⟩ := hExtra a
    obtain ⟨q,hq,hbq⟩ := hExtra b
    exact hap.trans ((twiceSplit_old_reach G u v D E hOld hDetour ⟨p,hp⟩ ⟨q,hq⟩
      (hD.1 _ _)).trans hbq.symm)
  by_cases h : u ∈ D ∨ v ∈ D
  · let E := D.disjSum (Finset.univ : Finset Bool)
    have hOld (x : V) (hx : x ∈ D) : Sum.inl x ∈ E := by simpa [E] using hx
    have hNew (b : Bool) : Sum.inr b ∈ E := by simp [E]
    refine ⟨E,⟨inside E hOld (fun _ _ => ⟨hNew false,hNew true⟩) ?_,?_⟩,by simp [E,Finset.card_disjSum]⟩
    · intro y
      obtain ⟨y,hy⟩ := y
      cases y with
      | inl x =>
        have hx : x ∈ D := by simpa [E] using hy
        exact ⟨x,hx,Reachable.rfl⟩
      | inr b =>
        let a : (E : Set (V ⊕ Bool)) := ⟨.inr false,hNew false⟩
        let t : (E : Set (V ⊕ Bool)) := ⟨.inr true,hNew true⟩
        have et : (H.induce (E : Set (V ⊕ Bool))).Adj a t := by change false ≠ true; decide
        rcases h with hu | hv
        · have eu : (H.induce (E : Set (V ⊕ Bool))).Adj a ⟨.inl u,hOld u hu⟩ := by rfl
          cases b
          · exact ⟨u,hu,eu.reachable⟩
          · exact ⟨u,hu,et.symm.reachable.trans eu.reachable⟩
        · have ev : (H.induce (E : Set (V ⊕ Bool))).Adj t ⟨.inl v,hOld v hv⟩ := by rfl
          cases b
          · exact ⟨v,hv,et.reachable.trans ev.reachable⟩
          · exact ⟨v,hv,ev.reachable⟩
    · intro z
      cases z with
      | inr b => exact Or.inl (hNew b)
      | inl x =>
        rcases hD.2 x with hx | ⟨y,hy,eyx⟩
        · exact Or.inl (hOld x hx)
        by_cases hb : (y = u ∧ x = v) ∨ (y = v ∧ x = u)
        · rcases hb with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · exact Or.inr ⟨.inr true,hNew true,by rfl⟩
          · exact Or.inr ⟨.inr false,hNew false,by rfl⟩
        · exact Or.inr ⟨.inl y,hOld y hy,⟨eyx,hb⟩⟩
  · have hu : u ∉ D := fun hu => h (Or.inl hu)
    have hv : v ∉ D := fun hv => h (Or.inr hv)
    let E := (insert u D).disjSum ({false} : Finset Bool)
    have hOld (x : V) (hx : x ∈ D) : Sum.inl x ∈ E := by simp [E,hx]
    have hp : Sum.inl u ∈ E := by simp [E]
    have hq : Sum.inr false ∈ E := by simp [E]
    obtain ⟨d,hd,edu⟩ := (hD.2 u).resolve_left hu
    have ed : H.Adj (.inl d) (.inl u) :=
      ⟨edu,fun hbad => hbad.elim (fun hh => hu (hh.1 ▸ hd)) (fun hh => hv (hh.1 ▸ hd))⟩
    have ed' : (H.induce (E : Set (V ⊕ Bool))).Adj ⟨.inl d,hOld d hd⟩ ⟨.inl u,hp⟩ := ed
    have eq' : (H.induce (E : Set (V ⊕ Bool))).Adj ⟨.inl u,hp⟩ ⟨.inr false,hq⟩ := by rfl
    refine ⟨E,⟨inside E hOld (fun hu' _ => (hu hu').elim) ?_,?_⟩,?_⟩
    · intro y
      obtain ⟨y,hy⟩ := y
      cases y with
      | inl x =>
        have hx : x = u ∨ x ∈ D := by simpa [E] using hy
        rcases hx with rfl | hx
        · exact ⟨d,hd,ed'.symm.reachable⟩
        · exact ⟨x,hx,Reachable.rfl⟩
      | inr b =>
        have hb : b = false := by simpa [E] using hy
        subst b
        exact ⟨d,hd,eq'.symm.reachable.trans ed'.symm.reachable⟩
    · intro z
      cases z with
      | inr b =>
        cases b
        · exact Or.inl hq
        · exact Or.inr ⟨.inr false,hq,by change false ≠ true; decide⟩
      | inl x =>
        rcases hD.2 x with hx | ⟨y,hy,ey⟩
        · exact Or.inl (hOld x hx)
        · exact Or.inr ⟨.inl y,hOld y hy,ey,fun hb =>
            hb.elim (fun hh => hu (hh.1 ▸ hy)) (fun hh => hv (hh.1 ▸ hy))⟩
    · rw [Finset.card_disjSum,Finset.card_insert_of_notMem hu,Finset.card_singleton]


variable [Fintype V]

/-- The number of leaves certified by an old connected dominating set
is preserved by the twice-split construction. -/
theorem twiceSplit_leaves_of_connected_dominating
    (G : SimpleGraph V) (u v : V) (D : Finset V)
    (hD : IsConnectedDominating G (D : Set V)) :
    ∃ (T : SimpleGraph (V ⊕ Bool)) (_ : DecidableRel T.Adj),
      T ≤ twiceSplit G u v ∧ T.IsTree ∧
      Fintype.card V - D.card ≤
        ((Finset.univ : Finset (V ⊕ Bool)).filter (fun w => T.degree w = 1)).card := by
  classical
  obtain ⟨E,hE,hc⟩ := twiceSplit_connected_dominating_lift G u v D hD
  obtain ⟨T,dec,hT,ht,hL⟩ := spanning_tree_leaf_card_ge_compl (twiceSplit G u v) E hE
  refine ⟨T,dec,hT,ht,?_⟩
  rw [Fintype.card_sum,Fintype.card_bool,hc] at hL
  omega

end WOWII180

#print axioms WOWII180.twiceSplit_connected_dominating_lift
#print axioms WOWII180.twiceSplit_leaves_of_connected_dominating
