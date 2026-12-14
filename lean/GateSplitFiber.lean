/- SPDX-License-Identifier: MIT -/
import GateMetric

namespace WOWII180
open SimpleGraph

variable {V K : Type*}

/-- Splitting an edge across two gates leaves all distances inside a
single fiber unchanged. No bipartiteness assumption is needed. -/
theorem twiceSplit_dist_eq_of_same_gate
    (G : SimpleGraph V) (u v : V) (g : V → K) (s : K → V)
    (e : G.Adj u v) (hd : g u ≠ g v)
    (hG : G.Connected) (hH : (twiceSplit G u v).Connected)
    (cross : ∀ a b, G.Adj a b → g a ≠ g b → a = s (g a) ∧ b = s (g b))
    {x y : V} (hxy : g x = g y) :
    (twiceSplit G u v).dist (.inl x) (.inl y) = G.dist x y := by
  classical
  let k := g x
  let r : V → V := fun a => if g a = k then a else s k
  have hx : g x = k := rfl
  have hy : g y = k := hxy.symm
  have hrx : r x = x := if_pos hx
  have hry : r y = y := if_pos hy
  have hu : r u = s k := by
    by_cases h : g u = k
    · simp only [r, h, if_true]
      exact (cross u v e hd).1.trans (congrArg s h)
    · simp [r,h]
  have hv : r v = s k := by
    by_cases h : g v = k
    · simp only [r, h, if_true]
      exact (cross u v e hd).2.trans (congrArg s h)
    · simp [r,h]
  have edge (a b : V) (ab : G.Adj a b) :
      r a = r b ∨ (g a = k ∧ g b = k) := by
    by_cases ha : g a = k <;> by_cases hb : g b = k
    · exact Or.inr ⟨ha,hb⟩
    · have hne : g a ≠ g b := fun h => hb (h.symm.trans ha)
      have hs := (cross a b ab hne).1.trans (congrArg s ha)
      exact Or.inl (by simp [r,hb,hs])
    · have hne : g a ≠ g b := fun h => ha (h.trans hb)
      have hs := (cross a b ab hne).2.trans (congrArg s hb)
      exact Or.inl (by simp [r,ha,hs])
    · exact Or.inl (by simp [r,ha,hb])
  have forward (a b : V) (ab : G.Adj a b) :
      (Sum.inl (r a) : V ⊕ Bool) = .inl (r b) ∨
      (twiceSplit G u v).Adj (.inl (r a)) (.inl (r b)) := by
    rcases edge a b ab with h | ⟨ha,hb⟩
    · exact Or.inl (congrArg Sum.inl h)
    · right
      simp only [r,ha,hb,if_true]
      change G.Adj a b ∧ ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u))
      refine ⟨ab, ?_⟩
      rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
      · exact hd (ha.trans hb.symm)
      · exact hd (hb.trans ha.symm)
  let back : V ⊕ Bool → V := Sum.elim r (fun _ => s k)
  have backward (a b : V ⊕ Bool) (ab : (twiceSplit G u v).Adj a b) :
      back a = back b ∨ G.Adj (back a) (back b) := by
    rcases a with a | a <;> rcases b with b | b
    · change G.Adj a b ∧ _ at ab
      rcases edge a b ab.1 with h | ⟨ha,hb⟩
      · exact Or.inl h
      · exact Or.inr (by simpa [back,r,ha,hb] using ab.1)
    · change a = (if b then v else u) at ab
      subst a
      left
      change r (if b then v else u) = s k
      cases b
      · exact hu
      · exact hv
    · change b = (if a then v else u) at ab
      subst b
      left
      change s k = r (if a then v else u)
      cases a
      · exact hu.symm
      · exact hv.symm
    · exact Or.inl rfl
  apply le_antisymm
  · simpa only [hrx,hry] using dist_le_of_weak_graph_map G (twiceSplit G u v)
      (fun a => Sum.inl (r a)) hH forward (hG x y)
  · simpa only [back, Sum.elim_inl, hrx,hry] using
      dist_le_of_weak_graph_map (twiceSplit G u v) G back hG backward
        (hH (.inl x) (.inl y))

/-- Extend gate labels by giving the two new vertices singleton fibers. -/
def twiceSplitGateMap (g : V → K) : V ⊕ Bool → K ⊕ Bool :=
  Sum.map g id

/-- The core hom extends across the two matching subdivisions. -/
def twiceSplitGateHom (G : SimpleGraph V) (B : SimpleGraph K)
    (g : V → K) (s : B →g G) (hs : ∀ k, g (s k) = k) (u v : V)
    (hu : s (g u) = u) (hv : s (g v) = v) :
    twiceSplit B (g u) (g v) →g twiceSplit G u v where
  toFun := Sum.map s id
  map_rel' := by
    intro a b ab
    rcases a with a | a <;> rcases b with b | b
    · change B.Adj a b ∧ ¬ ((a = g u ∧ b = g v) ∨ (a = g v ∧ b = g u)) at ab
      change G.Adj (s a) (s b) ∧ ¬ ((s a = u ∧ s b = v) ∨ (s a = v ∧ s b = u))
      refine ⟨s.map_rel ab.1, fun h => ab.2 ?_⟩
      rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · exact Or.inl ⟨(hs a).symm.trans (congrArg g h₁), (hs b).symm.trans (congrArg g h₂)⟩
      · exact Or.inr ⟨(hs a).symm.trans (congrArg g h₁), (hs b).symm.trans (congrArg g h₂)⟩
    · change a = (if b then g v else g u) at ab
      change s a = (if b then v else u)
      cases b <;> simp_all
    · change b = (if a then g v else g u) at ab
      change s b = (if a then v else u)
      cases a <;> simp_all
    · exact ab

/-- Crossing edges after subdivision still join the supplied gates and
map to edges in the subdivided core. -/
theorem twiceSplit_cross_gates (G : SimpleGraph V) (B : SimpleGraph K)
    (g : V → K) (s : B →g G) (hs : ∀ k, g (s k) = k) (u v : V)
    (hu : s (g u) = u) (hv : s (g v) = v)
    (cross : ∀ a b, G.Adj a b → g a ≠ g b →
      a = s (g a) ∧ b = s (g b) ∧ B.Adj (g a) (g b))
    {a b : V ⊕ Bool} (ab : (twiceSplit G u v).Adj a b)
    (hab : twiceSplitGateMap g a ≠ twiceSplitGateMap g b) :
    a = twiceSplitGateHom G B g s hs u v hu hv (twiceSplitGateMap g a) ∧
    b = twiceSplitGateHom G B g s hs u v hu hv (twiceSplitGateMap g b) ∧
    (twiceSplit B (g u) (g v)).Adj (twiceSplitGateMap g a) (twiceSplitGateMap g b) := by
  rcases a with a | a <;> rcases b with b | b
  · change G.Adj a b ∧ ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u)) at ab
    obtain ⟨ha,hb,hc⟩ := cross a b ab.1 (fun h => hab (congrArg Sum.inl h))
    refine ⟨congrArg Sum.inl ha,congrArg Sum.inl hb,hc, fun h => ab.2 ?_⟩
    rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact Or.inl ⟨ha.trans ((congrArg s h₁).trans hu), hb.trans ((congrArg s h₂).trans hv)⟩
    · exact Or.inr ⟨ha.trans ((congrArg s h₁).trans hv), hb.trans ((congrArg s h₂).trans hu)⟩
  · change a = (if b then v else u) at ab
    subst a
    cases b
    · exact ⟨congrArg Sum.inl hu.symm,rfl,rfl⟩
    · exact ⟨congrArg Sum.inl hv.symm,rfl,rfl⟩
  · change b = (if a then v else u) at ab
    subst b
    cases a
    · exact ⟨rfl,congrArg Sum.inl hu.symm,rfl⟩
    · exact ⟨rfl,congrArg Sum.inl hv.symm,rfl⟩
  · exact ⟨rfl,rfl,ab⟩

variable [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]

/-- Subdivision along an edge of a bipartite gated core preserves #180
witnesses in the whole graph, even with nonbipartite fibers. -/
theorem twiceSplit_transfer_of_separated_bipartite_gates
    (G : SimpleGraph V) (B : SimpleGraph K) (g : V → K) (s : B →g G)
    (hs : ∀ k, g (s k) = k) (u v : V) (e : G.Adj u v)
    (eB : B.Adj (g u) (g v)) (hG : G.Connected) (hB : B.Connected)
    (bB : B.IsBipartite)
    (cross : ∀ a b, G.Adj a b → g a ≠ g b →
      a = s (g a) ∧ b = s (g b) ∧ B.Adj (g a) (g b))
    (w : subdivisionWitnesses G) : subdivisionWitnesses (twiceSplit G u v) := by
  classical
  let H := twiceSplit G u v
  let C := twiceSplit B (g u) (g v)
  have hcG : H.Connected := by
    obtain ⟨T,hTG,hT⟩ := hG.exists_isTree_le
    obtain ⟨_,_,hl,ht,_⟩ := twiceSplit_spanning_tree_leaf_lift G u v e T hTG hT
    exact ht.1.mono hl
  have hcB : C.Connected := by
    obtain ⟨T,hTB,hT⟩ := hB.exists_isTree_le
    obtain ⟨_,_,hl,ht,_⟩ :=
      twiceSplit_spanning_tree_leaf_lift B (g u) (g v) eB T hTB hT
    exact ht.1.mono hl
  have hu : s (g u) = u := (cross u v e eB.ne).1.symm
  have hv : s (g v) = v := (cross u v e eB.ne).2.1.symm
  let σ := twiceSplitGateHom G B g s hs u v hu hv
  let o : V → Nat := fun x => G.dist (s (g x)) x
  have same (x y : V) (h : g x = g y) : H.dist (.inl x) (.inl y) = G.dist x y :=
    twiceSplit_dist_eq_of_same_gate G u v g s e eB.ne hG hcG
      (fun a b ab h => ⟨(cross a b ab h).1,(cross a b ab h).2.1⟩) h
  have old (x y : V) (h : g x ≠ g y) :
      G.dist x y = B.dist (g x) (g y) + (o x + o y) := by
    rw [dist_eq_add_of_separated_gates G B g s hG hB cross h]
    rw [SimpleGraph.dist_comm (u := x) (v := s (g x))]
    simp only [o]
    omega
  have new (x y : V) (h : g x ≠ g y) :
      H.dist (.inl x) (.inl y) = C.dist (.inl (g x)) (.inl (g y)) + (o x + o y) := by
    have hd := dist_eq_add_of_separated_gates H C (twiceSplitGateMap g) σ hcG hcB
      (fun _ _ ab hab => twiceSplit_cross_gates G B g s hs u v hu hv cross ab hab)
      (x := .inl x) (y := .inl y) (fun hh => h (Sum.inl.inj hh))
    change H.dist (.inl x) (.inl y) = H.dist (.inl x) (.inl (s (g x))) +
      C.dist (.inl (g x)) (.inl (g y)) + H.dist (.inl (s (g y))) (.inl y) at hd
    rw [hd, same x (s (g x)) (hs _).symm, same (s (g y)) y (hs _),
      SimpleGraph.dist_comm (u := x) (v := s (g x))]
    simp only [o]
    omega
  have prox (k : K) (x : V) : G.dist (s k) x = B.dist k (g x) + o x := by
    by_cases he : k = g x
    · subst k
      simp [o]
    · have hh : g (s k) ≠ g x := by rwa [hs]
      have h := old (s k) x hh
      simpa [o,hs] using h
  have hp (b : Bool) (x : V) :
      G.dist (twiceSplitProjection u v (.inr b)) x =
      B.dist (twiceSplitProjection (g u) (g v) (.inr b)) (g x) + o x := by
    cases b
    · simpa only [twiceSplitProjection,hv] using prox (g v) x
    · simpa only [twiceSplitProjection,hu] using prox (g u) x
  have flag (b : Bool) (x : V) : H.dist (.inr b) (.inl x) =
      C.dist (.inr b) (.inl (g x)) + o x := by
    have hd := dist_eq_add_of_separated_gates H C (twiceSplitGateMap g) σ hcG hcB
      (fun _ _ ab hab => twiceSplit_cross_gates G B g s hs u v hu hv cross ab hab)
      (x := .inr b) (y := .inl x) (by simp [twiceSplitGateMap])
    change H.dist (.inr b) (.inl x) = H.dist (.inr b) (.inr b) +
      C.dist (.inr b) (.inl (g x)) + H.dist (.inl (s (g x))) (.inl x) at hd
    simpa [o, same (s (g x)) x (hs _)] using hd
  obtain ⟨p,q⟩ := twiceSplit_parity_of_gate_distances G B u v g o eB hB bB
    same old new hp flag
  exact twiceSplit_transfer_of_parity G u v e w (twiceSplitProjection u v) p q

end WOWII180

#print axioms WOWII180.twiceSplit_dist_eq_of_same_gate

#print axioms WOWII180.twiceSplit_cross_gates

#print axioms WOWII180.twiceSplit_transfer_of_separated_bipartite_gates
