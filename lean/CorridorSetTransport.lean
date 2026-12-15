/- SPDX-License-Identifier: MIT -/
import CorridorSplitIso

namespace WOWII180
open SimpleGraph

variable {V W : Type*}

/-- An independent set can be transported without losing any vertices
through a graph isomorphism. -/
theorem iso_finite_indep_image {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (I : Finset V) (hI : G.IsIndepSet (I : Set V)) :
    H.IsIndepSet ((I.map e.toEquiv.toEmbedding : Finset W) : Set W) := by
  intro x hx y hy hne hxy
  obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp (show x ∈ I.map e.toEquiv.toEmbedding from hx)
  obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp (show y ∈ I.map e.toEquiv.toEmbedding from hy)
  exact hI ha hb (fun h => hne (congrArg e h)) (e.map_rel_iff.mp hxy)

/-- A two-coloring of an induced finite subgraph transports through a
graph isomorphism, using the inverse to read the old colors. -/
theorem iso_finite_bipartite_image {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (B : Finset V) (hB : (G.induce (B : Set V)).IsBipartite) :
    (H.induce ((B.map e.toEquiv.toEmbedding : Finset W) : Set W)).IsBipartite := by
  have hmem (x : W) (hx : x ∈ B.map e.toEquiv.toEmbedding) : e.symm x ∈ B := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
    simpa using ha
  obtain ⟨c,hc⟩ := hB
  refine ⟨fun x => c ⟨e.symm x.val,hmem x.val x.property⟩,?_⟩
  intro x y hxy
  apply hc
  change G.Adj (e.symm x.val) (e.symm y.val)
  exact e.symm.map_rel_iff.mpr hxy

/-- Pull an independent set of the longer corridor back, losing at most
one vertex per two-edge extension. -/
theorem corridor_indep_pullback_two [Fintype V] (G : SimpleGraph V) (u v : V) (n : ℕ)
    (huv : u ≠ v) (J : Finset (V ⊕ Fin (n+2+1)))
    (hJ : (corridor G u v (n+2)).IsIndepSet (J : Set (V ⊕ Fin (n+2+1)))) :
    ∃ I : Finset (V ⊕ Fin (n+1)),
      (corridor G u v n).IsIndepSet (I : Set (V ⊕ Fin (n+1))) ∧ J.card ≤ I.card+1 := by
  classical
  let e := corridorSplitIso G u v n huv
  let J' := J.map e.symm.toEquiv.toEmbedding
  have hJ' := iso_finite_indep_image e.symm J hJ
  obtain ⟨I,hI,hc⟩ := twiceSplit_independent_upper (corridor G u v n)
    (.inl u) (.inr ⟨0,by omega⟩) J' hJ'
  exact ⟨I,hI,by simpa [J'] using hc⟩

/-- Extend an induced bipartite vertex set by two positions of the
longer corridor, preserving its two-colorability. -/
theorem corridor_bipartite_lift_two (G : SimpleGraph V) (u v : V) (n : ℕ)
    (huv : u ≠ v) (B : Finset (V ⊕ Fin (n+1)))
    (hB : ((corridor G u v n).induce (B : Set (V ⊕ Fin (n+1)))).IsBipartite) :
    ∃ D : Finset (V ⊕ Fin (n+2+1)),
      ((corridor G u v (n+2)).induce (D : Set (V ⊕ Fin (n+2+1)))).IsBipartite ∧
      D.card = B.card+2 := by
  classical
  have hEdge : (corridor G u v n).Adj (.inl u) (.inr ⟨0,by omega⟩) :=
    Or.inl ⟨rfl,rfl⟩
  obtain ⟨D,hD,hc⟩ := twiceSplit_bipartite_lift (corridor G u v n) _ _ hEdge B hB
  let e := corridorSplitIso G u v n huv
  exact ⟨D.map e.toEquiv.toEmbedding,iso_finite_bipartite_image e D hD,
    (Finset.card_map _).trans hc⟩

/-- The +4 extension loses at most two independent vertices on
pullback and gains four bipartite vertices on lifting. -/
theorem corridor_indep_pullback_four [Fintype V] (G : SimpleGraph V) (u v : V) (n : ℕ)
    (huv : u ≠ v) (J : Finset (V ⊕ Fin (n+4+1)))
    (hJ : (corridor G u v (n+4)).IsIndepSet (J : Set (V ⊕ Fin (n+4+1)))) :
    ∃ I : Finset (V ⊕ Fin (n+1)),
      (corridor G u v n).IsIndepSet (I : Set (V ⊕ Fin (n+1))) ∧ J.card ≤ I.card+2 := by
  obtain ⟨I,hI,hc⟩ := corridor_indep_pullback_two G u v (n+2) huv J hJ
  obtain ⟨A,hA,hca⟩ := corridor_indep_pullback_two G u v n huv I hI
  exact ⟨A,hA,by omega⟩

theorem corridor_bipartite_lift_four (G : SimpleGraph V) (u v : V) (n : ℕ)
    (huv : u ≠ v) (B : Finset (V ⊕ Fin (n+1)))
    (hB : ((corridor G u v n).induce (B : Set (V ⊕ Fin (n+1)))).IsBipartite) :
    ∃ D : Finset (V ⊕ Fin (n+4+1)),
      ((corridor G u v (n+4)).induce (D : Set (V ⊕ Fin (n+4+1)))).IsBipartite ∧
      D.card = B.card+4 := by
  obtain ⟨D,hD,hc⟩ := corridor_bipartite_lift_two G u v n huv B hB
  obtain ⟨A,hA,hca⟩ := corridor_bipartite_lift_two G u v (n+2) huv D hD
  exact ⟨A,hA,by omega⟩

end WOWII180

#print axioms WOWII180.corridor_indep_pullback_four
#print axioms WOWII180.corridor_bipartite_lift_four
