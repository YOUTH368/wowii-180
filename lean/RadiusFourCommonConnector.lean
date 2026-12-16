/- SPDX-License-Identifier: MIT -/
import RadiusFourPivotBridge

namespace WOWII180
open SimpleGraph

variable {V : Type*} [Fintype V] [Nontrivial V] [DecidableEq V]

/-- A single connector can serve many pivots. Keep the parents assigned
to D, and attach all pivots in X \ D through a common connector. -/
theorem conjecture180_witnesses_of_common_pivot_connector
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I X Y D O : Finset V) (w : V) (m : V → V)
    (hI : G.IsIndepSet (I : Set V))
    (hY : Y ⊆ radius4W G r I) (hiY : G.IsIndepSet (Y : Set V))
    (cover : ∀ v ∈ radius4W G r I, v ∈ X ∨ ∃ x ∈ X, G.Adj x v)
    (hD : D ⊆ X) (hO : O ⊆ radius4U G r I)
    (pay : ∀ p ∈ O, ∃ x ∈ X, G.Adj x p)
    (live : (radius4U G r I \ O).Nonempty)
    (matchEdge : ∀ x ∈ D, m x ∈ radius4U G r I \ O ∧ G.Adj (m x) x)
    (link : ∀ x ∈ X \ D, G.Adj x w)
    (anchor : (∃ x ∈ D, G.Adj w x) ∨
      (∃ p ∈ radius4Q G r I ∪ radius4J G r I ∪ D.image m, G.Adj p w))
    (cost : D.card + X.card + 1 ≤ Y.card + O.card) :
    RadiusFourWitnesses G r I := by
  classical
  let F := insert w X
  let P := D.image m
  have hP : P ⊆ radius4U G r I \ O := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    exact (matchEdge x hx).1
  have memP (x : V) (hx : x ∈ D) :
      m x ∈ radius4Q G r I ∪ radius4J G r I ∪ P :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)
  let wf : (F : Set V) := ⟨w,Finset.mem_insert_self _ _⟩
  have supportW : ∃ a : (F : Set V), (G.induce (F : Set V)).Reachable wf a ∧
      ∃ p ∈ radius4Q G r I ∪ radius4J G r I ∪ P, G.Adj p a.1 := by
    rcases anchor with ⟨x,hx,ex⟩ | ⟨p,hp,ep⟩
    · let a : (F : Set V) := ⟨x,Finset.mem_insert_of_mem (hD hx)⟩
      have e : (G.induce (F : Set V)).Adj wf a := ex
      exact ⟨a,e.reachable,m x,memP x hx,(matchEdge x hx).2⟩
    · exact ⟨wf,Reachable.rfl,p,hp,ep⟩
  have hcP : P.card ≤ D.card := Finset.card_image_le
  have hcF : F.card ≤ X.card + 1 := Finset.card_insert_le _ _
  refine conjecture180_witnesses_of_dist_le_four_of_repair_or_root_mem
    G hG r hr I O P F Y hI hO hP ?_ (fun _ => live) ?_ ?_ hY hiY (by omega)
  · intro p hp
    obtain ⟨x,hx,e⟩ := pay p hp
    exact ⟨x,Finset.mem_insert_of_mem hx,e⟩
  · intro a
    by_cases ha : a.1 ∈ D
    · exact ⟨a,Reachable.rfl,m a.1,memP a.1 ha,(matchEdge a.1 ha).2⟩
    · obtain ⟨b,hb,p,hp,ep⟩ := supportW
      refine ⟨b,?_ ,p,hp,ep⟩
      rcases Finset.mem_insert.mp (show a.1 ∈ F from a.2) with eq | hx
      · have hw : a = wf := Subtype.ext eq
        exact hw ▸ hb
      · have e : (G.induce (F : Set V)).Adj a wf := link _ (Finset.mem_sdiff.mpr ⟨hx,ha⟩)
        exact e.reachable.trans hb
  · intro v hv
    rcases cover v hv with hvX | ⟨x,hx,e⟩
    · exact Or.inl (Finset.mem_insert_of_mem hvX)
    · exact Or.inr ⟨x,Finset.mem_union_right _ (Finset.mem_insert_of_mem hx),e⟩

/-- With distinct assigned parents, sharing one connector across k
pivots saves 2k - 1 in the twice-pivot witness budget. -/
theorem conjecture180_witnesses_of_common_connector_with_distinct_parents
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I X Y D : Finset V) (w : V) (m : V → V)
    (hI : G.IsIndepSet (I : Set V))
    (hY : Y ⊆ radius4W G r I) (hiY : G.IsIndepSet (Y : Set V))
    (cover : ∀ v ∈ radius4W G r I, v ∈ X ∨ ∃ x ∈ X, G.Adj x v)
    (hD : D ⊆ X) (nonempty : D.Nonempty) (injective : Set.InjOn m (X : Set V))
    (matchEdge : ∀ x ∈ X, m x ∈ radius4U G r I ∧ G.Adj (m x) x)
    (link : ∀ x ∈ X \ D, G.Adj x w)
    (anchor : (∃ x ∈ D, G.Adj w x) ∨
      (∃ p ∈ radius4Q G r I ∪ radius4J G r I ∪ D.image m, G.Adj p w))
    (cost : X.card + X.card + 1 ≤ Y.card + (X \ D).card + (X \ D).card) :
    RadiusFourWitnesses G r I := by
  classical
  let O := (X \ D).image m
  have retained (x : V) (hx : x ∈ D) : m x ∈ radius4U G r I \ O := by
    refine Finset.mem_sdiff.mpr ⟨(matchEdge x (hD hx)).1,?_⟩
    intro hp
    obtain ⟨y,hy,e⟩ := Finset.mem_image.mp hp
    obtain ⟨hyX,hyD⟩ := Finset.mem_sdiff.mp hy
    exact hyD (injective hyX (hD hx) e ▸ hx)
  have hO : O ⊆ radius4U G r I := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    exact (matchEdge x (Finset.mem_sdiff.mp hx).1).1
  have pay : ∀ p ∈ O, ∃ x ∈ X, G.Adj x p := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    have h := (Finset.mem_sdiff.mp hx).1
    exact ⟨x,h,(matchEdge x h).2.symm⟩
  obtain ⟨a,ha⟩ := nonempty
  refine conjecture180_witnesses_of_common_pivot_connector G hG r hr I X Y D O w m
    hI hY hiY cover hD hO pay ⟨m a,retained a ha⟩
    (fun x hx => ⟨retained x hx,(matchEdge x (hD hx)).2⟩) link anchor ?_
  have hc : O.card = (X \ D).card := Finset.card_image_of_injOn
    (fun _ ha _ hb e => injective (Finset.mem_sdiff.mp ha).1 (Finset.mem_sdiff.mp hb).1 e)
  have split := Finset.card_sdiff_add_card_eq_card hD
  omega

end WOWII180

#print axioms WOWII180.conjecture180_witnesses_of_common_connector_with_distinct_parents
