/- SPDX-License-Identifier: MIT -/
import RadiusFourShortDomination

namespace WOWII180
open SimpleGraph

variable {V : Type*} [Fintype V] [Nontrivial V] [DecidableEq V]

/-- Every unused parent adjacent to a retained pivot can repay one unit
of the direct repair budget. A retained parent supplies the live demand. -/
theorem conjecture180_witnesses_of_dist_le_four_of_parent_surplus
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I X Y P : Finset V)
    (hI : G.IsIndepSet (I : Set V)) (hY : Y ⊆ radius4W G r I)
    (hiY : G.IsIndepSet (Y : Set V))
    (hP : P ⊆ radius4U G r I) (hPn : P.Nonempty)
    (hpar : ∀ x ∈ X, ∃ p ∈ P, G.Adj p x)
    (hcover : ∀ w ∈ radius4W G r I, w ∈ X ∨ ∃ x ∈ X, G.Adj x w)
    (hcost : P.card + X.card ≤ Y.card +
      ((radius4U G r I).filter (fun p => ∃ x ∈ X, G.Adj p x) \ P).card) :
    RadiusFourWitnesses G r I := by
  classical
  let O := (radius4U G r I).filter (fun p => ∃ x ∈ X, G.Adj p x) \ P
  have hP' : P ⊆ radius4U G r I \ O := by
    intro p hp
    exact Finset.mem_sdiff.mpr ⟨hP hp, fun ho => (Finset.mem_sdiff.mp ho).2 hp⟩
  refine conjecture180_witnesses_of_dist_le_four_of_repair_or_root_mem
    G hG r hr I O P X Y hI (fun p hp => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1)
    hP' ?_ ?_ ?_ ?_ hY hiY hcost
  · intro p hp
    obtain ⟨x,hx,e⟩ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
    exact ⟨x,hx,e.symm⟩
  · intro _
    obtain ⟨p,hp⟩ := hPn
    exact ⟨p,hP' hp⟩
  · intro x
    obtain ⟨p,hp,e⟩ := hpar x.1 x.2
    exact ⟨x,Reachable.rfl,p,Finset.mem_union_right _ hp,e⟩
  · intro w hw
    exact (hcover w hw).imp id (fun ⟨x,hx,e⟩ => ⟨x,Finset.mem_union_right _ hx,e⟩)

/-- Choose one parent per pivot. The surplus of adjacent parent labels
over the pivot count reduces the required independent witness size. -/
theorem conjecture180_witnesses_of_dist_le_four_of_many_pivot_parents
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I X Y : Finset V)
    (hI : G.IsIndepSet (I : Set V)) (hXn : X.Nonempty)
    (hX : X ⊆ radius4W G r I) (hY : Y ⊆ radius4W G r I)
    (hiY : G.IsIndepSet (Y : Set V))
    (hcover : ∀ w ∈ radius4W G r I, w ∈ X ∨ ∃ x ∈ X, G.Adj x w)
    (hcost : X.card + X.card + X.card ≤ Y.card +
      ((radius4U G r I).filter (fun p => ∃ x ∈ X, G.Adj p x)).card) :
    RadiusFourWitnesses G r I := by
  classical
  let N := (radius4U G r I).filter (fun p => ∃ x ∈ X, G.Adj p x)
  have hpar (x : V) (hx : x ∈ X) : ∃ p ∈ radius4U G r I, G.Adj p x :=
    (radius4W_has_parent G hG r I hI x (hX hx)).2.2
  let m (x : V) := if h : x ∈ X then Classical.choose (hpar x h) else r
  have hm (x : V) (hx : x ∈ X) : m x ∈ radius4U G r I ∧ G.Adj (m x) x := by
    simpa [m,hx] using Classical.choose_spec (hpar x hx)
  let P := X.image m
  have hPN : P ⊆ N := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_filter.mpr ⟨(hm x hx).1,x,hx,(hm x hx).2⟩
  have hcP : P.card ≤ X.card := Finset.card_image_le
  change X.card + X.card + X.card ≤ Y.card + N.card at hcost
  have hcN := Finset.card_sdiff_add_card_eq_card hPN
  exact conjecture180_witnesses_of_dist_le_four_of_parent_surplus G hG r hr I X Y P
    hI hY hiY (hPN.trans (Finset.filter_subset _ _)) (hXn.image _)
    (fun x hx => ⟨m x,Finset.mem_image_of_mem _ hx,(hm x hx).2⟩) hcover
    (by change P.card + X.card ≤ Y.card + (N \ P).card; omega)

/-- One shared parent or one pivot with a second parent saves at least one
unit relative to twice the number of pivots, without normalizing I. -/
theorem conjecture180_witnesses_of_dist_le_four_of_non_private_pivot_parents
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I X Y : Finset V)
    (hI : G.IsIndepSet (I : Set V)) (hX : X ⊆ radius4W G r I)
    (hY : Y ⊆ radius4W G r I) (hiY : G.IsIndepSet (Y : Set V))
    (hcover : ∀ w ∈ radius4W G r I, w ∈ X ∨ ∃ x ∈ X, G.Adj x w)
    (hcost : X.card + X.card ≤ Y.card + 1)
    (halt : (∃ x ∈ X, ∃ z ∈ X, x ≠ z ∧ ∃ p ∈ radius4U G r I,
        G.Adj p x ∧ G.Adj p z) ∨
      ∃ x ∈ X, ∃ p ∈ radius4U G r I, ∃ q ∈ radius4U G r I,
        p ≠ q ∧ G.Adj p x ∧ G.Adj q x) :
    RadiusFourWitnesses G r I := by
  classical
  let U := radius4U G r I
  let N := U.filter (fun p => ∃ x ∈ X, G.Adj p x)
  have hpar (x : V) (hx : x ∈ X) : ∃ p ∈ U, G.Adj p x :=
    (radius4W_has_parent G hG r I hI x (hX hx)).2.2
  let m (x : V) := if h : x ∈ X then Classical.choose (hpar x h) else r
  have hm (x : V) (hx : x ∈ X) : m x ∈ U ∧ G.Adj (m x) x := by
    simpa [m,hx] using Classical.choose_spec (hpar x hx)
  have finish (P : Finset V) (hP : P ⊆ U) (hPn : P.Nonempty)
      (hPX : ∀ x ∈ X, ∃ p ∈ P, G.Adj p x)
      (hb : P.card + X.card ≤ Y.card + (N \ P).card) :
      RadiusFourWitnesses G r I :=
    conjecture180_witnesses_of_dist_le_four_of_parent_surplus G hG r hr I X Y P
      hI hY hiY hP hPn hPX hcover hb
  by_cases hShared : ∃ x ∈ X, ∃ z ∈ X, x ≠ z ∧ ∃ p ∈ U, G.Adj p x ∧ G.Adj p z
  · obtain ⟨x,hx,z,hz,hxz,p,hp,epx,epz⟩ := hShared
    let f (v : V) := if v = z then p else m v
    let P := (X.erase x).image f
    have hz' := Finset.mem_erase.mpr ⟨hxz.symm,hz⟩
    have hp' : p ∈ P := Finset.mem_image.mpr ⟨z,hz',by simp [f]⟩
    have hP : P ⊆ U := by
      intro a ha
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ha
      by_cases e : v = z
      · simpa [f,e] using hp
      · simpa [f,e] using (hm v (Finset.mem_erase.mp hv).2).1
    have hPc : P.card ≤ (X.erase x).card := Finset.card_image_le
    have hXpos := Finset.card_pos.mpr (show X.Nonempty from ⟨x,hx⟩)
    rw [Finset.card_erase_of_mem hx] at hPc
    refine finish P hP ⟨p,hp'⟩ ?_ (by omega)
    intro v hv
    by_cases e : v = x
    · exact ⟨p,hp',e ▸ epx⟩
    by_cases ez : v = z
    · exact ⟨p,hp',ez ▸ epz⟩
    exact ⟨m v,Finset.mem_image.mpr ⟨v,Finset.mem_erase.mpr ⟨e,hv⟩,by simp [f,ez]⟩,
      (hm v hv).2⟩
  · have hSecond := halt.resolve_left hShared
    obtain ⟨x,hx,p,hp,q,hq,hpq,ep,eq⟩ := hSecond
    have hspare : ∃ a ∈ U, G.Adj a x ∧ a ≠ m x := by
      by_cases h : p = m x
      · exact ⟨q,hq,eq,fun e => hpq (h.trans e.symm)⟩
      · exact ⟨p,hp,ep,h⟩
    obtain ⟨a,ha,ea,han⟩ := hspare
    let P := X.image m
    have hP : P ⊆ U := by
      intro v hv
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hv
      exact (hm z hz).1
    have hAP : a ∉ P := by
      intro hmem
      obtain ⟨z,hz,ez⟩ := Finset.mem_image.mp hmem
      have ezx : z ≠ x := fun e => han (by simpa [e] using ez.symm)
      exact hShared ⟨z,hz,x,hx,ezx,a,ha,ez ▸ (hm z hz).2,ea⟩
    have hpos : 0 < (N \ P).card :=
      Finset.card_pos.mpr ⟨a,Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨ha,x,hx,ea⟩,hAP⟩⟩
    have hPc : P.card ≤ X.card := Finset.card_image_le
    refine finish P hP ⟨m x,Finset.mem_image_of_mem _ hx⟩ ?_ (by omega)
    exact fun z hz => ⟨m z,Finset.mem_image_of_mem _ hz,(hm z hz).2⟩

end WOWII180

#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_parent_surplus
#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_many_pivot_parents
#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_non_private_pivot_parents
