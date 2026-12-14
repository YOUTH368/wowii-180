/- SPDX-License-Identifier: MIT -/
import RadiusFourMixedCover

namespace WOWII180
open SimpleGraph

/-- A positive Hall deficit gives a genuinely smaller reserved set. -/
theorem exists_hall_reservation_of_positive_deficit {K V : Type*} [DecidableEq K] [DecidableEq V]
    (cs : Finset K) (N : K → Finset V)
    (hbad : ∃ H ⊆ cs, (H.biUnion N).card < H.card) :
    ∃ S : Finset K, S ⊆ cs ∧ (S.biUnion N).card < S.card ∧
      ∀ T : Finset K, T ⊆ cs \ S →
        T.card ≤ ((T.biUnion N) \ (S.biUnion N)).card := by
  classical
  let score (S : Finset K) : ℤ := (S.card : ℤ) - (S.biUnion N).card
  have hp : cs.powerset.Nonempty :=
    ⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  obtain ⟨S,hS,hmax⟩ := Finset.exists_max_image cs.powerset score hp
  have hS' := Finset.mem_powerset.mp hS
  obtain ⟨H,hH,hLt⟩ := hbad
  have hHigher := hmax H (Finset.mem_powerset.mpr hH)
  change (H.card : ℤ) - (H.biUnion N).card ≤ (S.card : ℤ) - (S.biUnion N).card at hHigher
  refine ⟨S,hS',by omega,?_⟩
  intro T hT
  have hd : Disjoint S T := Finset.disjoint_left.mpr (by
    intro j hj ht
    exact (Finset.mem_sdiff.mp (hT ht)).2 hj)
  have hc : (S ∪ T).card = S.card + T.card := Finset.card_union_of_disjoint hd
  have hst : S ∪ T ⊆ cs := Finset.union_subset hS' (hT.trans Finset.sdiff_subset)
  have hN : (S ∪ T).biUnion N = (S.biUnion N) ∪ (T.biUnion N) := by
    ext v
    simp only [Finset.mem_biUnion,Finset.mem_union]
    aesop
  have hNs : S.biUnion N ⊆ (S.biUnion N) ∪ (T.biUnion N) := Finset.subset_union_left
  have hNu := Finset.card_sdiff_add_card_eq_card hNs
  have hsimp : ((S.biUnion N) ∪ (T.biUnion N)) \ (S.biUnion N) =
      (T.biUnion N) \ (S.biUnion N) := by
    ext v
    simp only [Finset.mem_sdiff,Finset.mem_union]
    tauto
  rw [hsimp] at hNu
  have h := hmax (S ∪ T) (Finset.mem_powerset.mpr hst)
  change ((S ∪ T).card : ℤ) - ((S ∪ T).biUnion N).card ≤
    (S.card : ℤ) - (S.biUnion N).card at h
  rw [hc,hN] at h
  omega

variable {V : Type*} [Fintype V] [Nontrivial V] [DecidableEq V]

/-- A normalized hard-hole graph with a dominating pivot set X and
an independent witness Y of size at least twice |X| minus one. -/
theorem radius4_witnesses_of_short_hole_domination
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I X Y : Finset V)
    (hI : G.IsIndepSet (I : Set V)) (hWn : (radius4W G r I).Nonempty)
    (hs : RadiusFourStrict G r I)
    (hX : X ⊆ radius4W G r I) (hY : Y ⊆ radius4W G r I)
    (hiY : G.IsIndepSet (Y : Set V))
    (hsize : X.card + X.card ≤ Y.card + 1)
    (hcover : ∀ w ∈ radius4W G r I, w ∈ X ∨ ∃ x ∈ X, G.Adj x w) :
    RadiusFourWitnesses G r I := by
  classical
  let U := radius4U G r I
  let N (x : V) := U.filter (fun p => G.Adj p x)
  have hXn : X.Nonempty := by
    obtain ⟨w,hw⟩ := hWn
    rcases hcover w hw with h | ⟨x,h,_⟩
    · exact ⟨w,h⟩
    · exact ⟨x,h⟩
  have heq (A : Finset V) : A.biUnion N = U.filter (fun p => ∃ x ∈ A, G.Adj p x) := by
    ext p
    simp only [Finset.mem_biUnion,Finset.mem_filter,N]
    tauto
  by_cases hWeak : ∀ A ⊆ X, A.card ≤ (A.biUnion N).card
  · obtain ⟨m,hinj,hm⟩ := parent_matching_of_hall G X U (by
      intro A hA
      rw [← heq A]
      exact hWeak A hA)
    have hpos := Finset.card_pos.mpr hXn
    exact radius4_witnesses_of_matched_dominating_holes G hG r hr I X Y hI hWn hs hX hY hiY
      (by omega) hcover m hinj hm
  push Not at hWeak
  obtain ⟨A,hAX,hA⟩ := hWeak
  obtain ⟨S,hSX,hSc,hHall⟩ := exists_hall_reservation_of_positive_deficit X N ⟨A,hAX,hA⟩
  let C := S.biUnion N
  let Xf := X.filter (fun x => ¬ ∃ c ∈ C, G.Adj c x)
  have hXS : Xf ⊆ X \ S := by
    intro x hx
    obtain ⟨hxX,hn⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_sdiff.mpr ⟨hxX,?_⟩
    intro hxS
    obtain ⟨p,hp,e⟩ := (radius4W_has_parent G hG r I hI x (hX hxX)).2.2
    exact hn ⟨p,Finset.mem_biUnion.mpr ⟨x,hxS,Finset.mem_filter.mpr ⟨hp,e⟩⟩,e⟩
  obtain ⟨m,hinj,hm⟩ := vertex_matching_of_family Xf (fun x => N x \ C) (by
    intro H hH
    have he : H.biUnion (fun x => N x \ C) = (H.biUnion N) \ C := by
      ext p
      simp only [Finset.mem_biUnion,Finset.mem_sdiff]
      tauto
    rw [he]
    exact hHall H (hH.trans hXS))
  have hC : C ⊆ U := by
    intro p hp
    obtain ⟨x,_,hx⟩ := Finset.mem_biUnion.mp hp
    exact (Finset.mem_filter.mp hx).1
  have hcost : C.card + X.card ≤ Y.card := by
    change C.card < S.card at hSc
    have hle := Finset.card_le_card hSX
    omega
  exact radius4_witnesses_of_mixed_hole_cover G hG r hr I X Y C hI hWn hs hX hY hiY hcost hC
    (fun w hw => (hcover w hw).imp id
      (fun ⟨x,hx,e⟩ => ⟨x,Finset.mem_union_left C hx,e⟩)) m hinj
    (fun x hx hn => Finset.mem_filter.mp
      (Finset.mem_sdiff.mp (hm x (Finset.mem_filter.mpr ⟨hx,hn⟩))).1)

/-- The short dominating-set bound can be transported across the
pin-preserving normalization if it holds on every induced subset. -/
theorem conjecture180_witnesses_of_dist_le_four_of_hereditary_short_hole_domination
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I : Finset V)
    (hI : G.IsIndepSet (I : Set V)) (hWn : (radius4W G r I).Nonempty)
    (hHer : ∀ W' ⊆ radius4W G r I, Finset.Nonempty W' →
      ∃ X Y : Finset V, X ⊆ W' ∧ Y ⊆ W' ∧ G.IsIndepSet (Y : Set V) ∧
        X.card + X.card ≤ Y.card + 1 ∧
        ∀ w ∈ W', w ∈ X ∨ ∃ x ∈ X, G.Adj x w) :
    RadiusFourWitnesses G r I := by
  rcases radius4_witnesses_or_nonempty_strict G hG r hr I hI hWn with h | ⟨K,hi,hk,hpin,hs,hn,hstr⟩
  · exact h
  obtain ⟨X,Y,hX,hY,hiY,hsize,hcover⟩ := hHer _ hs hn
  obtain ⟨B,T,dec,hp,hb,hle,ht,hbnd⟩ := radius4_witnesses_of_short_hole_domination
    G hG r hr K X Y hi hn hstr hX hY hiY hsize hcover
  exact ⟨B,T,dec,hpin.trans hp,hb,hle,ht,(Nat.add_le_add_right (Nat.add_le_add_left hk 1) _).trans hbnd⟩

/-- A direct pivot cover needs no normalization when all its retained
parent labels and pivots fit in the witness budget. -/
theorem conjecture180_witnesses_of_dist_le_four_of_direct_hole_pivots
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I X Y P : Finset V)
    (hI : G.IsIndepSet (I : Set V)) (hWn : (radius4W G r I).Nonempty)
    (hY : Y ⊆ radius4W G r I) (hiY : G.IsIndepSet (Y : Set V))
    (hP : P ⊆ radius4U G r I)
    (hcost : X.card + P.card ≤ Y.card)
    (hpar : ∀ x ∈ X, ∃ p ∈ P, G.Adj p x)
    (hcover : ∀ w ∈ radius4W G r I, w ∈ X ∨ ∃ x ∈ X, G.Adj x w) :
    RadiusFourWitnesses G r I := by
  classical
  refine conjecture180_witnesses_of_dist_le_four_of_repair_or_root_mem
    G hG r hr I ∅ P X Y hI (by simp) (by simpa using hP) (by simp) ?_ ?_ ?_ hY hiY
    (by simpa [Nat.add_comm] using hcost)
  · intro _
    obtain ⟨w,hw⟩ := hWn
    obtain ⟨p,hp,_⟩ := (radius4W_has_parent G hG r I hI w hw).2.2
    exact ⟨p,by simpa using hp⟩
  · intro x
    obtain ⟨p,hp,e⟩ := hpar x.1 x.2
    exact ⟨x,Reachable.rfl,p,Finset.mem_union_right _ hp,e⟩
  · intro w hw
    exact (hcover w hw).imp id (fun ⟨x,hx,e⟩ => ⟨x,Finset.mem_union_right _ hx,e⟩)

/-- Without normalization, an independent witness at least twice the
size of a dominating pivot set suffices. -/
theorem conjecture180_witnesses_of_dist_le_four_of_twice_hole_domination
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I X Y : Finset V)
    (hI : G.IsIndepSet (I : Set V)) (hWn : (radius4W G r I).Nonempty)
    (hX : X ⊆ radius4W G r I) (hY : Y ⊆ radius4W G r I)
    (hiY : G.IsIndepSet (Y : Set V)) (hcost : X.card + X.card ≤ Y.card)
    (hcover : ∀ w ∈ radius4W G r I, w ∈ X ∨ ∃ x ∈ X, G.Adj x w) :
    RadiusFourWitnesses G r I := by
  classical
  have hpar (x : V) (hx : x ∈ X) : ∃ p ∈ radius4U G r I, G.Adj p x :=
    (radius4W_has_parent G hG r I hI x (hX hx)).2.2
  let m (x : V) := if h : x ∈ X then Classical.choose (hpar x h) else r
  have hm (x : V) (hx : x ∈ X) : m x ∈ radius4U G r I ∧ G.Adj (m x) x := by
    simpa [m,hx] using Classical.choose_spec (hpar x hx)
  let P := X.image m
  have hP : P ⊆ radius4U G r I := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    exact (hm x hx).1
  have hcard : P.card ≤ X.card := Finset.card_image_le
  exact conjecture180_witnesses_of_dist_le_four_of_direct_hole_pivots G hG r hr I X Y P
    hI hWn hY hiY hP (by omega)
    (fun x hx => ⟨m x,Finset.mem_image_of_mem _ hx,(hm x hx).2⟩) hcover

end WOWII180

#print axioms WOWII180.exists_hall_reservation_of_positive_deficit
#print axioms WOWII180.radius4_witnesses_of_short_hole_domination
#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_hereditary_short_hole_domination

#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_direct_hole_pivots
#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_twice_hole_domination
