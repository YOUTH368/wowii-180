/- SPDX-License-Identifier: MIT -/
import LeafBridge

namespace WOWII180
open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Adjacency after replacing uv by u--false--true--v. -/
def twiceSplitAdj (G : SimpleGraph V) (u v : V) : V ⊕ Bool → V ⊕ Bool → Prop
  | .inl x, .inl y => G.Adj x y ∧ ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u))
  | .inl x, .inr b => x = (if b then v else u)
  | .inr b, .inl x => x = (if b then v else u)
  | .inr b, .inr c => b ≠ c

def twiceSplit (G : SimpleGraph V) (u v : V) : SimpleGraph (V ⊕ Bool) where
  Adj := twiceSplitAdj G u v
  symm := by
    constructor
    intro x y
    cases x <;> cases y
    · change _ ∧ ¬ (_ ∨ _) → _ ∧ ¬ (_ ∨ _)
      aesop (add safe forward SimpleGraph.Adj.symm)
    · exact id
    · exact id
    · exact Ne.symm
  loopless := by
    constructor
    intro x
    cases x <;> simp [twiceSplitAdj]

instance twiceSplit_decidable (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    DecidableRel (twiceSplit G u v).Adj := by
  intro x y
  cases x <;> cases y <;> unfold twiceSplit twiceSplitAdj <;> infer_instance

/-- Every finite set in the expanded graph decomposes exactly into
its old vertices and the flags of its new vertices. -/
theorem sum_filter_card (J : Finset (V ⊕ Bool)) :
    J.card = (Finset.univ.filter (fun x : V => Sum.inl x ∈ J)).card +
      (Finset.univ.filter (fun b : Bool => Sum.inr b ∈ J)).card := by
  let O := Finset.univ.filter (fun x : V => Sum.inl x ∈ J)
  let P := Finset.univ.filter (fun b : Bool => Sum.inr b ∈ J)
  have h : J = O.disjSum P := by
    ext w
    cases w <;> simp [O,P]
  change J.card = O.card + P.card
  rw [h,Finset.card_disjSum]

/-- An independent set of the twice-subdivided graph can lose at most
one vertex when transported back to the original graph. -/
theorem twiceSplit_independent_upper (G : SimpleGraph V) (u v : V)
    (J : Finset (V ⊕ Bool)) (hJ : (twiceSplit G u v).IsIndepSet (J : Set (V ⊕ Bool))) :
    ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ J.card ≤ I.card + 1 := by
  classical
  let O := Finset.univ.filter (fun x : V => Sum.inl x ∈ J)
  let P := Finset.univ.filter (fun b : Bool => Sum.inr b ∈ J)
  have ho (x : V) : x ∈ O ↔ Sum.inl x ∈ J := by simp [O]
  have hp (b : Bool) : b ∈ P ↔ Sum.inr b ∈ J := by simp [P]
  have hc : J.card = O.card + P.card := sum_filter_card J
  have hP : P.card ≤ 1 := by
    by_cases hf : false ∈ P
    · have ht : true ∉ P := by
        intro ht
        exact hJ ((hp false).mp hf) ((hp true).mp ht) (by simp) (by
          change false ≠ true
          decide)
      exact (Finset.card_le_card (show P ⊆ {false} from by
        intro b hb
        cases b <;> simp_all)).trans (by simp)
    · exact (Finset.card_le_card (show P ⊆ {true} from by
        intro b hb
        cases b <;> simp_all)).trans (by simp)
  have hind (I : Finset V) (hIO : I ⊆ O) (hv : u ∉ I ∨ v ∉ I) : G.IsIndepSet (I : Set V) := by
    intro x hx y hy hne exy
    have hxJ := (ho x).mp (hIO hx)
    have hyJ := (ho y).mp (hIO hy)
    apply hJ hxJ hyJ (by simpa using hne)
    change G.Adj x y ∧ ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u))
    refine ⟨exy,?_⟩
    rintro (⟨e,f⟩ | ⟨e,f⟩) <;> subst x <;> subst y
    · exact hv.elim (fun h => h hx) (fun h => h hy)
    · exact hv.elim (fun h => h hy) (fun h => h hx)
  by_cases huv : u ∈ O ∧ v ∈ O
  · have he : P = ∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨b,hb⟩
      cases b
      · exact hJ ((ho u).mp huv.1) ((hp false).mp hb) (by simp) (by rfl)
      · exact hJ ((ho v).mp huv.2) ((hp true).mp hb) (by simp) (by rfl)
    refine ⟨O.erase u,hind _ (Finset.erase_subset _ _) (Or.inl (Finset.notMem_erase _ _)),?_⟩
    rw [hc,he,Finset.card_empty,add_zero]
    rw [Finset.card_erase_of_mem huv.1]
    omega
  · have hn : u ∉ O ∨ v ∉ O := by tauto
    exact ⟨O,hind _ le_rfl hn,by omega⟩

/-- Exact even-shell counting for a parity-preserving two-vertex
extension, including the profiles rooted at the two new vertices. -/
theorem paired_extension_even_count (G : SimpleGraph V) (H : SimpleGraph (V ⊕ Bool))
    (r : V ⊕ Bool) (p : V) (b : Bool)
    (hOld : ∀ x : V, Even (H.dist r (Sum.inl x)) ↔ Even (G.dist p x))
    (hNew : ∀ c : Bool, Even (H.dist r (Sum.inr c)) ↔ c = b) :
    ((Finset.univ : Finset (V ⊕ Bool)).filter (fun w => Even (H.dist r w))).card =
      ((Finset.univ : Finset V).filter (fun w => Even (G.dist p w))).card + 1 := by
  classical
  let J := (Finset.univ : Finset (V ⊕ Bool)).filter (fun w => Even (H.dist r w))
  change J.card = _ + 1
  rw [sum_filter_card J]
  have hO : (Finset.univ.filter (fun x : V => Sum.inl x ∈ J)) =
      (Finset.univ.filter (fun x : V => Even (G.dist p x))) := by
    ext x
    simp [J,hOld x]
  have hP : (Finset.univ.filter (fun c : Bool => Sum.inr c ∈ J)) = {b} := by
    ext c
    simp [J,hNew c]
  rw [hO,hP,Finset.card_singleton]


/-- The largest even shell increases by exactly one when every root
in the extension has a projected old parity profile, every old root
keeps its own profile, and each shell takes one of the new points. -/
theorem paired_extension_max_even_count [Nonempty V]
    (G : SimpleGraph V) (H : SimpleGraph (V ⊕ Bool))
    (p : V ⊕ Bool → V) (hp : ∀ x, p (Sum.inl x) = x)
    (hOld : ∀ r x, Even (H.dist r (Sum.inl x)) ↔ Even (G.dist (p r) x))
    (hNew : ∀ r, ∃ b : Bool, ∀ c, Even (H.dist r (Sum.inr c)) ↔ c = b) :
    (Finset.univ.sup fun r => (Finset.univ.filter fun x => Even (H.dist r x)).card) =
      (Finset.univ.sup fun r => (Finset.univ.filter fun x => Even (G.dist r x)).card) + 1 := by
  classical
  let f (x : V) := (Finset.univ.filter fun y => Even (G.dist x y)).card
  let g (x : V ⊕ Bool) := (Finset.univ.filter fun y => Even (H.dist x y)).card
  have hg (r : V ⊕ Bool) : g r = f (p r) + 1 := by
    obtain ⟨b,hb⟩ := hNew r
    exact paired_extension_even_count G H r (p r) b (hOld r) hb
  change Finset.univ.sup g = Finset.univ.sup f + 1
  apply le_antisymm
  · refine Finset.sup_le (fun r _ => ?_)
    rw [hg]
    exact Nat.add_le_add_right (Finset.le_sup (Finset.mem_univ (p r))) 1
  · obtain ⟨x,_,hx⟩ := Finset.exists_max_image (Finset.univ : Finset V) f Finset.univ_nonempty
    have hb : Finset.univ.sup f ≤ f x := Finset.sup_le hx
    have hxg : f x + 1 ≤ Finset.univ.sup g := by
      have ht : g (Sum.inl x) ≤ Finset.univ.sup g := Finset.le_sup (Finset.mem_univ _)
      simpa only [hg,hp] using ht
    exact (Nat.add_le_add_right hb 1).trans hxg


omit [Fintype V] in
/-- Every original independent set extends by one of the two new
points, so the one-vertex upper bound is sharp on an actual edge. -/
theorem twiceSplit_independent_lower (G : SimpleGraph V) (u v : V) (e : G.Adj u v)
    (I : Finset V) (hI : G.IsIndepSet (I : Set V)) :
    ∃ J : Finset (V ⊕ Bool), (twiceSplit G u v).IsIndepSet (J : Set (V ⊕ Bool)) ∧
      J.card = I.card + 1 := by
  classical
  let b : Bool := if u ∈ I then true else false
  let f : V ↪ V ⊕ Bool := ⟨Sum.inl,Sum.inl_injective⟩
  have havoid : (if b then v else u) ∉ I := by
    by_cases hu : u ∈ I
    · simpa [b,hu] using (show v ∉ I from fun hv => hI hu hv e.ne e)
    · simp [b,hu]
  have hnot : Sum.inr b ∉ I.map f := by simp [f]
  refine ⟨insert (Sum.inr b) (I.map f),?_,by rw [Finset.card_insert_of_notMem hnot,Finset.card_map]⟩
  intro q hq t ht hne hadj
  rcases Finset.mem_insert.mp hq with eq | hq'
  · rcases Finset.mem_insert.mp ht with et | ht'
    · exact hne (eq.trans et.symm)
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp ht'
      subst q
      have he : y = (if b then v else u) := hadj
      exact havoid (he ▸ hy)
  · obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hq'
    rcases Finset.mem_insert.mp ht with et | ht'
    · subst t
      have he : x = (if b then v else u) := hadj
      exact havoid (he ▸ hx)
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp ht'
      have he : G.Adj x y ∧ _ := hadj
      exact hI hx hy he.1.ne he.1


theorem twiceSplit_indepNum (G : SimpleGraph V) (u v : V) (e : G.Adj u v) :
    (twiceSplit G u v).indepNum = G.indepNum + 1 := by
  classical
  apply le_antisymm
  · obtain ⟨J,hJ,hJc⟩ := (twiceSplit G u v).exists_isNIndepSet_indepNum
    obtain ⟨I,hI,hc⟩ := twiceSplit_independent_upper G u v J hJ
    rw [← hJc]
    exact hc.trans (Nat.add_le_add_right hI.card_le_indepNum 1)
  · obtain ⟨I,hI,hIc⟩ := G.exists_isNIndepSet_indepNum
    obtain ⟨J,hJ,hc⟩ := twiceSplit_independent_lower G u v e I hI
    rw [← hIc,← hc]
    exact hJ.card_le_indepNum

end WOWII180

#print axioms WOWII180.twiceSplit_independent_upper
#print axioms WOWII180.paired_extension_even_count
#print axioms WOWII180.paired_extension_max_even_count
#print axioms WOWII180.twiceSplit_independent_lower
#print axioms WOWII180.twiceSplit_indepNum
