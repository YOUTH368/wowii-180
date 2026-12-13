/- SPDX-License-Identifier: MIT -/
import RadiusFourForest
import Mathlib.Combinatorics.Hall.Basic

namespace WOWII180
open SimpleGraph

variable {V : Type*}

/-- A path of the indicated length down to an allowed root. -/
def parentExitPath (L D : Finset V) (R : V → V → Prop) : ℕ → V → Prop
  | 0, p => p ∈ L ∧ p ∉ D
  | n + 1, p => ∃ q ∈ L, R p q ∧ parentExitPath L D R n q

/-- If every nonempty set of nonroots has an exit, shortest paths to
the roots supply a descending successor map. -/
theorem parent_exit_depth [DecidableEq V] (L D : Finset V) (R : V → V → Prop)
    (hExit : ∀ S : Finset V, S.Nonempty → S ⊆ D →
      ∃ p ∈ S, ∃ q ∈ L \ S, R p q) :
    ∃ (f : V → V) (d : V → ℕ),
      (∀ p ∈ L, d p = 0 ↔ p ∉ D) ∧
      (∀ p, 0 < d p → d (f p) + 1 = d p) ∧
      ∀ p ∈ L, 0 < d p → f p ∈ L ∧ R p (f p) := by
  classical
  let S := L.filter (fun p => ¬ ∃ n, parentExitPath L D R n p)
  have hSD : S ⊆ D := by
    intro p hp
    obtain ⟨hpL,hbad⟩ := Finset.mem_filter.mp hp
    by_contra hn
    exact hbad ⟨0,hpL,hn⟩
  have hex (p : V) (hp : p ∈ L) : ∃ n, parentExitPath L D R n p := by
    by_contra hn
    have hSn : S.Nonempty := ⟨p,Finset.mem_filter.mpr ⟨hp,hn⟩⟩
    obtain ⟨u,hu,v,hv,e⟩ := hExit S hSn hSD
    obtain ⟨hvL,hvS⟩ := Finset.mem_sdiff.mp hv
    have hv' : ∃ n, parentExitPath L D R n v := by
      by_contra hh
      exact hvS (Finset.mem_filter.mpr ⟨hvL,hh⟩)
    obtain ⟨n,hn⟩ := hv'
    exact (Finset.mem_filter.mp hu).2 ⟨n+1,v,hvL,e,hn⟩
  let d (p : V) : ℕ := if hp : p ∈ L then Nat.find (hex p hp) else 0
  have hspec (p : V) (hp : p ∈ L) : parentExitPath L D R (d p) p := by
    simpa [d,hp] using Nat.find_spec (hex p hp)
  have hmin (p : V) (hp : p ∈ L) (n : ℕ) (hn : parentExitPath L D R n p) : d p ≤ n := by
    simpa [d,hp] using Nat.find_min' (hex p hp) hn
  have hz (p : V) (hp : p ∈ L) : d p = 0 ↔ p ∉ D := by
    constructor
    · intro he
      have hh := hspec p hp
      rw [he] at hh
      exact hh.2
    · intro hn
      exact Nat.eq_zero_of_le_zero (hmin p hp 0 ⟨hp,hn⟩)
  have step (p : V) (hp : p ∈ L) (hd : 0 < d p) :
      ∃ q ∈ L, R p q ∧ d q + 1 = d p := by
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
    have h : parentExitPath L D R (n+1) p := by
      change parentExitPath L D R n.succ p
      rw [← hn]
      exact hspec p hp
    obtain ⟨q,hq,e,ht⟩ := h
    have hqle := hmin q hq n ht
    have hple := hmin p hp (d q + 1) ⟨q,hq,e,hspec q hq⟩
    exact ⟨q,hq,e,by omega⟩
  let f (p : V) : V :=
    if hp : p ∈ L then if hd : 0 < d p then Classical.choose (step p hp hd) else p else p
  have hstep (p : V) (hp : p ∈ L) (hd : 0 < d p) :
      f p ∈ L ∧ R p (f p) ∧ d (f p) + 1 = d p := by
    simpa [f,hp,hd] using Classical.choose_spec (step p hp hd)
  refine ⟨f,d,hz,?_,?_⟩
  · intro p hd
    by_cases hp : p ∈ L
    · exact (hstep p hp hd).2.2
    · simp [d,hp] at hd
  · intro p hp hd
    have h := hstep p hp hd
    exact ⟨h.1,h.2.1⟩


/-- Construct forest data from strict Hall expansion on the designated
unanchored pivot set and a supplied injective assignment. -/
theorem parent_hall_depth [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X X0 L : Finset V) (hX0 : X0 ⊆ X)
    (m : V → V) (hinj : Set.InjOn m (X : Set V))
    (hm : ∀ x ∈ X, m x ∈ L ∧ G.Adj (m x) x)
    (hHall : ∀ H : Finset V, H.Nonempty → H ⊆ X0 →
      H.card < (L.filter (fun p => ∃ x ∈ H, G.Adj p x)).card) :
    ∃ (f : V → V) (d : V → ℕ),
      (∀ p ∈ L, 0 < d p → f p ∈ L) ∧
      (∀ p, 0 < d p → d (f p) + 1 = d p) ∧
      (∀ x ∈ X, 0 < d (m x) → G.Adj (f (m x)) x) ∧
      ∀ x ∈ X, d (m x) = 0 → x ∉ X0 := by
  classical
  let D := X0.image m
  let R (p q : V) : Prop := ∃ x ∈ X0, m x = p ∧ G.Adj q x
  have hexit (S : Finset V) (hSn : S.Nonempty) (hSD : S ⊆ D) :
      ∃ p ∈ S, ∃ q ∈ L \ S, R p q := by
    let H := X0.filter (fun x => m x ∈ S)
    have hHS : H.image m = S := by
      ext p
      constructor
      · intro hp
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
        exact (Finset.mem_filter.mp hx).2
      · intro hp
        obtain ⟨x,hx,he⟩ := Finset.mem_image.mp (hSD hp)
        exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,he.symm ▸ hp⟩,he⟩
    have hHn : H.Nonempty := by
      obtain ⟨p,hp⟩ := hSn
      have hp' : p ∈ H.image m := hHS.symm ▸ hp
      obtain ⟨x,hx,_⟩ := Finset.mem_image.mp hp'
      exact ⟨x,hx⟩
    have hiH : Set.InjOn m (H : Set V) := fun _ hx _ hy e =>
      hinj (hX0 (Finset.mem_filter.mp hx).1) (hX0 (Finset.mem_filter.mp hy).1) e
    have hcardS : H.card = S.card := by rw [← hHS,Finset.card_image_of_injOn hiH]
    have hh := hHall H hHn (Finset.filter_subset _ _)
    rw [hcardS] at hh
    have hn : ¬ L.filter (fun p => ∃ x ∈ H, G.Adj p x) ⊆ S :=
      fun hs => (Nat.not_le_of_gt hh) (Finset.card_le_card hs)
    have hex : ∃ q, q ∈ L.filter (fun p => ∃ x ∈ H, G.Adj p x) ∧ q ∉ S := by
      by_contra hn'
      apply hn
      intro q hq
      by_contra hq'
      exact hn' ⟨q,hq,hq'⟩
    obtain ⟨q,hq,hnS⟩ := hex
    obtain ⟨hqL,x,hx,e⟩ := Finset.mem_filter.mp hq
    obtain ⟨hx0,hxS⟩ := Finset.mem_filter.mp hx
    exact ⟨m x,hxS,q,Finset.mem_sdiff.mpr ⟨hqL,hnS⟩,x,hx0,rfl,e⟩
  obtain ⟨f,d,hz,hd,hf⟩ := parent_exit_depth L D R hexit
  refine ⟨f,d,(fun p hp h => (hf p hp h).1),hd,?_,?_⟩
  · intro x hx hd'
    obtain ⟨y,hy,hm',e⟩ := (hf (m x) (hm x hx).1 hd').2
    have he : y = x := hinj (hX0 hy) hx hm'
    exact he ▸ e
  · intro x hx hzero hx0
    exact (hz (m x) (hm x hx).1).mp hzero (Finset.mem_image_of_mem m hx0)

/-- Ordinary finite Hall for parent neighborhoods. -/
theorem parent_matching_of_hall [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X L : Finset V)
    (hWeak : ∀ H : Finset V, H ⊆ X →
      H.card ≤ (L.filter (fun p => ∃ x ∈ H, G.Adj p x)).card) :
    ∃ m : V → V, Set.InjOn m (X : Set V) ∧
      ∀ x ∈ X, m x ∈ L ∧ G.Adj (m x) x := by
  classical
  let N (x : (X : Set V)) := L.filter (fun p => G.Adj p x.1)
  have hxHall (S : Finset (X : Set V)) : S.card ≤ (S.biUnion N).card := by
    let H := S.image Subtype.val
    have hx : H ⊆ X := by
      intro x hx
      obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hx
      exact z.2
    have hH : H.card = S.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hn : L.filter (fun p => ∃ x ∈ H, G.Adj p x) = S.biUnion N := by
      ext p
      constructor
      · intro hp
        obtain ⟨hLp,x,hx,e⟩ := Finset.mem_filter.mp hp
        obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_filter.mpr ⟨hLp,e⟩⟩
      · intro hp
        obtain ⟨z,hz,hp⟩ := Finset.mem_biUnion.mp hp
        obtain ⟨hLp,e⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨hLp,z.1,Finset.mem_image_of_mem _ hz,e⟩
    rw [← hH,← hn]
    exact hWeak H hx
  obtain ⟨g,hinj,hg⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective N).mp hxHall
  let m (x : V) : V := if hx : x ∈ X then g ⟨x,hx⟩ else x
  have mi : Set.InjOn m (X : Set V) := by
    intro x hx y hy h
    change x ∈ X at hx
    change y ∈ X at hy
    have he : g ⟨x,hx⟩ = g ⟨y,hy⟩ := by simpa [m,hx,hy] using h
    exact congrArg Subtype.val (hinj he)
  have hm (x : V) (hx : x ∈ X) : m x ∈ L ∧ G.Adj (m x) x := by
    have h := Finset.mem_filter.mp (hg ⟨x,hx⟩)
    simpa [m,hx] using h
  exact ⟨m,mi,hm⟩

/-- Strict Hall expansion for the unanchored pivots turns an injective
parent assignment into a forest. Anchored pivots need no strict expansion. -/
theorem conjecture180_witnesses_of_dist_le_four_of_strict_parent_hall
    [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I X X0 Y L : Finset V)
    (hI : G.IsIndepSet (I : Set V))
    (hY : Y ⊆ radius4W G r I) (hiY : G.IsIndepSet (Y : Set V))
    (hcard : X.card ≤ Y.card) (hX0 : X0 ⊆ X)
    (hL : L ⊆ radius4U G r I)
    (hWn : (radius4W G r I).Nonempty)
    (hCover : ∀ w ∈ radius4W G r I, w ∈ X ∨ ∃ x ∈ X, G.Adj x w)
    (hParent : ∀ p ∈ L, ∃ x ∈ X, G.Adj x p)
    (m a : V → V) (hinj : Set.InjOn m (X : Set V))
    (hm : ∀ x ∈ X, m x ∈ L ∧ G.Adj (m x) x)
    (ha : ∀ x ∈ X, x ∉ X0 →
      G.Adj x (a x) ∧ ∃ q ∈ radius4Q G r I ∪ radius4J G r I, G.Adj q (a x))
    (hHall : ∀ H : Finset V, H.Nonempty → H ⊆ X0 →
      H.card < (L.filter (fun p => ∃ x ∈ H, G.Adj p x)).card) :
    ∃ (B : Finset V) (T : SimpleGraph V) (_ : DecidableRel T.Adj),
      I.filter (fun v => Even (G.dist r v)) ⊆ B ∧
      (G.induce (B : Set V)).IsBipartite ∧ T ≤ G ∧ T.IsTree ∧
      1 + I.card + (Finset.univ.filter (fun v => Even (G.dist r v))).card ≤
        (Finset.univ.filter (fun v => T.degree v = 1)).card + B.card := by
  obtain ⟨f,d,hf,hd,he,hzero⟩ := parent_hall_depth G X X0 L hX0 m hinj hm hHall
  exact conjecture180_witnesses_of_dist_le_four_of_parent_forest
    G hG r hr I X Y L hI hY hiY hcard hL hWn hCover hParent m f a d hinj hm
    hf hd he (fun x hx h => ha x hx (hzero x hx h))

/-- Ordinary Hall on all pivots and strict Hall on the unanchored pivots
suffice, without a supplied matching or forest. -/
theorem conjecture180_witnesses_of_dist_le_four_of_parent_hall_conditions
    [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I X X0 Y L : Finset V)
    (hI : G.IsIndepSet (I : Set V))
    (hY : Y ⊆ radius4W G r I) (hiY : G.IsIndepSet (Y : Set V))
    (hcard : X.card ≤ Y.card) (hX0 : X0 ⊆ X)
    (hL : L ⊆ radius4U G r I)
    (hWn : (radius4W G r I).Nonempty)
    (hCover : ∀ w ∈ radius4W G r I, w ∈ X ∨ ∃ x ∈ X, G.Adj x w)
    (hParent : ∀ p ∈ L, ∃ x ∈ X, G.Adj x p)
    (a : V → V)
    (hWeak : ∀ H : Finset V, H ⊆ X →
      H.card ≤ (L.filter (fun p => ∃ x ∈ H, G.Adj p x)).card)
    (ha : ∀ x ∈ X, x ∉ X0 →
      G.Adj x (a x) ∧ ∃ q ∈ radius4Q G r I ∪ radius4J G r I, G.Adj q (a x))
    (hHall : ∀ H : Finset V, H.Nonempty → H ⊆ X0 →
      H.card < (L.filter (fun p => ∃ x ∈ H, G.Adj p x)).card) :
    ∃ (B : Finset V) (T : SimpleGraph V) (_ : DecidableRel T.Adj),
      I.filter (fun v => Even (G.dist r v)) ⊆ B ∧
      (G.induce (B : Set V)).IsBipartite ∧ T ≤ G ∧ T.IsTree ∧
      1 + I.card + (Finset.univ.filter (fun v => Even (G.dist r v))).card ≤
        (Finset.univ.filter (fun v => T.degree v = 1)).card + B.card := by
  obtain ⟨m,mi,hm⟩ := parent_matching_of_hall G X L hWeak
  exact conjecture180_witnesses_of_dist_le_four_of_strict_parent_hall
    G hG r hr I X X0 Y L hI hY hiY hcard hX0 hL hWn hCover hParent m a mi hm ha hHall

end WOWII180

#print axioms WOWII180.parent_exit_depth

#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_strict_parent_hall
#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_parent_hall_conditions

#print axioms WOWII180.parent_hall_depth
#print axioms WOWII180.parent_matching_of_hall
