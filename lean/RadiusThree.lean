/-
SPDX-License-Identifier: MIT
Layer lemmas for the bounded-eccentricity-three argument.
-/
import LeafBridge

namespace WOWII180

open SimpleGraph

variable {V : Type*}

/-- Each positive distance layer has an edge to its preceding layer. -/
theorem exists_previous_layer (G : SimpleGraph V) (hG : G.Connected)
    (r v : V) (hv : 0 < G.dist r v) :
    ∃ u, G.Adj u v ∧ G.dist r u + 1 = G.dist r v := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist v r
  have hv' : 0 < G.dist v r := by simpa only [dist_comm] using hv
  cases p with
  | nil => simp at hv'
  | @cons _ u _ e q =>
    refine ⟨u, e.symm, ?_⟩
    have hq : G.dist u r ≤ q.length := G.dist_le q
    have hbound := hG.dist_triangle (u := v) (v := u) (w := r)
    rw [dist_eq_one_iff_adj.mpr e] at hbound
    simp only [Walk.length_cons] at hp
    rw [show G.dist r u = G.dist u r from dist_comm, show G.dist r v = G.dist v r from dist_comm]
    omega

/-- Adjacent vertices are at most one distance layer apart. -/
theorem layer_distance_le_succ_of_adj (G : SimpleGraph V) (hG : G.Connected)
    (r : V) {u v : V} (e : G.Adj u v) : G.dist r v ≤ G.dist r u + 1 := by
  have ht := hG.dist_triangle (u := r) (v := u) (w := v)
  simpa only [dist_eq_one_iff_adj.mpr e] using ht

/-- Attaching selected second-layer predecessors to all first-layer
vertices connects the retained third layer, and dominates the graph
when the remaining third-layer vertices are covered. -/
theorem radius_three_dominating_by_layer_attachment (G : SimpleGraph V)
    (hG : G.Connected) (r : V) (hr : ∀ v, G.dist r v ≤ 3)
    (T Q : Set V)
    (hT : ∀ v ∈ T, G.dist r v = 2)
    (hattach : ∀ q : Q, ∃ x : Q, (G.induce Q).Reachable q x ∧
      ∃ t ∈ T, G.Adj t x.1)
    (hcover : ∀ v, G.dist r v = 3 → v ∈ Q ∨ ∃ u ∈ T ∪ Q, G.Adj u v) :
    IsConnectedDominating G (({r} ∪ {u | G.Adj r u}) ∪ T ∪ Q) := by
  let S := ({r} ∪ {u | G.Adj r u}) ∪ T ∪ Q
  let rr : S := ⟨r, by simp [S]⟩
  have nmem {u : V} (e : G.Adj r u) : u ∈ S := by simp [S, e]
  have tmem {t : V} (ht : t ∈ T) : t ∈ S := by simp [S, ht]
  have qmem {q : V} (hq : q ∈ Q) : q ∈ S := by simp [S, hq]
  have treach (t : V) (ht : t ∈ T) :
      (G.induce S).Reachable rr ⟨t, tmem ht⟩ := by
    obtain ⟨u, e, hd⟩ := exists_previous_layer G hG r t (by rw [hT t ht]; decide)
    have e₁ : G.Adj r u := dist_eq_one_iff_adj.mp (by have := hT t ht; omega)
    let uu : S := ⟨u, nmem e₁⟩
    exact (show (G.induce S).Adj rr uu from e₁).reachable.trans
      (show (G.induce S).Adj uu ⟨t, tmem ht⟩ from e).reachable
  let f : G.induce Q →g G.induce S :=
    ⟨fun v => ⟨v.1, qmem v.2⟩, fun e => e⟩
  have reach (v : S) : (G.induce S).Reachable rr v := by
    have hv : (v.1 = r ∨ G.Adj r v.1) ∨ v.1 ∈ T ∨ v.1 ∈ Q := by
      simpa [S, or_assoc] using v.2
    rcases hv with (he | he) | ht | hq
    · rw [show v = rr from Subtype.ext he]
    · exact (show (G.induce S).Adj rr v from he).reachable
    · exact treach v.1 ht
    · let q : Q := ⟨v.1, hq⟩
      obtain ⟨x, hx, t, ht, e⟩ := hattach q
      exact (treach t ht).trans
        ((show (G.induce S).Adj ⟨t, tmem ht⟩ (f x) from e).reachable.trans
          (hx.symm.map f))
  have : Nonempty S := ⟨rr⟩
  refine ⟨SimpleGraph.Connected.mk (fun x y => (reach x).symm.trans (reach y)), ?_⟩
  intro v
  by_cases hz : G.dist r v = 0
  · obtain rfl := hG.dist_eq_zero_iff.mp hz
    exact Or.inl rr.2
  by_cases ho : G.dist r v = 1
  · exact Or.inl (nmem (dist_eq_one_iff_adj.mp ho))
  by_cases ht : G.dist r v = 2
  · obtain ⟨u, e, hd⟩ := exists_previous_layer G hG r v (by omega)
    exact Or.inr ⟨u, nmem (dist_eq_one_iff_adj.mp (by omega)), e⟩
  have hd : G.dist r v = 3 := by have := hr v; omega
  rcases hcover v hd with hq | ⟨u, hu, e⟩
  · exact Or.inl (qmem hq)
  · exact Or.inr ⟨u, hu.elim tmem qmem, e⟩

/-- Attaching selected second-layer predecessors to all first-layer
vertices connects the retained third layer, and dominates the graph
when the remaining third-layer vertices are covered. -/
theorem radius_three_dominating_by_connected_base (G : SimpleGraph V)
    (hG : G.Connected) (r : V) (hr : ∀ v, G.dist r v ≤ 3)
    (N T Q : Set V)
    (hN : (G.induce N).Connected)
    (hall : ∀ v, G.Adj r v → v ∈ N)
    (hroot : r ∈ N ∨ ∃ u ∈ N, G.Adj u r)
    (hT : ∀ v ∈ T, G.dist r v = 2)
    (hattach : ∀ q : Q, ∃ x : Q, (G.induce Q).Reachable q x ∧
      ∃ t ∈ T, G.Adj t x.1)
    (hcover : ∀ v, G.dist r v = 3 → v ∈ Q ∨ ∃ u ∈ T ∪ Q, G.Adj u v) :
    IsConnectedDominating G (N ∪ T ∪ Q) := by
  let S := N ∪ T ∪ Q
  obtain ⟨b⟩ := hN.nonempty
  let fN : G.induce N →g G.induce S :=
    ⟨fun v => ⟨v.1, by simp [S, v.2]⟩, fun e => e⟩
  let rr : S := fN b
  have nmem {u : V} (e : G.Adj r u) : u ∈ S := by simp [S, hall u e]
  have tmem {t : V} (ht : t ∈ T) : t ∈ S := by simp [S, ht]
  have qmem {q : V} (hq : q ∈ Q) : q ∈ S := by simp [S, hq]
  have treach (t : V) (ht : t ∈ T) :
      (G.induce S).Reachable rr ⟨t, tmem ht⟩ := by
    obtain ⟨u, e, hd⟩ := exists_previous_layer G hG r t (by rw [hT t ht]; decide)
    have e₁ : G.Adj r u := dist_eq_one_iff_adj.mp (by have := hT t ht; omega)
    let uu : N := ⟨u, hall u e₁⟩
    exact ((hN b uu).map fN).trans
      (show (G.induce S).Adj (fN uu) ⟨t, tmem ht⟩ from e).reachable
  let f : G.induce Q →g G.induce S :=
    ⟨fun v => ⟨v.1, qmem v.2⟩, fun e => e⟩
  have reach (v : S) : (G.induce S).Reachable rr v := by
    have hv : v.1 ∈ N ∨ v.1 ∈ T ∨ v.1 ∈ Q :=
      (show (v.1 ∈ N ∨ v.1 ∈ T) ∨ v.1 ∈ Q from v.2).elim
        (fun h => h.elim Or.inl (fun ht => Or.inr (Or.inl ht)))
        (fun hq => Or.inr (Or.inr hq))
    rcases hv with hn | ht | hq
    · exact (hN b ⟨v.1, hn⟩).map fN
    · exact treach v.1 ht
    · let q : Q := ⟨v.1, hq⟩
      obtain ⟨x, hx, t, ht, e⟩ := hattach q
      exact (treach t ht).trans
        ((show (G.induce S).Adj ⟨t, tmem ht⟩ (f x) from e).reachable.trans
          (hx.symm.map f))
  have : Nonempty S := ⟨rr⟩
  refine ⟨SimpleGraph.Connected.mk (fun x y => (reach x).symm.trans (reach y)), ?_⟩
  intro v
  by_cases hz : G.dist r v = 0
  · obtain rfl := hG.dist_eq_zero_iff.mp hz
    rcases hroot with h | ⟨u, hu, e⟩
    · exact Or.inl (by simp [h])
    · exact Or.inr ⟨u, by simp [hu], e⟩
  by_cases ho : G.dist r v = 1
  · exact Or.inl (nmem (dist_eq_one_iff_adj.mp ho))
  by_cases ht : G.dist r v = 2
  · obtain ⟨u, e, hd⟩ := exists_previous_layer G hG r v (by omega)
    exact Or.inr ⟨u, nmem (dist_eq_one_iff_adj.mp (by omega)), e⟩
  have hd : G.dist r v = 3 := by have := hr v; omega
  rcases hcover v hd with hq | ⟨u, hu, e⟩
  · exact Or.inl (qmem hq)
  · exact Or.inr ⟨u, hu.elim tmem qmem, e⟩

/-- The ordinary three-layer connected domination bound. Representatives
need not be canonical, but must cover the components of the retained set. -/
theorem radius_three_dominating_budget [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 3)
    (I Q R U : Finset V)
    (hQ : ∀ q ∈ Q, G.dist r q = 3 ∧ q ∉ I)
    (hRQ : R ⊆ Q)
    (hR : ∀ q : (Q : Set V), ∃ x : (Q : Set V), x.1 ∈ R ∧
      (G.induce (Q : Set V)).Reachable q x)
    (hU : ∀ u ∈ U, G.dist r u = 3)
    (hcover : ∀ v, G.dist r v = 3 →
      v ∈ Q ∨ v ∈ U ∨ ∃ q ∈ Q, G.Adj q v) :
    ∃ D : Finset V, IsConnectedDominating G (D : Set V) ∧
      (D.filter (fun v => Even (G.dist r v) ∨ v ∈ I)).card ≤
        1 + (I.filter (G.Adj r)).card + R.card + U.card := by
  classical
  let N := Finset.univ.filter (G.Adj r)
  let X := R ∪ U
  have hex (x : {x // x ∈ X}) : ∃ t, G.Adj t x.1 ∧ G.dist r t = 2 := by
    have hd : G.dist r x.1 = 3 := (Finset.mem_union.mp x.2).elim
      (fun hx => (hQ x.1 (hRQ hx)).1) (hU x.1)
    obtain ⟨t, he, ht⟩ := exists_previous_layer G hG r x.1 (by rw [hd]; decide)
    exact ⟨t, he, by omega⟩
  choose pred hpred using hex
  let T := X.attach.image pred
  have htc : T.card ≤ R.card + U.card :=
    (Finset.card_image_le.trans (by rw [Finset.card_attach]; exact Finset.card_union_le R U))
  have hTd (v : V) (hv : v ∈ T) : G.dist r v = 2 := by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv
    exact (hpred x).2
  have hxT {x : V} (hx : x ∈ X) : ∃ t ∈ T, G.Adj t x :=
    ⟨pred ⟨x, hx⟩, Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩,
      (hpred ⟨x, hx⟩).1⟩
  let D := ((insert r N) ∪ T) ∪ Q
  have hset : (D : Set V) = (({r} ∪ {u | G.Adj r u}) ∪ (T : Set V) ∪ (Q : Set V)) := by
    ext v
    simp [D, N, or_assoc]
  refine ⟨D, ?_, ?_⟩
  · rw [hset]
    apply radius_three_dominating_by_layer_attachment G hG r hr (T : Set V) (Q : Set V) hTd
    · intro q
      obtain ⟨x, hx, hrx⟩ := hR q
      exact ⟨x, hrx, hxT (Finset.mem_union_left _ hx)⟩
    · intro v hv
      rcases hcover v hv with hq | hu | ⟨q, hq, e⟩
      · exact Or.inl hq
      · obtain ⟨t, ht, e⟩ := hxT (Finset.mem_union_right _ hu)
        exact Or.inr ⟨t, Or.inl ht, e⟩
      · exact Or.inr ⟨q, Or.inr hq, e⟩
  · have hs : (D.filter (fun v => Even (G.dist r v) ∨ v ∈ I)) ⊆
        insert r ((I.filter (G.Adj r)) ∪ T) := by
      intro v hv
      obtain ⟨hv, hp⟩ := Finset.mem_filter.mp hv
      rcases Finset.mem_union.mp hv with h | hq
      · rcases Finset.mem_union.mp h with hm | ht
        · rcases Finset.mem_insert.mp hm with rfl | hn
          · exact Finset.mem_insert_self _ _
          · have e : G.Adj r v := by simpa [N] using hn
            have ho : ¬ Even (G.dist r v) := by rw [dist_eq_one_iff_adj.mpr e]; decide
            exact Finset.mem_insert_of_mem
              (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp.resolve_left ho, e⟩))
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ ht)
      · obtain ⟨he, hi⟩ := hQ v hq
        rw [he] at hp
        have ho : ¬ Even (3 : ℕ) := by decide
        exact (hi (hp.resolve_left ho)).elim
    have h1 := Finset.card_le_card hs
    have h2 := Finset.card_insert_le r ((I.filter (G.Adj r)) ∪ T)
    have h3 := Finset.card_union_le (I.filter (G.Adj r)) T
    omega

/-- The ordinary three-layer connected domination bound. Representatives
need not be canonical, but must cover the components of the retained set. -/
theorem radius_three_dominating_budget_of_connected_neighbors [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 3)
    (hn : (G.induce {u | G.Adj r u}).Connected)
    (I Q R U : Finset V)
    (hQ : ∀ q ∈ Q, G.dist r q = 3 ∧ q ∉ I)
    (hRQ : R ⊆ Q)
    (hR : ∀ q : (Q : Set V), ∃ x : (Q : Set V), x.1 ∈ R ∧
      (G.induce (Q : Set V)).Reachable q x)
    (hU : ∀ u ∈ U, G.dist r u = 3)
    (hcover : ∀ v, G.dist r v = 3 →
      v ∈ Q ∨ v ∈ U ∨ ∃ q ∈ Q, G.Adj q v) :
    ∃ D : Finset V, IsConnectedDominating G (D : Set V) ∧
      (D.filter (fun v => Even (G.dist r v) ∨ v ∈ I)).card ≤
        (I.filter (G.Adj r)).card + R.card + U.card := by
  classical
  let N := Finset.univ.filter (G.Adj r)
  let X := R ∪ U
  have hex (x : {x // x ∈ X}) : ∃ t, G.Adj t x.1 ∧ G.dist r t = 2 := by
    have hd : G.dist r x.1 = 3 := (Finset.mem_union.mp x.2).elim
      (fun hx => (hQ x.1 (hRQ hx)).1) (hU x.1)
    obtain ⟨t, he, ht⟩ := exists_previous_layer G hG r x.1 (by rw [hd]; decide)
    exact ⟨t, he, by omega⟩
  choose pred hpred using hex
  let T := X.attach.image pred
  have htc : T.card ≤ R.card + U.card :=
    (Finset.card_image_le.trans (by rw [Finset.card_attach]; exact Finset.card_union_le R U))
  have hTd (v : V) (hv : v ∈ T) : G.dist r v = 2 := by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv
    exact (hpred x).2
  have hxT {x : V} (hx : x ∈ X) : ∃ t ∈ T, G.Adj t x :=
    ⟨pred ⟨x, hx⟩, Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩,
      (hpred ⟨x, hx⟩).1⟩
  let D := (N ∪ T) ∪ Q
  have hset : (D : Set V) = ({u | G.Adj r u} ∪ (T : Set V) ∪ (Q : Set V)) := by
    ext v
    simp [D, N, or_assoc]
  refine ⟨D, ?_, ?_⟩
  · rw [hset]
    have hroot : r ∈ {u | G.Adj r u} ∨ ∃ u ∈ {u | G.Adj r u}, G.Adj u r := by
      obtain ⟨u⟩ := hn.nonempty
      exact Or.inr ⟨u.1, u.2, show G.Adj u.1 r from (show G.Adj r u.1 from u.2).symm⟩
    apply radius_three_dominating_by_connected_base G hG r hr {u | G.Adj r u}
      (T : Set V) (Q : Set V) hn (fun _ e => e) hroot hTd
    · intro q
      obtain ⟨x, hx, hrx⟩ := hR q
      exact ⟨x, hrx, hxT (Finset.mem_union_left _ hx)⟩
    · intro v hv
      rcases hcover v hv with hq | hu | ⟨q, hq, e⟩
      · exact Or.inl hq
      · obtain ⟨t, ht, e⟩ := hxT (Finset.mem_union_right _ hu)
        exact Or.inr ⟨t, Or.inl ht, e⟩
      · exact Or.inr ⟨q, Or.inr hq, e⟩
  · have hs : (D.filter (fun v => Even (G.dist r v) ∨ v ∈ I)) ⊆
        (I.filter (G.Adj r)) ∪ T := by
      intro v hv
      obtain ⟨hv, hp⟩ := Finset.mem_filter.mp hv
      rcases Finset.mem_union.mp hv with h | hq
      · rcases Finset.mem_union.mp h with hm | ht
        · have e : G.Adj r v := by simpa [N] using hm
          have ho : ¬ Even (G.dist r v) := by rw [dist_eq_one_iff_adj.mpr e]; decide
          exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp.resolve_left ho, e⟩)
        · exact Finset.mem_union_right _ ht
      · obtain ⟨he, hi⟩ := hQ v hq
        rw [he] at hp
        have ho : ¬ Even (3 : ℕ) := by decide
        exact (hi (hp.resolve_left ho)).elim
    have h1 := Finset.card_le_card hs
    have h3 := Finset.card_union_le (I.filter (G.Adj r)) T
    omega

/-- Choose an independent transversal of the connected components of an
induced finite subgraph, in the ambient vertex type. -/
theorem exists_independent_component_representatives [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (Q : Finset V) :
    ∃ R : Finset V, R ⊆ Q ∧ G.IsIndepSet (R : Set V) ∧
      (∀ q : (Q : Set V), ∃ x : (Q : Set V), x.1 ∈ R ∧
        (G.induce (Q : Set V)).Reachable q x) := by
  classical
  let H := G.induce (Q : Set V)
  let _ : Fintype (Q : Set V) := Fintype.ofFinite _
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hsurj : ∀ c : H.ConnectedComponent, ∃ x, H.connectedComponentMk x = c :=
    fun c => c.ind (fun x => ⟨x, rfl⟩)
  choose rep hrep using hsurj
  let R := Finset.univ.image (fun c => (rep c).1)
  have hval {x : V} (hx : x ∈ R) : ∃ c, (rep c).1 = x := by
    obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hx
    exact ⟨c, hc⟩
  refine ⟨R, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨c, rfl⟩ := hval hx
    exact (rep c).2
  · intro x hx y hy hne hadj
    obtain ⟨cx, rfl⟩ := hval hx
    obtain ⟨cy, rfl⟩ := hval hy
    have he : H.connectedComponentMk (rep cx) = H.connectedComponentMk (rep cy) :=
      ConnectedComponent.sound (show H.Adj (rep cx) (rep cy) from hadj).reachable
    rw [hrep, hrep] at he
    exact hne (congrArg (fun c => (rep c).1) he)
  · intro q
    let c := H.connectedComponentMk q
    refine ⟨rep c, Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩, ?_⟩
    exact ConnectedComponent.exact (hrep c).symm

/-- Radius-three witness theorem when two nonadjacent first-layer
vertices lie outside the independent set. -/
theorem conjecture180_witnesses_of_dist_le_three_of_two_free_neighbors
    [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 3) (I : Finset V) (hI : G.IsIndepSet (I : Set V))
    (x y : V) (hxy : x ≠ y) (hno : ¬ G.Adj x y)
    (hx : G.Adj r x) (hy : G.Adj r y) (hxI : x ∉ I) (hyI : y ∉ I) :
    ∃ (B : Finset V) (T : SimpleGraph V) (_ : DecidableRel T.Adj),
      I.filter (fun v => Even (G.dist r v)) ⊆ B ∧
      (G.induce (B : Set V)).IsBipartite ∧ T ≤ G ∧ T.IsTree ∧
      1 + I.card + (Finset.univ.filter (fun v => Even (G.dist r v))).card ≤
        (Finset.univ.filter (fun v => T.degree v = 1)).card + B.card := by
  classical
  let A := fun v => Even (G.dist r v)
  let paid := fun v => A v ∨ v ∈ I
  let S := I.filter A
  let Ione := I.filter (G.Adj r)
  let Q := Finset.univ.filter (fun v => G.dist r v = 3 ∧ v ∉ I)
  let U := I.filter (fun v => G.dist r v = 3 ∧ ¬ ∃ q ∈ Q, G.Adj q v)
  have hQ : ∀ q ∈ Q, G.dist r q = 3 ∧ q ∉ I := by simp [Q]
  have hU : ∀ u ∈ U, G.dist r u = 3 := by
    intro u hu
    exact (Finset.mem_filter.mp hu).2.1
  obtain ⟨R, hRQ, hiR, hR⟩ := exists_independent_component_representatives G Q
  obtain ⟨D, hD, hDc⟩ := radius_three_dominating_budget G hG r hr I Q R U hQ hRQ hR hU (by
    intro v hv
    by_cases hi : v ∈ I
    · by_cases hc : ∃ q ∈ Q, G.Adj q v
      · exact Or.inr (Or.inr hc)
      · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hi, hv, hc⟩))
    · exact Or.inl (by simp [Q, hv, hi]))
  let P : Finset V := {x,y}
  let J := P ∪ R
  have hdistx : G.dist r x = 1 := dist_eq_one_iff_adj.mpr hx
  have hdisty : G.dist r y = 1 := dist_eq_one_iff_adj.mpr hy
  have hPR : Disjoint P R := Finset.disjoint_left.mpr (by
    intro v hp hv
    have h := (hQ v (hRQ hv)).1
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> omega)
  have hPc : P.card = 2 := by simp [P, hxy]
  have hiP : G.IsIndepSet (P : Set V) := by
    intro u hu v hv hne e
    change u ∈ P at hu
    change v ∈ P at hv
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact hne rfl
    · exact hno e
    · exact hno e.symm
    · exact hne rfl
  have hsep {u v : V} (hu : u ∈ P) (hv : v ∈ R) : ¬ G.Adj u v := by
    intro e
    have h := layer_distance_le_succ_of_adj G hG r e
    have hl := (hQ v (hRQ hv)).1
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> omega
  have hiJ : G.IsIndepSet (J : Set V) := by
    intro u hu v hv hne e
    rcases Finset.mem_union.mp hu with hp | hq <;>
      rcases Finset.mem_union.mp hv with hp' | hq'
    · exact hiP hp hp' hne e
    · exact hsep hp hq' e
    · exact hsep hp' hq e.symm
    · exact hiR hq hq' hne e
  have hIJ : Disjoint I J := Finset.disjoint_left.mpr (by
    intro v hi hv
    rcases Finset.mem_union.mp hv with hp | hq
    · simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact hxI hi
      · exact hyI hi
    · exact (hQ v (hRQ hq)).2 hi)
  let B := I ∪ J
  have hcB : B.card = I.card + 2 + R.card := by
    change (I ∪ (P ∪ R)).card = _
    rw [Finset.card_union_of_disjoint hIJ, Finset.card_union_of_disjoint hPR, hPc]
    omega
  have hiu : Disjoint Ione U := Finset.disjoint_left.mpr (by
    intro v hv hu
    have ho := dist_eq_one_iff_adj.mpr (Finset.mem_filter.mp hv).2
    have ht := hU v hu
    omega)
  have hai : Ione ∪ U ⊆ I.filter (fun v => ¬ A v) := by
    intro v hv
    rcases Finset.mem_union.mp hv with ho | ht
    · obtain ⟨hi, he⟩ := Finset.mem_filter.mp ho
      exact Finset.mem_filter.mpr ⟨hi, by
        change ¬ Even (G.dist r v)
        rw [dist_eq_one_iff_adj.mpr he]
        decide⟩
    · obtain ⟨hi, _⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨hi, by
        change ¬ Even (G.dist r v)
        rw [hU v ht]
        decide⟩
  have hui := Finset.card_le_card hai
  rw [Finset.card_union_of_disjoint hiu] at hui
  have hpart := Finset.card_filter_add_card_filter_not (s := I) (p := A)
  change S.card + (I.filter (fun v => ¬ A v)).card = I.card at hpart
  change (D.filter paid).card ≤ 1 + Ione.card + R.card + U.card at hDc
  apply additive_leaf_bound_of_unrooted_budget G hG I hI A paid (fun _ => Iff.rfl)
  refine ⟨B, (Finset.filter_subset _ _).trans Finset.subset_union_left,
    bipartite_finset_union_of_indepSets G hI hiJ, D, ?_, hD⟩
  change (D.filter paid).card ≤ B.card - 1 - S.card
  omega

/-- Radius-three witness theorem when the open neighborhood of the root
induces a connected subgraph. -/
theorem conjecture180_witnesses_of_dist_le_three_of_connected_neighbors
    [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 3) (I : Finset V) (hI : G.IsIndepSet (I : Set V))
    (hn : (G.induce {u | G.Adj r u}).Connected) :
    ∃ (B : Finset V) (T : SimpleGraph V) (_ : DecidableRel T.Adj),
      I.filter (fun v => Even (G.dist r v)) ⊆ B ∧
      (G.induce (B : Set V)).IsBipartite ∧ T ≤ G ∧ T.IsTree ∧
      1 + I.card + (Finset.univ.filter (fun v => Even (G.dist r v))).card ≤
        (Finset.univ.filter (fun v => T.degree v = 1)).card + B.card := by
  classical
  let A := fun v => Even (G.dist r v)
  let paid := fun v => A v ∨ v ∈ I
  let S := I.filter A
  let Ione := I.filter (G.Adj r)
  let Q := Finset.univ.filter (fun v => G.dist r v = 3 ∧ v ∉ I)
  let U := I.filter (fun v => G.dist r v = 3 ∧ ¬ ∃ q ∈ Q, G.Adj q v)
  have hQ : ∀ q ∈ Q, G.dist r q = 3 ∧ q ∉ I := by simp [Q]
  have hU : ∀ u ∈ U, G.dist r u = 3 := by
    intro u hu
    exact (Finset.mem_filter.mp hu).2.1
  obtain ⟨R, hRQ, hiR, hR⟩ := exists_independent_component_representatives G Q
  obtain ⟨D, hD, hDc⟩ := radius_three_dominating_budget_of_connected_neighbors G hG r hr hn I Q R U hQ hRQ hR hU (by
    intro v hv
    by_cases hi : v ∈ I
    · by_cases hc : ∃ q ∈ Q, G.Adj q v
      · exact Or.inr (Or.inr hc)
      · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hi, hv, hc⟩))
    · exact Or.inl (by simp [Q, hv, hi]))
  have hex : ∃ x : V, x ∉ I ∧ G.dist r x ≤ 1 := by
    by_cases hri : r ∈ I
    · obtain ⟨u⟩ := hn.nonempty
      have e : G.Adj r u.1 := u.2
      exact ⟨u.1, fun hi => hI hri hi e.ne e, (dist_eq_one_iff_adj.mpr e).le⟩
    · exact ⟨r, hri, by simp⟩
  obtain ⟨x, hxI, hx⟩ := hex
  let P : Finset V := {x}
  let J := P ∪ R
  have hPR : Disjoint P R := Finset.disjoint_left.mpr (by
    intro v hp hv
    have h := (hQ v (hRQ hv)).1
    change v ∈ ({x} : Finset V) at hp
    obtain rfl := Finset.mem_singleton.mp hp
    omega)
  have hPc : P.card = 1 := Finset.card_singleton _
  have hiP : G.IsIndepSet (P : Set V) := by
    intro u hu v hv hne
    exact (hne ((Finset.mem_singleton.mp hu).trans (Finset.mem_singleton.mp hv).symm)).elim
  have hsep {u v : V} (hu : u ∈ P) (hv : v ∈ R) : ¬ G.Adj u v := by
    intro e
    have h := layer_distance_le_succ_of_adj G hG r e
    have hl := (hQ v (hRQ hv)).1
    obtain rfl := Finset.mem_singleton.mp hu
    omega
  have hiJ : G.IsIndepSet (J : Set V) := by
    intro u hu v hv hne e
    rcases Finset.mem_union.mp hu with hp | hq <;>
      rcases Finset.mem_union.mp hv with hp' | hq'
    · exact hiP hp hp' hne e
    · exact hsep hp hq' e
    · exact hsep hp' hq e.symm
    · exact hiR hq hq' hne e
  have hIJ : Disjoint I J := Finset.disjoint_left.mpr (by
    intro v hi hv
    rcases Finset.mem_union.mp hv with hp | hq
    · obtain rfl := Finset.mem_singleton.mp hp
      exact hxI hi
    · exact (hQ v (hRQ hq)).2 hi)
  let B := I ∪ J
  have hcB : B.card = I.card + 1 + R.card := by
    change (I ∪ (P ∪ R)).card = _
    rw [Finset.card_union_of_disjoint hIJ, Finset.card_union_of_disjoint hPR, hPc]
    omega
  have hiu : Disjoint Ione U := Finset.disjoint_left.mpr (by
    intro v hv hu
    have ho := dist_eq_one_iff_adj.mpr (Finset.mem_filter.mp hv).2
    have ht := hU v hu
    omega)
  have hai : Ione ∪ U ⊆ I.filter (fun v => ¬ A v) := by
    intro v hv
    rcases Finset.mem_union.mp hv with ho | ht
    · obtain ⟨hi, he⟩ := Finset.mem_filter.mp ho
      exact Finset.mem_filter.mpr ⟨hi, by
        change ¬ Even (G.dist r v)
        rw [dist_eq_one_iff_adj.mpr he]
        decide⟩
    · obtain ⟨hi, _⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨hi, by
        change ¬ Even (G.dist r v)
        rw [hU v ht]
        decide⟩
  have hui := Finset.card_le_card hai
  rw [Finset.card_union_of_disjoint hiu] at hui
  have hpart := Finset.card_filter_add_card_filter_not (s := I) (p := A)
  change S.card + (I.filter (fun v => ¬ A v)).card = I.card at hpart
  change (D.filter paid).card ≤ Ione.card + R.card + U.card at hDc
  apply additive_leaf_bound_of_unrooted_budget G hG I hI A paid (fun _ => Iff.rfl)
  refine ⟨B, (Finset.filter_subset _ _).trans Finset.subset_union_left,
    bipartite_finset_union_of_indepSets G hI hiJ, D, ?_, hD⟩
  change (D.filter paid).card ≤ B.card - 1 - S.card
  omega


/-- When the root is in the prescribed independent set, the
radius-three bound has no further local hypotheses. -/
theorem conjecture180_witnesses_of_dist_le_three_of_root_mem
    [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) (hg : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 3) (I : Finset V) (hi : G.IsIndepSet (I : Set V))
    (hri : r ∈ I) :
    ∃ (B : Finset V) (T : SimpleGraph V) (_ : DecidableRel T.Adj),
      I.filter (fun v => Even (G.dist r v)) ⊆ B ∧
      (G.induce (B : Set V)).IsBipartite ∧ T ≤ G ∧ T.IsTree ∧
      1 + I.card + (Finset.univ.filter (fun v => Even (G.dist r v))).card ≤
        (Finset.univ.filter (fun v => T.degree v = 1)).card + B.card := by
  classical
  let N := {v | G.Adj r v}
  by_cases hn : (G.induce N).Connected
  · exact conjecture180_witnesses_of_dist_le_three_of_connected_neighbors G hg r hr I hi hn
  have hpair : ∃ x y : N, x ≠ y ∧ ¬ (G.induce N).Adj x y := by
    by_contra! h
    obtain ⟨v, hne⟩ := exists_ne r
    have hp := hg.pos_dist_of_ne hne.symm
    obtain ⟨w, e, _⟩ := exists_previous_layer G hg v r (by simpa only [dist_comm] using hp)
    let _ : Nonempty N := ⟨⟨w, e.symm⟩⟩
    exact hn (SimpleGraph.Connected.mk (fun x y => by
      by_cases he : x = y
      · subst y
        exact Reachable.rfl
      · exact (h x y he).reachable))
  obtain ⟨x, y, hxy, hno⟩ := hpair
  have hx : G.Adj r x.1 := x.2
  have hy : G.Adj r y.1 := y.2
  exact conjecture180_witnesses_of_dist_le_three_of_two_free_neighbors G hg r hr I hi
    x.1 y.1 (fun e => hxy (Subtype.ext e)) hno hx hy
    (fun h => hi hri h hx.ne hx) (fun h => hi hri h hy.ne hy)

/-- WOWII #180 when an even-side maximizing root has eccentricity at
most three and either belongs to a maximum independent set or has a
connected open neighborhood. -/
theorem conjecture180_of_max_even_root_dist_le_three_of_local_condition [Fintype V] [Nontrivial V]
    [DecidableEq V] (G : SimpleGraph V) (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 3) (I : Finset V) (hi : G.IsIndepSet (I : Set V))
    (hcard : I.card = G.indepNum)
    (hlocal : r ∈ I ∨ (G.induce {v | G.Adj r v}).Connected)
    (hmax : ∀ x : V, (Finset.univ.filter (fun v => Even (G.dist x v))).card ≤
      (Finset.univ.filter (fun v => Even (G.dist r v))).card) :
    let sizes := Finset.univ.image
      (fun x : V => (Finset.univ.filter (fun v => Even (G.dist x v))).card)
    ∃ (B : Finset V) (T : SimpleGraph V) (_ : DecidableRel T.Adj),
      (G.induce (B : Set V)).IsBipartite ∧ T ≤ G ∧ T.IsTree ∧
      1 + G.indepNum + sizes.max' (by simp [sizes]) ≤
        (Finset.univ.filter (fun v => T.degree v = 1)).card + B.card := by
  classical
  let evenSize := fun x : V => (Finset.univ.filter (fun v => Even (G.dist x v))).card
  let sizes := Finset.univ.image evenSize
  let M := sizes.max' (by simp [sizes])
  obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (show M ∈ sizes from Finset.max'_mem _ _)
  obtain ⟨B, T, i, _, hb, hTG, ht, hbound⟩ :=
    hlocal.elim (conjecture180_witnesses_of_dist_le_three_of_root_mem G hG r hr I hi)
      (conjecture180_witnesses_of_dist_le_three_of_connected_neighbors G hG r hr I hi)
  refine ⟨B, T, i, hb, hTG, ht, ?_⟩
  change 1 + G.indepNum + M ≤ _
  rw [← hx, ← hcard]
  exact (Nat.add_le_add_left (hmax x) (1 + I.card)).trans hbound

end WOWII180

#print axioms WOWII180.radius_three_dominating_budget
#print axioms WOWII180.exists_independent_component_representatives
#print axioms WOWII180.conjecture180_witnesses_of_dist_le_three_of_two_free_neighbors

#print axioms WOWII180.radius_three_dominating_budget_of_connected_neighbors

#print axioms WOWII180.conjecture180_witnesses_of_dist_le_three_of_connected_neighbors

#print axioms WOWII180.conjecture180_witnesses_of_dist_le_three_of_root_mem

#print axioms WOWII180.conjecture180_of_max_even_root_dist_le_three_of_local_condition
