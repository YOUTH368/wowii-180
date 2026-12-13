/-
SPDX-License-Identifier: MIT
Fourth-layer attachment and domination.
-/
import RadiusThreeFinal

namespace WOWII180
open SimpleGraph

variable {V : Type*}

/-- Separate third- and fourth-layer attachment certificates yield a connected
dominating set. Retained fourth-layer vertices can dominate omitted third-layer
vertices, allowing their second-layer predecessor demands to be dropped. -/
theorem radius_four_dominating_by_layer_attachment (G : SimpleGraph V)
    (hG : G.Connected) (r : V) (hr : ∀ v, G.dist r v ≤ 4)
    (T Q F : Set V)
    (hT : ∀ v ∈ T, G.dist r v = 2)
    (hattach : ∀ q : Q, ∃ x : Q, (G.induce Q).Reachable q x ∧
      ∃ t ∈ T, G.Adj t x.1)
    (hattachF : ∀ y : F, ∃ x : F, (G.induce F).Reachable y x ∧
      ∃ q ∈ Q, G.Adj q x.1)
    (hcover₃ : ∀ v, G.dist r v = 3 → v ∈ Q ∨ ∃ u ∈ T ∪ Q ∪ F, G.Adj u v)
    (hcover₄ : ∀ v, G.dist r v = 4 → v ∈ F ∨ ∃ u ∈ Q ∪ F, G.Adj u v) :
    IsConnectedDominating G (({r} ∪ {u | G.Adj r u}) ∪ T ∪ Q ∪ F) := by
  let S := ({r} ∪ {u | G.Adj r u}) ∪ T ∪ Q ∪ F
  let rr : S := ⟨r, by simp [S]⟩
  have nmem {u : V} (e : G.Adj r u) : u ∈ S := by simp [S, e]
  have tmem {t : V} (ht : t ∈ T) : t ∈ S := by simp [S, ht]
  have qmem {q : V} (hq : q ∈ Q) : q ∈ S := by simp [S, hq]
  have fmem {x : V} (hx : x ∈ F) : x ∈ S := by simp [S, hx]
  have treach (t : V) (ht : t ∈ T) :
      (G.induce S).Reachable rr ⟨t, tmem ht⟩ := by
    obtain ⟨u, e, hd⟩ := exists_previous_layer G hG r t (by rw [hT t ht]; decide)
    have e₁ : G.Adj r u := dist_eq_one_iff_adj.mp (by have := hT t ht; omega)
    let uu : S := ⟨u, nmem e₁⟩
    exact (show (G.induce S).Adj rr uu from e₁).reachable.trans
      (show (G.induce S).Adj uu ⟨t, tmem ht⟩ from e).reachable
  let f : G.induce Q →g G.induce S :=
    ⟨fun v => ⟨v.1, qmem v.2⟩, fun e => e⟩
  have qreach (q : Q) : (G.induce S).Reachable rr (f q) := by
    obtain ⟨x, hx, t, ht, e⟩ := hattach q
    exact (treach t ht).trans
      ((show (G.induce S).Adj ⟨t, tmem ht⟩ (f x) from e).reachable.trans
        (hx.symm.map f))
  let emb : G.induce F →g G.induce S :=
    ⟨fun x => ⟨x.1, fmem x.2⟩, fun e => e⟩
  have reach (v : S) : (G.induce S).Reachable rr v := by
    have hv : (v.1 = r ∨ G.Adj r v.1) ∨ v.1 ∈ T ∨ v.1 ∈ Q ∨ v.1 ∈ F := by
      simpa [S, or_assoc] using v.2
    rcases hv with (he | he) | ht | hq | hf
    · rw [show v = rr from Subtype.ext he]
    · exact (show (G.induce S).Adj rr v from he).reachable
    · exact treach v.1 ht
    · exact qreach ⟨v.1, hq⟩
    · let y : F := ⟨v.1, hf⟩
      obtain ⟨x, hx, q, hq, e⟩ := hattachF y
      exact (qreach ⟨q, hq⟩).trans
        ((show (G.induce S).Adj (f ⟨q, hq⟩) (emb x) from e).reachable.trans
          (hx.symm.map emb))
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
  by_cases h₃ : G.dist r v = 3
  · rcases hcover₃ v h₃ with hq | ⟨u, hu, e⟩
    · exact Or.inl (qmem hq)
    · exact Or.inr ⟨u, hu.elim (fun h => h.elim tmem qmem) fmem, e⟩
  have h₄ : G.dist r v = 4 := by have := hr v; omega
  rcases hcover₄ v h₄ with hf | ⟨u, hu, e⟩
  · exact Or.inl (fmem hf)
  · exact Or.inr ⟨u, hu.elim qmem fmem, e⟩

/-- Count paid vertices in the four-layer attachment construction.
The choice of the actual second-layer set permits both shared predecessors
and removal of demands already dominated from the fourth layer. -/
theorem radius_four_dominating_budget [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I T Z F : Finset V)
    (hT : ∀ v ∈ T, G.dist r v = 2)
    (hZ : ∀ v ∈ Z, G.dist r v = 3)
    (hattach : ∀ q : (Z : Set V), ∃ x : (Z : Set V),
      (G.induce (Z : Set V)).Reachable q x ∧ ∃ t ∈ T, G.Adj t x.1)
    (hattachF : ∀ y : (F : Set V), ∃ x : (F : Set V),
      (G.induce (F : Set V)).Reachable y x ∧ ∃ q ∈ Z, G.Adj q x.1)
    (hcover₃ : ∀ v, G.dist r v = 3 → v ∈ Z ∨ ∃ u ∈ T ∪ Z ∪ F, G.Adj u v)
    (hcover₄ : ∀ v, G.dist r v = 4 → v ∈ F ∨ ∃ u ∈ Z ∪ F, G.Adj u v) :
    ∃ D : Finset V, IsConnectedDominating G (D : Set V) ∧
      (D.filter (fun v => Even (G.dist r v) ∨ v ∈ I)).card ≤
        1 + (I.filter (G.Adj r)).card + T.card + (Z ∩ I).card + F.card := by
  classical
  let N := Finset.univ.filter (G.Adj r)
  let D := insert r N ∪ T ∪ Z ∪ F
  have hset : (D : Set V) = ({r} ∪ {u | G.Adj r u}) ∪ (T : Set V) ∪ (Z : Set V) ∪ (F : Set V) := by
    ext v
    simp [D, N, or_assoc]
  refine ⟨D, ?_, ?_⟩
  · rw [hset]
    exact radius_four_dominating_by_layer_attachment G hG r hr (T : Set V) (Z : Set V) (F : Set V)
      hT hattach hattachF
      (by simpa only [Set.mem_union, Finset.mem_union, Finset.mem_coe] using hcover₃)
      (by simpa only [Set.mem_union, Finset.mem_union, Finset.mem_coe] using hcover₄)
  · let P := I.filter (G.Adj r)
    have hs : D.filter (fun v => Even (G.dist r v) ∨ v ∈ I) ⊆
        insert r P ∪ T ∪ (Z ∩ I) ∪ F := by
      intro v hv
      obtain ⟨hv, hp⟩ := Finset.mem_filter.mp hv
      have h : ((v ∈ insert r N ∨ v ∈ T) ∨ v ∈ Z) ∨ v ∈ F := by
        simpa only [D, Finset.mem_union] using hv
      rw [Finset.mem_union, Finset.mem_union, Finset.mem_union]
      rcases h with ((hn | ht) | hz) | hf
      · rcases Finset.mem_insert.mp hn with rfl | hnv
        · exact Or.inl (Or.inl (Or.inl (Finset.mem_insert_self _ _)))
        · have e := (Finset.mem_filter.mp hnv).2
          have ho : ¬ Even (G.dist r v) := by rw [dist_eq_one_iff_adj.mpr e]; decide
          exact Or.inl (Or.inl (Or.inl (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
            ⟨hp.resolve_left ho, e⟩))))
      · exact Or.inl (Or.inl (Or.inr ht))
      · have ho : ¬ Even (G.dist r v) := by rw [hZ v hz]; decide
        exact Or.inl (Or.inr (Finset.mem_inter.mpr ⟨hz, hp.resolve_left ho⟩))
      · exact Or.inr hf
    have h := Finset.card_le_card hs
    have hF := Finset.card_union_le (insert r P ∪ T ∪ (Z ∩ I)) F
    have hUZ := Finset.card_union_le (insert r P ∪ T) (Z ∩ I)
    have hUT := Finset.card_union_le (insert r P) T
    have hP := Finset.card_insert_le r P
    change _ ≤ 1 + P.card + T.card + (Z ∩ I).card + F.card
    omega

/-- If the first layer is connected, the fourth-layer attachment can omit the root. -/
theorem radius_four_dominating_by_connected_neighbors (G : SimpleGraph V)
    (hG : G.Connected) (r : V) (hr : ∀ v, G.dist r v ≤ 4)
    (hn : (G.induce {u | G.Adj r u}).Connected)
    (T Q F : Set V)
    (hT : ∀ v ∈ T, G.dist r v = 2)
    (hattach : ∀ q : Q, ∃ x : Q, (G.induce Q).Reachable q x ∧
      ∃ t ∈ T, G.Adj t x.1)
    (hattachF : ∀ y : F, ∃ x : F, (G.induce F).Reachable y x ∧
      ∃ q ∈ Q, G.Adj q x.1)
    (hcover₃ : ∀ v, G.dist r v = 3 → v ∈ Q ∨ ∃ u ∈ T ∪ Q ∪ F, G.Adj u v)
    (hcover₄ : ∀ v, G.dist r v = 4 → v ∈ F ∨ ∃ u ∈ Q ∪ F, G.Adj u v) :
    IsConnectedDominating G ({u | G.Adj r u} ∪ T ∪ Q ∪ F) := by
  let S := {u | G.Adj r u} ∪ T ∪ Q ∪ F
  let N := {u | G.Adj r u}
  obtain ⟨b⟩ := hn.nonempty
  let embN : G.induce N →g G.induce S :=
    ⟨fun v => ⟨v.1, by simp [S]⟩, fun e => e⟩
  let rr : S := embN b
  have nmem {u : V} (e : G.Adj r u) : u ∈ S := by simp [S, e]
  have tmem {t : V} (ht : t ∈ T) : t ∈ S := by simp [S, ht]
  have qmem {q : V} (hq : q ∈ Q) : q ∈ S := by simp [S, hq]
  have fmem {x : V} (hx : x ∈ F) : x ∈ S := by simp [S, hx]
  have treach (t : V) (ht : t ∈ T) :
      (G.induce S).Reachable rr ⟨t, tmem ht⟩ := by
    obtain ⟨u, e, hd⟩ := exists_previous_layer G hG r t (by rw [hT t ht]; decide)
    have e₁ : G.Adj r u := dist_eq_one_iff_adj.mp (by have := hT t ht; omega)
    let uu : N := ⟨u, e₁⟩
    exact ((hn b uu).map embN).trans
      (show (G.induce S).Adj (embN uu) ⟨t, tmem ht⟩ from e).reachable
  let f : G.induce Q →g G.induce S :=
    ⟨fun v => ⟨v.1, qmem v.2⟩, fun e => e⟩
  have qreach (q : Q) : (G.induce S).Reachable rr (f q) := by
    obtain ⟨x, hx, t, ht, e⟩ := hattach q
    exact (treach t ht).trans
      ((show (G.induce S).Adj ⟨t, tmem ht⟩ (f x) from e).reachable.trans
        (hx.symm.map f))
  let emb : G.induce F →g G.induce S :=
    ⟨fun x => ⟨x.1, fmem x.2⟩, fun e => e⟩
  have reach (v : S) : (G.induce S).Reachable rr v := by
    have hv : G.Adj r v.1 ∨ v.1 ∈ T ∨ v.1 ∈ Q ∨ v.1 ∈ F := by
      exact (show ((G.Adj r v.1 ∨ v.1 ∈ T) ∨ v.1 ∈ Q) ∨ v.1 ∈ F from v.2).elim
        (fun h => h.elim (fun h => h.elim Or.inl (fun h => Or.inr (Or.inl h)))
          (fun h => Or.inr (Or.inr (Or.inl h)))) (fun h => Or.inr (Or.inr (Or.inr h)))
    rcases hv with he | ht | hq | hf
    · exact (hn b ⟨v.1, he⟩).map embN
    · exact treach v.1 ht
    · exact qreach ⟨v.1, hq⟩
    · let y : F := ⟨v.1, hf⟩
      obtain ⟨x, hx, q, hq, e⟩ := hattachF y
      exact (qreach ⟨q, hq⟩).trans
        ((show (G.induce S).Adj (f ⟨q, hq⟩) (emb x) from e).reachable.trans
          (hx.symm.map emb))
  have : Nonempty S := ⟨rr⟩
  refine ⟨SimpleGraph.Connected.mk (fun x y => (reach x).symm.trans (reach y)), ?_⟩
  intro v
  by_cases hz : G.dist r v = 0
  · obtain rfl := hG.dist_eq_zero_iff.mp hz
    exact Or.inr ⟨b.1, rr.2, (show G.Adj r b.1 from b.2).symm⟩
  by_cases ho : G.dist r v = 1
  · exact Or.inl (nmem (dist_eq_one_iff_adj.mp ho))
  by_cases ht : G.dist r v = 2
  · obtain ⟨u, e, hd⟩ := exists_previous_layer G hG r v (by omega)
    exact Or.inr ⟨u, nmem (dist_eq_one_iff_adj.mp (by omega)), e⟩
  by_cases h₃ : G.dist r v = 3
  · rcases hcover₃ v h₃ with hq | ⟨u, hu, e⟩
    · exact Or.inl (qmem hq)
    · exact Or.inr ⟨u, hu.elim (fun h => h.elim tmem qmem) fmem, e⟩
  have h₄ : G.dist r v = 4 := by have := hr v; omega
  rcases hcover₄ v h₄ with hf | ⟨u, hu, e⟩
  · exact Or.inl (fmem hf)
  · exact Or.inr ⟨u, hu.elim qmem fmem, e⟩

/-- The finite connected-neighborhood budget saves the cost of the root. -/
theorem radius_four_dominating_budget_of_connected_neighbors [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4)
    (hn : (G.induce {u | G.Adj r u}).Connected) (I T Z F : Finset V)
    (hT : ∀ v ∈ T, G.dist r v = 2)
    (hZ : ∀ v ∈ Z, G.dist r v = 3)
    (hattach : ∀ q : (Z : Set V), ∃ x : (Z : Set V),
      (G.induce (Z : Set V)).Reachable q x ∧ ∃ t ∈ T, G.Adj t x.1)
    (hattachF : ∀ y : (F : Set V), ∃ x : (F : Set V),
      (G.induce (F : Set V)).Reachable y x ∧ ∃ q ∈ Z, G.Adj q x.1)
    (hcover₃ : ∀ v, G.dist r v = 3 → v ∈ Z ∨ ∃ u ∈ T ∪ Z ∪ F, G.Adj u v)
    (hcover₄ : ∀ v, G.dist r v = 4 → v ∈ F ∨ ∃ u ∈ Z ∪ F, G.Adj u v) :
    ∃ D : Finset V, IsConnectedDominating G (D : Set V) ∧
      (D.filter (fun v => Even (G.dist r v) ∨ v ∈ I)).card ≤
        (I.filter (G.Adj r)).card + T.card + (Z ∩ I).card + F.card := by
  classical
  let N := Finset.univ.filter (G.Adj r)
  let D := N ∪ T ∪ Z ∪ F
  have hset : (D : Set V) = {u | G.Adj r u} ∪ (T : Set V) ∪ (Z : Set V) ∪ (F : Set V) := by
    ext v
    simp [D, N, or_assoc]
  refine ⟨D, ?_, ?_⟩
  · rw [hset]
    exact radius_four_dominating_by_connected_neighbors G hG r hr hn (T : Set V) (Z : Set V) (F : Set V)
      hT hattach hattachF
      (by simpa only [Set.mem_union, Finset.mem_union, Finset.mem_coe] using hcover₃)
      (by simpa only [Set.mem_union, Finset.mem_union, Finset.mem_coe] using hcover₄)
  · let P := I.filter (G.Adj r)
    have hs : D.filter (fun v => Even (G.dist r v) ∨ v ∈ I) ⊆
        P ∪ T ∪ (Z ∩ I) ∪ F := by
      intro v hv
      obtain ⟨hv, hp⟩ := Finset.mem_filter.mp hv
      have h : ((v ∈ N ∨ v ∈ T) ∨ v ∈ Z) ∨ v ∈ F := by
        simpa only [D, Finset.mem_union] using hv
      rw [Finset.mem_union, Finset.mem_union, Finset.mem_union]
      rcases h with ((hm | ht) | hz) | hf
      · have e := (Finset.mem_filter.mp hm).2
        have ho : ¬ Even (G.dist r v) := by rw [dist_eq_one_iff_adj.mpr e]; decide
        exact Or.inl (Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hp.resolve_left ho, e⟩)))
      · exact Or.inl (Or.inl (Or.inr ht))
      · have ho : ¬ Even (G.dist r v) := by rw [hZ v hz]; decide
        exact Or.inl (Or.inr (Finset.mem_inter.mpr ⟨hz, hp.resolve_left ho⟩))
      · exact Or.inr hf
    have h := Finset.card_le_card hs
    have hF := Finset.card_union_le (P ∪ T ∪ (Z ∩ I)) F
    have hUZ := Finset.card_union_le (P ∪ T) (Z ∩ I)
    have hUT := Finset.card_union_le P T
    change _ ≤ P.card + T.card + (Z ∩ I).card + F.card
    omega

/-- Choose second-layer predecessors for a finite family of third-layer demands. -/
theorem exists_predecessor_cover [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (r : V) (E : Finset V)
    (he : ∀ v ∈ E, G.dist r v = 3) :
    ∃ T : Finset V, T.card ≤ E.card ∧ (∀ a ∈ T, G.dist r a = 2) ∧
      ∀ v ∈ E, ∃ a ∈ T, G.Adj a v := by
  classical
  have hex (v : {v // v ∈ E}) : ∃ a, G.Adj a v.1 ∧ G.dist r a = 2 := by
    have hv := he v.1 v.2
    obtain ⟨a, ha, hdist⟩ := exists_previous_layer G hG r v.1 (by omega)
    exact ⟨a, ha, by omega⟩
  choose p hp using hex
  let T := E.attach.image p
  refine ⟨T, Finset.card_image_le.trans (by simp), ?_, ?_⟩
  · intro a ha
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp ha
    exact (hp v).2
  · intro v hv
    exact ⟨p ⟨v,hv⟩, Finset.mem_image.mpr ⟨⟨v,hv⟩, Finset.mem_attach _ _, rfl⟩,
      (hp ⟨v,hv⟩).1⟩

/-- An already shared predecessor saves one vertex in the chosen cover. -/
theorem exists_predecessor_cover_of_shared [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (r : V) (E : Finset V)
    (he : ∀ v ∈ E, G.dist r v = 3) (x y a : V)
    (hx : x ∈ E) (hy : y ∈ E) (hxy : x ≠ y)
    (ha : G.dist r a = 2) (hax : G.Adj a x) (hay : G.Adj a y) :
    ∃ T : Finset V, T.card + 1 ≤ E.card ∧ (∀ b ∈ T, G.dist r b = 2) ∧
      ∀ v ∈ E, ∃ b ∈ T, G.Adj b v := by
  classical
  let E' := (E.erase x).erase y
  have he' : ∀ v ∈ E', G.dist r v = 3 :=
    fun v hv => he v (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv))
  obtain ⟨T, hcard, hd, hcov⟩ := exists_predecessor_cover G hG r E' he'
  have hy' : y ∈ E.erase x := Finset.mem_erase.mpr ⟨hxy.symm,hy⟩
  have hc₁ := Finset.card_erase_of_mem hx
  have hc₂ := Finset.card_erase_of_mem hy'
  have hc₃ := Finset.card_pos.mpr ⟨y,hy'⟩
  have htc := Finset.card_insert_le a T
  refine ⟨insert a T, by change T.card ≤ ((E.erase x).erase y).card at hcard; omega, ?_, ?_⟩
  · intro b hb
    rcases Finset.mem_insert.mp hb with rfl | h
    · exact ha
    · exact hd b h
  · intro v hv
    by_cases hvx : v = x
    · exact ⟨a, Finset.mem_insert_self _ _, hvx ▸ hax⟩
    by_cases hvy : v = y
    · exact ⟨a, Finset.mem_insert_self _ _, hvy ▸ hay⟩
    obtain ⟨b, hb, eb⟩ := hcov v (Finset.mem_erase.mpr ⟨hvy, Finset.mem_erase.mpr ⟨hvx, hv⟩⟩)
    exact ⟨b, Finset.mem_insert_of_mem hb, eb⟩

/-- Free third-layer components attach through representatives; soft paid
points attach to those components, and retained hard paid points attach
through their own live predecessor demands. -/
theorem radius_four_upper_attachment [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (Q J P R T : Finset V)
    (hR : ∀ q : (Q : Set V), ∃ x : (Q : Set V),
      x.1 ∈ R ∧ (G.induce (Q : Set V)).Reachable q x)
    (hJ : ∀ j ∈ J, ∃ q ∈ Q, G.Adj j q)
    (hcov : ∀ v ∈ R ∪ P, ∃ t ∈ T, G.Adj t v) :
    let Z := Q ∪ J ∪ P
    ∀ q : (Z : Set V), ∃ x : (Z : Set V),
      (G.induce (Z : Set V)).Reachable q x ∧ ∃ t ∈ T, G.Adj t x.1 := by
  classical
  let Z := Q ∪ J ∪ P
  let f : G.induce (Q : Set V) →g G.induce (Z : Set V) :=
    ⟨fun x => ⟨x.1, Finset.mem_union_left _ (Finset.mem_union_left _ x.2)⟩, fun e => e⟩
  have reachQ (q : (Q : Set V)) : ∃ x : (Z : Set V),
      (G.induce (Z : Set V)).Reachable (f q) x ∧ ∃ t ∈ T, G.Adj t x.1 := by
    obtain ⟨x, hx, hreach⟩ := hR q
    exact ⟨f x, hreach.map f, hcov x.1 (Finset.mem_union_left _ hx)⟩
  change ∀ q : (Z : Set V), _
  intro v
  have hm : (v.1 ∈ Q ∨ v.1 ∈ J) ∨ v.1 ∈ P := by
    exact Finset.mem_union.mp v.2 |>.imp Finset.mem_union.mp id
  rcases hm with (hq | hj) | hp
  · exact reachQ ⟨v.1, hq⟩
  · obtain ⟨q, hq, e⟩ := hJ v.1 hj
    let qq : (Q : Set V) := ⟨q, hq⟩
    obtain ⟨x, hx, htx⟩ := reachQ qq
    exact ⟨x, (show (G.induce (Z : Set V)).Adj v (f qq) from e).reachable.trans hx, htx⟩
  · exact ⟨v, Reachable.rfl, hcov v.1 (Finset.mem_union_right _ hp)⟩

/-- The free points in the third layer. -/
noncomputable def radius4Q [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : V) (I : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => G.dist r v = 3 ∧ v ∉ I)

/-- Third-layer independent-set points adjacent to the free third layer. -/
noncomputable def radius4J [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : V) (I : Finset V) : Finset V := by
  classical
  exact I.filter (fun v => G.dist r v = 3 ∧ ∃ q ∈ radius4Q G r I, G.Adj v q)

/-- Third-layer independent-set points with their own predecessor demand. -/
noncomputable def radius4U [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : V) (I : Finset V) : Finset V := by
  classical
  exact I.filter (fun v => G.dist r v = 3 ∧ ¬ ∃ q ∈ radius4Q G r I, G.Adj v q)

/-- Fourth-layer points not covered by the free or soft paid third layer. -/
noncomputable def radius4W [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : V) (I : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => G.dist r v = 4 ∧
    ¬ ∃ q ∈ radius4Q G r I ∪ radius4J G r I, G.Adj q v)

/-- A retained fourth-layer point can replace the predecessor of an omitted
hard paid third-layer point. The remaining hard paid points and the free
component representatives determine the live predecessor demands. -/
theorem radius_four_standard_budget [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I : Finset V)
    (O P R T F : Finset V)
    (hP : P ⊆ radius4U G r I \ O)
    (hO : ∀ u ∈ O, ∃ f ∈ F, G.Adj f u)
    (hR : ∀ q : (radius4Q G r I : Set V), ∃ x : (radius4Q G r I : Set V),
      x.1 ∈ R ∧ (G.induce (radius4Q G r I : Set V)).Reachable q x)
    (hT : ∀ a ∈ T, G.dist r a = 2)
    (hcov : ∀ u ∈ R ∪ (radius4U G r I \ O), ∃ a ∈ T, G.Adj a u)
    (hF : ∀ y : (F : Set V), ∃ x : (F : Set V),
      (G.induce (F : Set V)).Reachable y x ∧
        ∃ z ∈ radius4Q G r I ∪ radius4J G r I ∪ P, G.Adj z x.1)
    (hW : ∀ w ∈ radius4W G r I, w ∈ F ∨
        ∃ z ∈ radius4Q G r I ∪ radius4J G r I ∪ P ∪ F, G.Adj z w)
    (ε : ℕ) (hε : ε = 1 ∨ (ε = 0 ∧ (G.induce {u | G.Adj r u}).Connected)) :
    ∃ D : Finset V, IsConnectedDominating G (D : Set V) ∧
      (D.filter (fun v => Even (G.dist r v) ∨ v ∈ I)).card ≤
        ε + (I.filter (G.Adj r)).card + T.card + (radius4J G r I).card + P.card + F.card := by
  classical
  let Q := radius4Q G r I
  let J := radius4J G r I
  let U := radius4U G r I
  let Z := Q ∪ J ∪ P
  have hq (q : V) (hqmem : q ∈ Q) : G.dist r q = 3 ∧ q ∉ I := by
    simpa [Q, radius4Q] using hqmem
  have hj (j : V) (hjmem : j ∈ J) :
      j ∈ I ∧ G.dist r j = 3 ∧ ∃ q ∈ Q, G.Adj j q := by
    simpa only [J, radius4J, Finset.mem_filter] using hjmem
  have hu (u : V) (humem : u ∈ U) :
      u ∈ I ∧ G.dist r u = 3 ∧ ¬ ∃ q ∈ Q, G.Adj u q := by
    simpa only [U, radius4U, Finset.mem_filter] using humem
  have hZ : ∀ v ∈ Z, G.dist r v = 3 := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv | hp
    · exact (Finset.mem_union.mp hv).elim (fun h => (hq v h).1) (fun h => (hj v h).2.1)
    · exact (hu v (Finset.mem_sdiff.mp (hP hp)).1).2.1
  have attach := radius_four_upper_attachment G Q J P R T hR
    (fun v hv => (hj v hv).2.2) (by
      intro v hv
      exact hcov v ((Finset.mem_union.mp hv).elim (Finset.mem_union_left _)
        (fun h => Finset.mem_union_right _ (hP h))))
  have cov₃ (v : V) (hv : G.dist r v = 3) :
      v ∈ Z ∨ ∃ u ∈ T ∪ Z ∪ F, G.Adj u v := by
    by_cases hi : v ∈ I
    · by_cases hq' : ∃ q ∈ Q, G.Adj v q
      · exact Or.inl (Finset.mem_union_left _
          (Finset.mem_union_right Q (by simpa only [J, radius4J, Finset.mem_filter] using And.intro hi (And.intro hv hq'))))
      · have hU : v ∈ U := by simpa only [U, radius4U, Finset.mem_filter] using And.intro hi (And.intro hv hq')
        by_cases h : v ∈ O
        · obtain ⟨f, hf, e⟩ := hO v h
          exact Or.inr ⟨f, Finset.mem_union_right _ hf, e⟩
        · obtain ⟨t, ht, e⟩ := hcov v
            (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hU,h⟩))
          exact Or.inr ⟨t, Finset.mem_union_left _ (Finset.mem_union_left _ ht), e⟩
    · have hvQ : v ∈ Q := by simp [Q,radius4Q,hv,hi]
      exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ hvQ))
  have cov₄ (v : V) (hv : G.dist r v = 4) :
      v ∈ F ∨ ∃ u ∈ Z ∪ F, G.Adj u v := by
    by_cases h : ∃ z ∈ Q ∪ J, G.Adj z v
    · obtain ⟨z,hz,e⟩ := h
      exact Or.inr ⟨z, Finset.mem_union_left _ (Finset.mem_union_left _ hz), e⟩
    · have hw : v ∈ radius4W G r I := by simpa [radius4W, hv] using h
      exact hW v hw
  have hsize : (Z ∩ I).card ≤ J.card + P.card := by
    have hs : Z ∩ I ⊆ J ∪ P := by
      intro v hv
      obtain ⟨hz, hi⟩ := Finset.mem_inter.mp hv
      rcases Finset.mem_union.mp hz with hz | hp
      · rcases Finset.mem_union.mp hz with hQ' | hJ'
        · exact ((hq v hQ').2 hi).elim
        · exact Finset.mem_union_left _ hJ'
      · exact Finset.mem_union_right _ hp
    exact (Finset.card_le_card hs).trans (Finset.card_union_le J P)
  change (Z ∩ I).card ≤ (radius4J G r I).card + P.card at hsize
  rcases hε with rfl | ⟨rfl, hn⟩
  · obtain ⟨D, hD, hcost⟩ := radius_four_dominating_budget
      G hG r hr I T Z F hT hZ attach hF cov₃ cov₄
    exact ⟨D,hD,by omega⟩
  · obtain ⟨D, hD, hcost⟩ := radius_four_dominating_budget_of_connected_neighbors
      G hG r hr hn I T Z F hT hZ attach hF cov₃ cov₄
    exact ⟨D,hD,by omega⟩

/-- A hard fourth-layer point has a hard paid predecessor and is itself
outside the prescribed independent set. -/
theorem radius4W_has_parent [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (r : V)
    (I : Finset V) (hI : G.IsIndepSet (I : Set V))
    (w : V) (hw : w ∈ radius4W G r I) :
    G.dist r w = 4 ∧ w ∉ I ∧ ∃ u ∈ radius4U G r I, G.Adj u w := by
  classical
  have hd : G.dist r w = 4 ∧
      ¬ ∃ q ∈ radius4Q G r I ∪ radius4J G r I, G.Adj q w := by
    simpa [radius4W] using hw
  obtain ⟨u, e, hu⟩ := exists_previous_layer G hG r w (by have := hd.1; omega)
  have hu₃ : G.dist r u = 3 := by have := hd.1; omega
  have huI : u ∈ I := by
    by_contra hn
    have hq : u ∈ radius4Q G r I := by simp [radius4Q, hu₃, hn]
    exact hd.2 ⟨u, Finset.mem_union_left _ hq, e⟩
  have huU : u ∈ radius4U G r I := by
    apply Finset.mem_filter.mpr
    refine ⟨huI,hu₃,?_⟩
    intro h
    have hj : u ∈ radius4J G r I := Finset.mem_filter.mpr ⟨huI,hu₃,h⟩
    exact hd.2 ⟨u, Finset.mem_union_right _ hj, e⟩
  exact ⟨hd.1, fun h => hI huI h e.ne e, u, huU, e⟩

/-- Convert a paid domination budget above the first- and third-layer
independent-set counts into the pinned leaf/bipartite inequality. -/
theorem radius_four_witnesses_of_budget [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (I : Finset V) (hI : G.IsIndepSet (I : Set V)) (D B : Finset V) (s : ℕ)
    (hD : IsConnectedDominating G (D : Set V))
    (hB : (G.induce (B : Set V)).IsBipartite)
    (hpins : I.filter (fun v => Even (G.dist r v)) ⊆ B)
    (hsize : I.card + s + 1 ≤ B.card)
    (hcost : (D.filter (fun v => Even (G.dist r v) ∨ v ∈ I)).card ≤
      (I.filter (G.Adj r)).card + (I.filter (fun v => G.dist r v = 3)).card + s) :
    ∃ (B : Finset V) (T : SimpleGraph V) (_ : DecidableRel T.Adj),
      I.filter (fun v => Even (G.dist r v)) ⊆ B ∧
      (G.induce (B : Set V)).IsBipartite ∧ T ≤ G ∧ T.IsTree ∧
      1 + I.card + (Finset.univ.filter (fun v => Even (G.dist r v))).card ≤
        (Finset.univ.filter (fun v => T.degree v = 1)).card + B.card := by
  classical
  let A := fun v => Even (G.dist r v)
  let paid := fun v => A v ∨ v ∈ I
  let S := I.filter A
  let L := I.filter (G.Adj r)
  let U := I.filter (fun v => G.dist r v = 3)
  have hd : Disjoint L U := Finset.disjoint_left.mpr (by
    intro v hl hu
    have he := dist_eq_one_iff_adj.mpr (Finset.mem_filter.mp hl).2
    have h₃ := (Finset.mem_filter.mp hu).2
    omega)
  have hsub : L ∪ U ⊆ I.filter (fun v => ¬ A v) := by
    intro v hv
    rcases Finset.mem_union.mp hv with hl | hu
    · obtain ⟨hi, e⟩ := Finset.mem_filter.mp hl
      exact Finset.mem_filter.mpr ⟨hi, by
        change ¬ Even (G.dist r v)
        rw [dist_eq_one_iff_adj.mpr e]
        decide⟩
    · obtain ⟨hi, he⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨hi, by
        change ¬ Even (G.dist r v)
        rw [he]
        decide⟩
  have hh := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd] at hh
  have hpart := Finset.card_filter_add_card_filter_not (s := I) (p := A)
  change S.card + (I.filter (fun v => ¬ A v)).card = I.card at hpart
  change (D.filter paid).card ≤ L.card + U.card + s at hcost
  apply additive_leaf_bound_of_unrooted_budget G hG I hI A paid (fun _ => Iff.rfl)
  refine ⟨B, hpins, hB, D, ?_, hD⟩
  change (D.filter paid).card ≤ B.card - 1 - S.card
  omega

/-- Partition the paid third layer into soft and hard points. -/
theorem radius4J_add_radius4U_card [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : V) (I : Finset V) :
    (radius4J G r I).card + (radius4U G r I).card =
      (I.filter (fun v => G.dist r v = 3)).card := by
  classical
  let K := I.filter (fun v => G.dist r v = 3)
  let p : V → Prop := fun v => ∃ q ∈ radius4Q G r I, G.Adj v q
  have hj : radius4J G r I = K.filter p := by
    ext v
    simp [radius4J, K, p, and_assoc]
  have hu : radius4U G r I = K.filter (fun v => ¬ p v) := by
    ext v
    simp [radius4U, K, p, and_assoc]
  rw [hj,hu]
  exact Finset.card_filter_add_card_filter_not (s := K) (p := p)

/-- Add independent fourth-layer holes, free third-layer representatives and
a disjoint independent bonus set opposite I to obtain a pinned witness. -/
theorem radius4_bipartite_of_extension [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (r : V)
    (I R X Y : Finset V) (hI : G.IsIndepSet (I : Set V))
    (hR : R ⊆ radius4Q G r I) (hiR : G.IsIndepSet (R : Set V))
    (hX : X ⊆ radius4W G r I) (hiX : G.IsIndepSet (X : Set V))
    (hiY : G.IsIndepSet (Y : Set V))
    (hy : ∀ y ∈ Y, y ∉ I ∧ y ∉ R ∧ y ∉ X)
    (hsep : ∀ y ∈ Y, ∀ z ∈ R ∪ X, ¬ G.Adj y z) :
    ∃ B : Finset V, I ⊆ B ∧ (G.induce (B : Set V)).IsBipartite ∧
      B.card = I.card + R.card + X.card + Y.card := by
  classical
  have dataR (v : V) (hv : v ∈ R) : G.dist r v = 3 ∧ v ∉ I := by
    simpa [radius4Q] using hR hv
  have dataX (v : V) (hv : v ∈ X) : G.dist r v = 4 ∧ v ∉ I :=
    ⟨(radius4W_has_parent G hG r I hI v (hX hv)).1, (radius4W_has_parent G hG r I hI v (hX hv)).2.1⟩
  have hRX : Disjoint R X := Finset.disjoint_left.mpr (by
    intro v hv hx
    have h₃ := (dataR v hv).1
    have h₄ := (dataX v hx).1
    omega)
  have hXY : Disjoint (R ∪ X) Y := Finset.disjoint_left.mpr (by
    intro v hv h
    exact (Finset.mem_union.mp hv).elim (hy v h).2.1 (hy v h).2.2)
  have hIXY : Disjoint I ((R ∪ X) ∪ Y) := Finset.disjoint_left.mpr (by
    intro v hv hv'
    rcases Finset.mem_union.mp hv' with hh | hY
    · exact (Finset.mem_union.mp hh).elim (fun h => (dataR v h).2 hv)
        (fun h => (dataX v h).2 hv)
    · exact (hy v hY).1 hv)
  have hcross (x : V) (hx : x ∈ X) (q : V) (hq : q ∈ R) : ¬ G.Adj q x := by
    have hw : G.dist r x = 4 ∧
        ¬ ∃ a ∈ radius4Q G r I ∪ radius4J G r I, G.Adj a x := by
      simpa [radius4W] using hX hx
    exact fun e => hw.2 ⟨q, Finset.mem_union_left _ (hR hq), e⟩
  have hiRX : G.IsIndepSet ((R ∪ X : Finset V) : Set V) := by
    intro v hv w hw hne e
    rcases Finset.mem_union.mp hv with hv | hv <;> rcases Finset.mem_union.mp hw with hw | hw
    · exact hiR hv hw hne e
    · exact hcross w hw v hv e
    · exact hcross v hv w hw e.symm
    · exact hiX hv hw hne e
  have hiRXY : G.IsIndepSet (((R ∪ X) ∪ Y : Finset V) : Set V) := by
    intro v hv w hw hne e
    rcases Finset.mem_union.mp hv with hv | hv <;> rcases Finset.mem_union.mp hw with hw | hw
    · exact hiRX hv hw hne e
    · exact hsep w hw v hv e.symm
    · exact hsep v hv w hw e
    · exact hiY hv hw hne e
  refine ⟨I ∪ ((R ∪ X) ∪ Y), Finset.subset_union_left,
    bipartite_finset_union_of_indepSets G hI hiRXY, ?_⟩
  rw [Finset.card_union_of_disjoint hIXY, Finset.card_union_of_disjoint hXY,
    Finset.card_union_of_disjoint hRX]
  omega

/-- When retaining parents covers all hard holes, the fourth layer itself
need not be retained. The bound exposes a certified predecessor saving. -/
theorem radius_four_parent_cover_budget [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I P R T : Finset V)
    (hP : P ⊆ radius4U G r I)
    (hW : ∀ w ∈ radius4W G r I, ∃ p ∈ P, G.Adj p w)
    (hR : ∀ q : (radius4Q G r I : Set V), ∃ x : (radius4Q G r I : Set V),
      x.1 ∈ R ∧ (G.induce (radius4Q G r I : Set V)).Reachable q x)
    (hT : ∀ a ∈ T, G.dist r a = 2)
    (hcov : ∀ u ∈ R ∪ radius4U G r I, ∃ a ∈ T, G.Adj a u)
    (ε d : ℕ) (hε : ε = 1 ∨ (ε = 0 ∧ (G.induce {u | G.Adj r u}).Connected))
    (hcard : T.card + d ≤ R.card + (radius4U G r I).card) :
    ∃ D : Finset V, IsConnectedDominating G (D : Set V) ∧
      (D.filter (fun v => Even (G.dist r v) ∨ v ∈ I)).card + d ≤
        ε + (I.filter (G.Adj r)).card + (I.filter (fun v => G.dist r v = 3)).card +
          R.card + P.card := by
  classical
  obtain ⟨D, hD, hcost⟩ := radius_four_standard_budget G hG r hr I ∅ P R T ∅
    (by simpa using hP) (by simp) hR hT (by simpa using hcov)
    (by simp) (by
      intro w hw
      obtain ⟨p, hp, e⟩ := hW w hw
      exact Or.inr ⟨p, Finset.mem_union_left _ (Finset.mem_union_right _ hp), e⟩) ε hε
  rw [Finset.card_empty] at hcost
  have hj := radius4J_add_radius4U_card G r I
  exact ⟨D, hD, by omega⟩

/-- Bonus vertices in the first two layers miss all hard holes. Only
separation from free third-layer representatives needs to be checked. -/
theorem radius4_bipartite_of_low_extension [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (r : V)
    (I R X Y : Finset V) (hI : G.IsIndepSet (I : Set V))
    (hR : R ⊆ radius4Q G r I) (hiR : G.IsIndepSet (R : Set V))
    (hX : X ⊆ radius4W G r I) (hiX : G.IsIndepSet (X : Set V))
    (hiY : G.IsIndepSet (Y : Set V))
    (hy : ∀ y ∈ Y, y ∉ I ∧ G.dist r y ≤ 2)
    (hsep : ∀ y ∈ Y, ∀ z ∈ R, G.dist r y = 2 → ¬ G.Adj y z) :
    ∃ B : Finset V, I ⊆ B ∧ (G.induce (B : Set V)).IsBipartite ∧
      B.card = I.card + R.card + X.card + Y.card := by
  classical
  have dr (z : V) (hz : z ∈ R) : G.dist r z = 3 := by
    have h : G.dist r z = 3 ∧ z ∉ I := by simpa [radius4Q] using hR hz
    exact h.1
  have dx (z : V) (hz : z ∈ X) : G.dist r z = 4 :=
    (radius4W_has_parent G hG r I hI z (hX hz)).1
  apply radius4_bipartite_of_extension G hG r I R X Y hI hR hiR hX hiX hiY
  · intro y h
    obtain ⟨hi, hd⟩ := hy y h
    refine ⟨hi, fun hyR => ?_, fun hyX => ?_⟩
    · have := dr y hyR
      omega
    · have := dx y hyX
      omega
  · intro y h z hz e
    have hd := (hy y h).2
    have he := layer_distance_le_succ_of_adj G hG r e
    rcases Finset.mem_union.mp hz with hz | hz
    · have := dr z hz
      exact hsep y h z hz (by omega) e
    · have := dx z hz
      omega

private theorem radius4_indep_singleton [DecidableEq V] (G : SimpleGraph V) (u : V) :
    G.IsIndepSet (({u} : Finset V) : Set V) := by
  intro x hx y hy hne
  exact (hne ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm)).elim

private theorem radius4_indep_pair [DecidableEq V] (G : SimpleGraph V) (u v : V)
    (he : ¬ G.Adj u v) : G.IsIndepSet (({u,v} : Finset V) : Set V) := by
  intro a ha b hb hn e
  have ha' : a = u ∨ a = v := by simpa using ha
  have hb' : b = u ∨ b = v := by simpa using hb
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
  · exact hn rfl
  · exact he e
  · exact he e.symm
  · exact hn rfl

/-- A nonempty fourth-layer obstruction satisfies the pinned WOWII #180
estimate if as many hard parents as independent hard holes suffice
to cover it. There is no condition on the first layer. -/
theorem conjecture180_witnesses_of_dist_le_four_of_parent_cover
    [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I P X : Finset V)
    (hI : G.IsIndepSet (I : Set V))
    (hP : P ⊆ radius4U G r I) (hPn : P.Nonempty)
    (hW : ∀ w ∈ radius4W G r I, ∃ p ∈ P, G.Adj p w)
    (hX : X ⊆ radius4W G r I) (hiX : G.IsIndepSet (X : Set V))
    (hpc : P.card ≤ X.card) :
    ∃ (B : Finset V) (T : SimpleGraph V) (_ : DecidableRel T.Adj),
      I.filter (fun v => Even (G.dist r v)) ⊆ B ∧
      (G.induce (B : Set V)).IsBipartite ∧ T ≤ G ∧ T.IsTree ∧
      1 + I.card + (Finset.univ.filter (fun v => Even (G.dist r v))).card ≤
        (Finset.univ.filter (fun v => T.degree v = 1)).card + B.card := by
  classical
  let Q := radius4Q G r I
  let U := radius4U G r I
  have hpdata (v : V) (hv : v ∈ U) : v ∈ I ∧ G.dist r v = 3 := by
    have h : v ∈ I ∧ G.dist r v = 3 ∧ ¬ ∃ q ∈ Q, G.Adj v q := by
      simpa only [U, radius4U, Finset.mem_filter] using hv
    exact ⟨h.1,h.2.1⟩
  have demand (R : Finset V) (hR : R ⊆ Q) :
      ∀ v ∈ R ∪ U, G.dist r v = 3 := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · have h : G.dist r v = 3 ∧ v ∉ I := by simpa [Q, radius4Q] using hR hv
      exact h.1
    · exact (hpdata v hv).2
  have hXpos : 0 < X.card := (Finset.card_pos.mpr hPn).trans_le hpc
  have finish (R T Y : Finset V) (ε d : ℕ)
      (hRQ : R ⊆ Q) (hiR : G.IsIndepSet (R : Set V))
      (hR : ∀ q : (Q : Set V), ∃ x : (Q : Set V),
        x.1 ∈ R ∧ (G.induce (Q : Set V)).Reachable q x)
      (hT : ∀ a ∈ T, G.dist r a = 2)
      (hcov : ∀ u ∈ R ∪ U, ∃ a ∈ T, G.Adj a u)
      (hcard : T.card + d ≤ R.card + U.card)
      (hε : ε = 1 ∨ (ε = 0 ∧ (G.induce {u | G.Adj r u}).Connected))
      (hiY : G.IsIndepSet (Y : Set V))
      (hy : ∀ y ∈ Y, y ∉ I ∧ G.dist r y ≤ 2)
      (hsep : ∀ y ∈ Y, ∀ z ∈ R, G.dist r y = 2 → ¬ G.Adj y z)
      (hY : ε + 1 ≤ Y.card + d) :
      ∃ (B : Finset V) (T : SimpleGraph V) (_ : DecidableRel T.Adj),
      I.filter (fun v => Even (G.dist r v)) ⊆ B ∧
      (G.induce (B : Set V)).IsBipartite ∧ T ≤ G ∧ T.IsTree ∧
      1 + I.card + (Finset.univ.filter (fun v => Even (G.dist r v))).card ≤
        (Finset.univ.filter (fun v => T.degree v = 1)).card + B.card := by
    obtain ⟨D, hD, hcost⟩ := radius_four_parent_cover_budget G hG r hr I P R T
      hP hW hR hT hcov ε d hε hcard
    obtain ⟨B, hBI, hb, hc⟩ := radius4_bipartite_of_low_extension G hG r
      I R X Y hI hRQ hiR hX hiX hiY hy hsep
    apply radius_four_witnesses_of_budget G hG r I hI D B
      (R.card + X.card + Y.card - 1) hD hb ((Finset.filter_subset _ _).trans hBI)
    · omega
    · omega
  have ordinary (R : Finset V) (hR : R ⊆ Q) :
      ∃ T : Finset V, T.card ≤ R.card + U.card ∧
        (∀ a ∈ T, G.dist r a = 2) ∧ ∀ u ∈ R ∪ U, ∃ a ∈ T, G.Adj a u := by
    obtain ⟨T, hn, hd, hc⟩ := exists_predecessor_cover G hG r _ (demand R hR)
    exact ⟨T, hn.trans (Finset.card_union_le _ _), hd, hc⟩
  by_cases hri : r ∈ I
  · let N := {u | G.Adj r u}
    have hn0 : Nonempty N := by
      obtain ⟨v, hne⟩ := exists_ne r
      have hpos := hG.pos_dist_of_ne hne.symm
      obtain ⟨w,e,_⟩ := exists_previous_layer G hG v r (by simpa only [dist_comm] using hpos)
      exact ⟨⟨w,e.symm⟩⟩
    have free (v : V) (e : G.Adj r v) : v ∉ I := fun hv => hI hri hv e.ne e
    obtain ⟨R, hRQ, hiR, hR⟩ := exists_independent_component_representatives G Q
    obtain ⟨T, hcard, hd, hc⟩ := ordinary R hRQ
    by_cases hn : (G.induce N).Connected
    · obtain ⟨v⟩ := hn0
      refine finish R T {v.1} 0 0 hRQ hiR hR hd hc (by simpa using hcard)
        (Or.inr ⟨rfl, hn⟩) (radius4_indep_singleton G v.1) ?_ ?_ (by simp)
      · intro y hy
        obtain rfl := Finset.mem_singleton.mp hy
        exact ⟨free _ v.2, by rw [dist_eq_one_iff_adj.mpr v.2]; decide⟩
      · intro y hy _ _ he
        obtain rfl := Finset.mem_singleton.mp hy
        have := dist_eq_one_iff_adj.mpr v.2
        omega
    · have hpair : ∃ x y : N, x ≠ y ∧ ¬ (G.induce N).Adj x y := by
        by_contra! h
        exact hn (SimpleGraph.Connected.mk (fun x y => by
          by_cases e : x = y
          · subst y
            exact Reachable.rfl
          · exact (h x y e).reachable))
      obtain ⟨x,y,hne,hno⟩ := hpair
      have hne' : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
      have hy (v : V) (hv : v ∈ ({x.1,y.1} : Finset V)) : G.Adj r v := by
        rcases Finset.mem_insert.mp hv with rfl | h
        · exact x.2
        · obtain rfl := Finset.mem_singleton.mp h
          exact y.2
      refine finish R T {x.1,y.1} 1 0 hRQ hiR hR hd hc (by simpa using hcard)
        (Or.inl rfl) (radius4_indep_pair G _ _ hno) ?_ ?_ (by simp [hne'])
      · intro v hv
        exact ⟨free _ (hy v hv), by rw [dist_eq_one_iff_adj.mpr (hy v hv)]; decide⟩
      · intro v hv _ _ he
        have := dist_eq_one_iff_adj.mpr (hy v hv)
        omega
  · obtain ⟨u, hu⟩ := hPn
    have huU := hP hu
    have ⟨hui, hu₃⟩ := hpdata u huU
    obtain ⟨a, eau, ha⟩ := exists_previous_layer G hG r u (by omega)
    have ha₂ : G.dist r a = 2 := by omega
    by_cases hs : ∃ q ∈ Q, G.Adj a q
    · obtain ⟨q,hq,eaq⟩ := hs
      obtain ⟨R, hqr, hRQ, hiR, hR, _⟩ :=
        exists_component_representatives_containing G Q {q} (by simpa using hq)
          (by
            intro x y hx hy _
            exact Subtype.ext ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm))
      have hqR := hqr (Finset.mem_singleton_self q)
      have hne : u ≠ q := by
        intro e
        have hn : q ∉ I := by
          have h : G.dist r q = 3 ∧ q ∉ I := by simpa [Q, radius4Q] using hq
          exact h.2
        exact hn (e ▸ hui)
      obtain ⟨T, hcard, hd, hc⟩ := exists_predecessor_cover_of_shared G hG r
        (R ∪ U) (demand R hRQ) u q a (Finset.mem_union_right _ huU)
        (Finset.mem_union_left _ hqR) hne ha₂ eau eaq
      refine finish R T {r} 1 1 hRQ hiR hR hd hc (hcard.trans (Finset.card_union_le _ _))
        (Or.inl rfl) (radius4_indep_singleton G r) ?_ ?_ (by simp)
      · intro y hy
        obtain rfl := Finset.mem_singleton.mp hy
        exact ⟨hri, by simp⟩
      · intro y hy _ _ he
        obtain rfl := Finset.mem_singleton.mp hy
        simp at he
    · obtain ⟨R, hRQ, hiR, hR⟩ := exists_independent_component_representatives G Q
      obtain ⟨T, hcard, hd, hc⟩ := ordinary R hRQ
      have haI : a ∉ I := fun hai => hI hai hui eau.ne eau
      have hra : ¬ G.Adj r a := by
        intro e
        have := dist_eq_one_iff_adj.mpr e
        omega
      have hn : r ≠ a := by
        intro h
        subst a
        simp at ha₂
      refine finish R T {r,a} 1 0 hRQ hiR hR hd hc (by simpa using hcard)
        (Or.inl rfl) (radius4_indep_pair G _ _ hra) ?_ ?_ (by simp [hn])
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | h
        · exact ⟨hri, by simp⟩
        · obtain rfl := Finset.mem_singleton.mp h
          exact ⟨haI, by omega⟩
      · intro y hy z hz he
        rcases Finset.mem_insert.mp hy with rfl | h
        · simp at he
        · obtain rfl := Finset.mem_singleton.mp h
          exact fun e => hs ⟨z,hRQ hz,e⟩

/-- In particular, independent nonempty hard holes can each choose a parent. -/
theorem conjecture180_witnesses_of_dist_le_four_of_independent_holes
    [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I : Finset V) (hI : G.IsIndepSet (I : Set V))
    (hWn : (radius4W G r I).Nonempty)
    (hiW : G.IsIndepSet (radius4W G r I : Set V)) :
    ∃ (B : Finset V) (T : SimpleGraph V) (_ : DecidableRel T.Adj),
      I.filter (fun v => Even (G.dist r v)) ⊆ B ∧
      (G.induce (B : Set V)).IsBipartite ∧ T ≤ G ∧ T.IsTree ∧
      1 + I.card + (Finset.univ.filter (fun v => Even (G.dist r v))).card ≤
        (Finset.univ.filter (fun v => T.degree v = 1)).card + B.card := by
  classical
  let W := radius4W G r I
  have hex (w : {v // v ∈ W}) : ∃ u ∈ radius4U G r I, G.Adj u w.1 :=
    (radius4W_has_parent G hG r I hI w.1 w.2).2.2
  choose p hp he using hex
  let P := W.attach.image p
  have hm (w : {v // v ∈ W}) : p w ∈ P :=
    Finset.mem_image.mpr ⟨w, Finset.mem_attach _ _, rfl⟩
  apply conjecture180_witnesses_of_dist_le_four_of_parent_cover G hG r hr I P W hI
  · intro u hu
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hu
    exact hp w
  · obtain ⟨w,hw⟩ := hWn
    exact ⟨p ⟨w,hw⟩, hm ⟨w,hw⟩⟩
  · exact fun w hw => ⟨p ⟨w,hw⟩, hm ⟨w,hw⟩, he ⟨w,hw⟩⟩
  · exact fun _ h => h
  · exact hiW
  · exact Finset.card_image_le.trans (by simp)

/-- WOWII #180 when a maximizing even root has eccentricity at most
four and its hard holes satisfy the parent-cover condition. -/
theorem conjecture180_of_max_even_root_dist_le_four_of_parent_cover [Fintype V] [Nontrivial V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4)
    (I P X : Finset V) (hi : G.IsIndepSet (I : Set V)) (hcard : I.card = G.indepNum)
    (hP : P ⊆ radius4U G r I) (hPn : P.Nonempty)
    (hW : ∀ w ∈ radius4W G r I, ∃ p ∈ P, G.Adj p w)
    (hX : X ⊆ radius4W G r I) (hiX : G.IsIndepSet (X : Set V))
    (hpc : P.card ≤ X.card)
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
    conjecture180_witnesses_of_dist_le_four_of_parent_cover G hG r hr I P X hi hP hPn hW hX hiX hpc
  refine ⟨B, T, i, hb, hTG, ht, ?_⟩
  change 1 + G.indepNum + M ≤ _
  rw [← hx, ← hcard]
  exact (Nat.add_le_add_left (hmax x) (1 + I.card)).trans hbound

/-- An anchored repair with a live predecessor demand is paid for by an independent set of hard holes. -/
theorem conjecture180_witnesses_of_dist_le_four_of_repair_or_root_mem
    [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I O P F X : Finset V)
    (hI : G.IsIndepSet (I : Set V))
    (hOU : O ⊆ radius4U G r I)
    (hP : P ⊆ radius4U G r I \ O)
    (hO : ∀ u ∈ O, ∃ f ∈ F, G.Adj f u)
    (hLive : r ∉ I → (radius4U G r I \ O).Nonempty)
    (hF : ∀ y : (F : Set V), ∃ x : (F : Set V),
      (G.induce (F : Set V)).Reachable y x ∧
        ∃ z ∈ radius4Q G r I ∪ radius4J G r I ∪ P, G.Adj z x.1)
    (hW : ∀ w ∈ radius4W G r I, w ∈ F ∨
        ∃ z ∈ radius4Q G r I ∪ radius4J G r I ∪ P ∪ F, G.Adj z w)
    (hX : X ⊆ radius4W G r I) (hiX : G.IsIndepSet (X : Set V))
    (hnet : P.card + F.card ≤ X.card + O.card) :
    ∃ (B : Finset V) (T : SimpleGraph V) (_ : DecidableRel T.Adj),
      I.filter (fun v => Even (G.dist r v)) ⊆ B ∧
      (G.induce (B : Set V)).IsBipartite ∧ T ≤ G ∧ T.IsTree ∧
      1 + I.card + (Finset.univ.filter (fun v => Even (G.dist r v))).card ≤
        (Finset.univ.filter (fun v => T.degree v = 1)).card + B.card := by
  classical
  let Q := radius4Q G r I
  let U := radius4U G r I \ O
  have hpdata (v : V) (hv : v ∈ U) : v ∈ I ∧ G.dist r v = 3 := by
    have h : v ∈ I ∧ G.dist r v = 3 ∧ ¬ ∃ q ∈ Q, G.Adj v q := by
      simpa only [radius4U, Finset.mem_filter] using (Finset.mem_sdiff.mp hv).1
    exact ⟨h.1,h.2.1⟩
  have demand (R : Finset V) (hR : R ⊆ Q) :
      ∀ v ∈ R ∪ U, G.dist r v = 3 := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · have h : G.dist r v = 3 ∧ v ∉ I := by simpa [Q, radius4Q] using hR hv
      exact h.1
    · exact (hpdata v hv).2
  have hUcard : U.card + O.card = (radius4U G r I).card := by
    have h₁ := Finset.card_sdiff_of_subset hOU
    have h₂ := Finset.card_le_card hOU
    change U.card = (radius4U G r I).card - O.card at h₁
    omega
  have hj := radius4J_add_radius4U_card G r I
  have finish (R T Y : Finset V) (ε d : ℕ)
      (hRQ : R ⊆ Q) (hiR : G.IsIndepSet (R : Set V))
      (hR : ∀ q : (Q : Set V), ∃ x : (Q : Set V),
        x.1 ∈ R ∧ (G.induce (Q : Set V)).Reachable q x)
      (hT : ∀ a ∈ T, G.dist r a = 2)
      (hcov : ∀ u ∈ R ∪ U, ∃ a ∈ T, G.Adj a u)
      (hcard : T.card + d ≤ R.card + U.card)
      (hε : ε = 1 ∨ (ε = 0 ∧ (G.induce {u | G.Adj r u}).Connected))
      (hiY : G.IsIndepSet (Y : Set V))
      (hy : ∀ y ∈ Y, y ∉ I ∧ G.dist r y ≤ 2)
      (hsep : ∀ y ∈ Y, ∀ z ∈ R, G.dist r y = 2 → ¬ G.Adj y z)
      (hY : ε + 1 ≤ Y.card + d ∧ 0 < Y.card) :
      ∃ (B : Finset V) (T : SimpleGraph V) (_ : DecidableRel T.Adj),
      I.filter (fun v => Even (G.dist r v)) ⊆ B ∧
      (G.induce (B : Set V)).IsBipartite ∧ T ≤ G ∧ T.IsTree ∧
      1 + I.card + (Finset.univ.filter (fun v => Even (G.dist r v))).card ≤
        (Finset.univ.filter (fun v => T.degree v = 1)).card + B.card := by
    obtain ⟨D, hD, hcost⟩ := radius_four_standard_budget G hG r hr I O P R T F
      hP hO hR hT hcov hF hW ε hε
    obtain ⟨B, hBI, hb, hc⟩ := radius4_bipartite_of_low_extension G hG r
      I R X Y hI hRQ hiR hX hiX hiY hy hsep
    apply radius_four_witnesses_of_budget G hG r I hI D B
      (R.card + X.card + Y.card - 1) hD hb ((Finset.filter_subset _ _).trans hBI)
    · omega
    · have hYpos := hY.2
      have hYbudget := hY.1
      change T.card + d ≤ R.card + U.card at hcard
      omega
  have ordinary (R : Finset V) (hR : R ⊆ Q) :
      ∃ T : Finset V, T.card ≤ R.card + U.card ∧
        (∀ a ∈ T, G.dist r a = 2) ∧ ∀ u ∈ R ∪ U, ∃ a ∈ T, G.Adj a u := by
    obtain ⟨T, hn, hd, hc⟩ := exists_predecessor_cover G hG r _ (demand R hR)
    exact ⟨T, hn.trans (Finset.card_union_le _ _), hd, hc⟩
  by_cases hri : r ∈ I
  · let N := {u | G.Adj r u}
    have hn0 : Nonempty N := by
      obtain ⟨v, hne⟩ := exists_ne r
      have hpos := hG.pos_dist_of_ne hne.symm
      obtain ⟨w,e,_⟩ := exists_previous_layer G hG v r (by simpa only [dist_comm] using hpos)
      exact ⟨⟨w,e.symm⟩⟩
    have free (v : V) (e : G.Adj r v) : v ∉ I := fun hv => hI hri hv e.ne e
    obtain ⟨R, hRQ, hiR, hR⟩ := exists_independent_component_representatives G Q
    obtain ⟨T, hcard, hd, hc⟩ := ordinary R hRQ
    by_cases hn : (G.induce N).Connected
    · obtain ⟨v⟩ := hn0
      refine finish R T {v.1} 0 0 hRQ hiR hR hd hc (by simpa using hcard)
        (Or.inr ⟨rfl, hn⟩) (radius4_indep_singleton G v.1) ?_ ?_ (by simp)
      · intro y hy
        obtain rfl := Finset.mem_singleton.mp hy
        exact ⟨free _ v.2, by rw [dist_eq_one_iff_adj.mpr v.2]; decide⟩
      · intro y hy _ _ he
        obtain rfl := Finset.mem_singleton.mp hy
        have := dist_eq_one_iff_adj.mpr v.2
        omega
    · have hpair : ∃ x y : N, x ≠ y ∧ ¬ (G.induce N).Adj x y := by
        by_contra! h
        exact hn (SimpleGraph.Connected.mk (fun x y => by
          by_cases e : x = y
          · subst y
            exact Reachable.rfl
          · exact (h x y e).reachable))
      obtain ⟨x,y,hne,hno⟩ := hpair
      have hne' : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
      have hy (v : V) (hv : v ∈ ({x.1,y.1} : Finset V)) : G.Adj r v := by
        rcases Finset.mem_insert.mp hv with rfl | h
        · exact x.2
        · obtain rfl := Finset.mem_singleton.mp h
          exact y.2
      refine finish R T {x.1,y.1} 1 0 hRQ hiR hR hd hc (by simpa using hcard)
        (Or.inl rfl) (radius4_indep_pair G _ _ hno) ?_ ?_ (by simp [hne'])
      · intro v hv
        exact ⟨free _ (hy v hv), by rw [dist_eq_one_iff_adj.mpr (hy v hv)]; decide⟩
      · intro v hv _ _ he
        have := dist_eq_one_iff_adj.mpr (hy v hv)
        omega
  · obtain ⟨u, huU⟩ := hLive hri
    have ⟨hui, hu₃⟩ := hpdata u huU
    obtain ⟨a, eau, ha⟩ := exists_previous_layer G hG r u (by omega)
    have ha₂ : G.dist r a = 2 := by omega
    by_cases hs : ∃ q ∈ Q, G.Adj a q
    · obtain ⟨q,hq,eaq⟩ := hs
      obtain ⟨R, hqr, hRQ, hiR, hR, _⟩ :=
        exists_component_representatives_containing G Q {q} (by simpa using hq)
          (by
            intro x y hx hy _
            exact Subtype.ext ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm))
      have hqR := hqr (Finset.mem_singleton_self q)
      have hne : u ≠ q := by
        intro e
        have hn : q ∉ I := by
          have h : G.dist r q = 3 ∧ q ∉ I := by simpa [Q, radius4Q] using hq
          exact h.2
        exact hn (e ▸ hui)
      obtain ⟨T, hcard, hd, hc⟩ := exists_predecessor_cover_of_shared G hG r
        (R ∪ U) (demand R hRQ) u q a (Finset.mem_union_right _ huU)
        (Finset.mem_union_left _ hqR) hne ha₂ eau eaq
      refine finish R T {r} 1 1 hRQ hiR hR hd hc (hcard.trans (Finset.card_union_le _ _))
        (Or.inl rfl) (radius4_indep_singleton G r) ?_ ?_ (by simp)
      · intro y hy
        obtain rfl := Finset.mem_singleton.mp hy
        exact ⟨hri, by simp⟩
      · intro y hy _ _ he
        obtain rfl := Finset.mem_singleton.mp hy
        simp at he
    · obtain ⟨R, hRQ, hiR, hR⟩ := exists_independent_component_representatives G Q
      obtain ⟨T, hcard, hd, hc⟩ := ordinary R hRQ
      have haI : a ∉ I := fun hai => hI hai hui eau.ne eau
      have hra : ¬ G.Adj r a := by
        intro e
        have := dist_eq_one_iff_adj.mpr e
        omega
      have hn : r ≠ a := by
        intro h
        subst a
        simp at ha₂
      refine finish R T {r,a} 1 0 hRQ hiR hR hd hc (by simpa using hcard)
        (Or.inl rfl) (radius4_indep_pair G _ _ hra) ?_ ?_ (by simp [hn])
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | h
        · exact ⟨hri, by simp⟩
        · obtain rfl := Finset.mem_singleton.mp h
          exact ⟨haI, by omega⟩
      · intro y hy z hz he
        rcases Finset.mem_insert.mp hy with rfl | h
        · simp at he
        · obtain rfl := Finset.mem_singleton.mp h
          exact fun e => hs ⟨z,hRQ hz,e⟩

/-- Compatibility formulation of the repair criterion, with a nonempty
independent witness and an unconditional live demand. -/
theorem conjecture180_witnesses_of_dist_le_four_of_repair
    [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I O P F X : Finset V)
    (hI : G.IsIndepSet (I : Set V))
    (hOU : O ⊆ radius4U G r I)
    (hP : P ⊆ radius4U G r I \ O)
    (hO : ∀ u ∈ O, ∃ f ∈ F, G.Adj f u)
    (hLive : (radius4U G r I \ O).Nonempty)
    (hF : ∀ y : (F : Set V), ∃ x : (F : Set V),
      (G.induce (F : Set V)).Reachable y x ∧
        ∃ z ∈ radius4Q G r I ∪ radius4J G r I ∪ P, G.Adj z x.1)
    (hW : ∀ w ∈ radius4W G r I, w ∈ F ∨
        ∃ z ∈ radius4Q G r I ∪ radius4J G r I ∪ P ∪ F, G.Adj z w)
    (hX : X ⊆ radius4W G r I) (hiX : G.IsIndepSet (X : Set V))
    (_hXn : X.Nonempty)
    (hnet : P.card + F.card ≤ X.card + O.card) :
    ∃ (B : Finset V) (T : SimpleGraph V) (_ : DecidableRel T.Adj),
      I.filter (fun v => Even (G.dist r v)) ⊆ B ∧
      (G.induce (B : Set V)).IsBipartite ∧ T ≤ G ∧ T.IsTree ∧
      1 + I.card + (Finset.univ.filter (fun v => Even (G.dist r v))).card ≤
        (Finset.univ.filter (fun v => T.degree v = 1)).card + B.card :=
  conjecture180_witnesses_of_dist_le_four_of_repair_or_root_mem G hG r hr I O P F X
    hI hOU hP hO (fun _ => hLive) hF hW hX hiX hnet

private theorem radius4_singleton_attach [DecidableEq V] (G : SimpleGraph V)
    (F : Finset V) (w u : V) (hF : F = {w}) (e : G.Adj u w) :
    ∀ y : (F : Set V), ∃ x : (F : Set V),
      (G.induce (F : Set V)).Reachable y x ∧ G.Adj u x.1 := by
  subst F
  intro y
  exact ⟨y, Reachable.rfl, (Finset.mem_singleton.mp y.2).symm ▸ e⟩

private theorem radius4_pair_attach [DecidableEq V] (G : SimpleGraph V)
    (w x u : V) (e : G.Adj w x) (a : G.Adj u x) :
    ∀ y : (({w,x} : Finset V) : Set V), ∃ z : (({w,x} : Finset V) : Set V),
      (G.induce (({w,x} : Finset V) : Set V)).Reachable y z ∧ G.Adj u z.1 := by
  let xt : (({w,x} : Finset V) : Set V) := ⟨x, by simp⟩
  intro y
  have hy : y.1 = w ∨ y.1 = x := by simpa using y.2
  rcases hy with h | h
  · have e' : G.Adj y.1 xt.1 := by change G.Adj y.1 x; rw [h]; exact e
    exact ⟨xt, (show (G.induce (({w,x} : Finset V) : Set V)).Adj y xt from e').reachable,a⟩
  · exact ⟨xt, (show y = xt from Subtype.ext h) ▸ Reachable.rfl, a⟩

/-- For a single clique of hard holes, one hole with two parents permits
one to attach it and omit the other's predecessor demand. -/
theorem conjecture180_witnesses_of_dist_le_four_of_clique_two_parents
    [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I : Finset V) (hI : G.IsIndepSet (I : Set V))
    (hWcl : G.IsClique (radius4W G r I : Set V))
    (w u v : V) (hw : w ∈ radius4W G r I)
    (hu : u ∈ radius4U G r I) (hv : v ∈ radius4U G r I) (hne : u ≠ v)
    (eu : G.Adj u w) (ev : G.Adj v w) :
    ∃ (B : Finset V) (T : SimpleGraph V) (_ : DecidableRel T.Adj),
      I.filter (fun x => Even (G.dist r x)) ⊆ B ∧
      (G.induce (B : Set V)).IsBipartite ∧ T ≤ G ∧ T.IsTree ∧
      1 + I.card + (Finset.univ.filter (fun x => Even (G.dist r x))).card ≤
        (Finset.univ.filter (fun x => T.degree x = 1)).card + B.card := by
  classical
  have hu' : u ∈ radius4U G r I \ {v} := Finset.mem_sdiff.mpr ⟨hu, by simpa using hne⟩
  apply conjecture180_witnesses_of_dist_le_four_of_repair G hG r hr I {v} {u} {w} {w} hI
  · simpa using hv
  · simpa using hu'
  · intro a ha
    obtain rfl := Finset.mem_singleton.mp ha
    exact ⟨w, Finset.mem_singleton_self _, ev.symm⟩
  · exact ⟨u,hu'⟩
  · intro y
    obtain ⟨x,hx,ex⟩ := radius4_singleton_attach G {w} w u rfl eu y
    exact ⟨x, hx, u, Finset.mem_union_right _ (Finset.mem_singleton_self _), ex⟩
  · intro x hx
    by_cases h : x = w
    · exact Or.inl (Finset.mem_singleton.mpr h)
    · exact Or.inr ⟨w, Finset.mem_union_right _ (Finset.mem_singleton_self _),
        hWcl hw hx (fun hh => h hh.symm)⟩
  · simpa using hw
  · exact radius4_indep_singleton G w
  · exact ⟨w,Finset.mem_singleton_self _⟩
  · simp

/-- An I₄ neighbor attaches a chosen hole through the free third layer.
One parent demand can be dropped while another remains live. -/
theorem conjecture180_witnesses_of_dist_le_four_of_clique_anchor
    [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I : Finset V) (hI : G.IsIndepSet (I : Set V))
    (hWcl : G.IsClique (radius4W G r I : Set V))
    (w u v x : V) (hw : w ∈ radius4W G r I)
    (hu : u ∈ radius4U G r I) (hv : v ∈ radius4U G r I) (hne : v ≠ u)
    (eu : G.Adj u w) (ex : G.Adj w x) (hx : x ∈ I) (hx₄ : G.dist r x = 4) :
    ∃ (B : Finset V) (T : SimpleGraph V) (_ : DecidableRel T.Adj),
      I.filter (fun y => Even (G.dist r y)) ⊆ B ∧
      (G.induce (B : Set V)).IsBipartite ∧ T ≤ G ∧ T.IsTree ∧
      1 + I.card + (Finset.univ.filter (fun y => Even (G.dist r y))).card ≤
        (Finset.univ.filter (fun y => T.degree y = 1)).card + B.card := by
  classical
  obtain ⟨q, e, hq⟩ := exists_previous_layer G hG r x (by omega)
  have hq₃ : G.dist r q = 3 := by omega
  have hqQ : q ∈ radius4Q G r I := by
    have hqi : q ∉ I := fun h => hI h hx e.ne e
    simp [radius4Q,hq₃,hqi]
  apply conjecture180_witnesses_of_dist_le_four_of_repair G hG r hr I {u} ∅ {w,x} {w} hI
  · simpa using hu
  · simp
  · intro a ha
    obtain rfl := Finset.mem_singleton.mp ha
    exact ⟨w, Finset.mem_insert_self _ _, eu.symm⟩
  · exact ⟨v,Finset.mem_sdiff.mpr ⟨hv, by simpa using hne⟩⟩
  · intro y
    obtain ⟨z,hz,ez⟩ := radius4_pair_attach G w x q ex e y
    exact ⟨z, hz, q, Finset.mem_union_left _ (Finset.mem_union_left _ hqQ), ez⟩
  · intro t ht
    by_cases h : t = w
    · exact Or.inl (Finset.mem_insert.mpr (Or.inl h))
    · exact Or.inr ⟨w, Finset.mem_union_right _ (Finset.mem_insert_self _ _),
        hWcl hw ht (fun hh => h hh.symm)⟩
  · simpa using hw
  · exact radius4_indep_singleton G w
  · exact ⟨w,Finset.mem_singleton_self _⟩
  · simpa using (Finset.card_insert_le w ({x} : Finset V))

/-- Move an unanchored fourth-layer hole into the independent set and
its sole parent out. This preserves the count and all old even pins. -/
theorem radius4_exchange_hard_hole
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I : Finset V) (hI : G.IsIndepSet (I : Set V))
    (s u : V) (hs : s ∈ radius4W G r I) (hu : u ∈ radius4U G r I)
    (huonly : ∀ v ∈ radius4U G r I, G.Adj v s → v = u)
    (hsno : ∀ v ∈ I, G.dist r v = 4 → ¬ G.Adj s v) :
    let I' := insert s (I.erase u)
    G.IsIndepSet (I' : Set V) ∧ I'.card = I.card ∧
      I.filter (fun v => Even (G.dist r v)) ⊆ I'.filter (fun v => Even (G.dist r v)) ∧
      (∀ w, w ∈ radius4W G r I' ↔ w ∈ radius4W G r I ∧ ¬ G.Adj u w) := by
  classical
  let I' := insert s (I.erase u)
  let Q := radius4Q G r I
  let J := radius4J G r I
  have hsd : G.dist r s = 4 ∧ ¬ ∃ q ∈ Q ∪ J, G.Adj q s := by
    simpa [Q,J,radius4W] using hs
  have hsI : s ∉ I := (radius4W_has_parent G hG r I hI s hs).2.1
  have huD : u ∈ I ∧ G.dist r u = 3 ∧ ¬ ∃ q ∈ Q, G.Adj u q := by
    simpa only [radius4U, Finset.mem_filter, Q] using hu
  have hssep (v : V) (hv : v ∈ I.erase u) : ¬ G.Adj s v := by
    intro e
    obtain ⟨hne, hvI⟩ := Finset.mem_erase.mp hv
    have hlo := layer_distance_le_succ_of_adj G hG r e.symm
    have hhi := hr v
    by_cases h₄ : G.dist r v = 4
    · exact hsno v hvI h₄ e
    have h₃ : G.dist r v = 3 := by have := hsd.1; omega
    have hno : ¬ ∃ q ∈ Q, G.Adj v q := by
      intro hq
      have hj : v ∈ J := by
        simpa only [J, radius4J, Finset.mem_filter] using And.intro hvI (And.intro h₃ hq)
      exact hsd.2 ⟨v, Finset.mem_union_right _ hj, e.symm⟩
    have hvU : v ∈ radius4U G r I := by
      simpa only [radius4U, Finset.mem_filter, Q] using And.intro hvI (And.intro h₃ hno)
    exact hne (huonly v hvU e.symm)
  have hi' : G.IsIndepSet (I' : Set V) := by
    intro v hv w hw hne e
    change v ∈ insert s (I.erase u) at hv
    change w ∈ insert s (I.erase u) at hw
    rcases Finset.mem_insert.mp hv with hv₁ | hv₁ <;> rcases Finset.mem_insert.mp hw with hw₁ | hw₁
    · exact hne (hv₁.trans hw₁.symm)
    · exact hssep w hw₁ (hv₁ ▸ e)
    · exact hssep v hv₁ (hw₁ ▸ e.symm)
    · exact hI (Finset.mem_erase.mp hv₁).2 (Finset.mem_erase.mp hw₁).2 hne e
  have hc' : I'.card = I.card := by
    have hsn : s ∉ I.erase u := fun h => hsI (Finset.mem_erase.mp h).2
    have hp := Finset.card_pos.mpr ⟨u,huD.1⟩
    change (insert s (I.erase u)).card = I.card
    rw [Finset.card_insert_of_notMem hsn,Finset.card_erase_of_mem huD.1]
    omega
  have pin : I.filter (fun v => Even (G.dist r v)) ⊆
      I'.filter (fun v => Even (G.dist r v)) := by
    intro v hv
    obtain ⟨hI',he⟩ := Finset.mem_filter.mp hv
    have hne : v ≠ u := by
      intro h
      subst v
      rw [huD.2.1] at he
      exact (by decide : ¬ Even (3 : ℕ)) he
    exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne,hI'⟩),he⟩
  have h₃mem (v : V) (hd : G.dist r v = 3) : v ∈ I' ↔ v ≠ u ∧ v ∈ I := by
    have hne : v ≠ s := fun h => by rw [h,hsd.1] at hd; omega
    simp [I',hne]
  have qeq : radius4Q G r I' = insert u Q := by
    ext v
    by_cases hv : G.dist r v = 3
    · by_cases h : v = u
      · subst v
        simp [radius4Q,huD.2.1,h₃mem u huD.2.1]
      · simp [Q,radius4Q,hv,h,h₃mem v hv]
    · have hn : v ≠ u := fun h => hv (h ▸ huD.2.1)
      simp [Q,radius4Q,hv,hn]
  have jeq : radius4J G r I' = J := by
    ext v
    simp only [radius4J, Finset.mem_filter, J,qeq]
    constructor
    · rintro ⟨hiv, hd,q,hq,e⟩
      obtain ⟨hne,hv⟩ := (h₃mem v hd).mp hiv
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact (hI hv huD.1 hne e).elim
      · exact ⟨hv,hd,q,hq,e⟩
    · rintro ⟨hv,hd,q,hq,e⟩
      have hne : v ≠ u := fun h => huD.2.2 ⟨q,hq,h ▸ e⟩
      exact ⟨(h₃mem v hd).mpr ⟨hne,hv⟩,hd,q,Finset.mem_insert_of_mem hq,e⟩
  refine ⟨hi',hc',pin,?_⟩
  intro w
  change radius4Q G r (insert s (I.erase u)) = _ at qeq
  change radius4J G r (insert s (I.erase u)) = _ at jeq
  simp only [radius4W,Finset.mem_filter,Finset.mem_univ,true_and,qeq,jeq]
  constructor
  · rintro ⟨hd,h⟩
    refine ⟨⟨hd,?_⟩,?_⟩
    · rintro ⟨v,hv,e⟩
      exact h ⟨v,(Finset.mem_union.mp hv).elim
        (fun hq => Finset.mem_union_left _ (Finset.mem_insert_of_mem hq))
        (Finset.mem_union_right _),e⟩
    · exact fun e => h ⟨u,Finset.mem_union_left _ (Finset.mem_insert_self _ _),e⟩
  · rintro ⟨⟨hd,h⟩,hne⟩
    refine ⟨hd,?_⟩
    rintro ⟨v,hv,e⟩
    rcases Finset.mem_union.mp hv with hq | hj
    · rcases Finset.mem_insert.mp hq with rfl | hq
      · exact hne e
      · exact h ⟨v,Finset.mem_union_left _ hq,e⟩
    · exact h ⟨v,Finset.mem_union_right _ hj,e⟩

/-- A single hard-hole clique with an anchor at any one hole. -/
theorem conjecture180_witnesses_of_dist_le_four_of_clique_with_anchor
    [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I : Finset V) (hI : G.IsIndepSet (I : Set V))
    (hWcl : G.IsClique (radius4W G r I : Set V))
    (w x : V) (hw : w ∈ radius4W G r I)
    (ex : G.Adj w x) (hx : x ∈ I) (hx₄ : G.dist r x = 4) :
    ∃ (B : Finset V) (T : SimpleGraph V) (_ : DecidableRel T.Adj),
      I.filter (fun y => Even (G.dist r y)) ⊆ B ∧
      (G.induce (B : Set V)).IsBipartite ∧ T ≤ G ∧ T.IsTree ∧
      1 + I.card + (Finset.univ.filter (fun y => Even (G.dist r y))).card ≤
        (Finset.univ.filter (fun y => T.degree y = 1)).card + B.card := by
  classical
  obtain ⟨_, _, u, hu, eu⟩ := radius4W_has_parent G hG r I hI w hw
  by_cases hn : ∃ v ∈ radius4U G r I, v ≠ u
  · obtain ⟨v,hv,hvu⟩ := hn
    exact conjecture180_witnesses_of_dist_le_four_of_clique_anchor G hG r hr I hI
      hWcl w u v x hw hu hv hvu eu ex hx hx₄
  apply conjecture180_witnesses_of_dist_le_four_of_parent_cover G hG r hr I {u} {w} hI
  · simpa using hu
  · exact ⟨u,Finset.mem_singleton_self _⟩
  · intro t ht
    obtain ⟨_, _, v, hv, e⟩ := radius4W_has_parent G hG r I hI t ht
    have he : v = u := by by_contra! h; exact hn ⟨v,hv,h⟩
    exact ⟨u,Finset.mem_singleton_self _,he ▸ e⟩
  · simpa using hw
  · exact radius4_indep_singleton G w
  · simp

/-- At distance at most four, every nonempty single clique of hard holes
satisfies the fixed-root pinned WOWII #180 inequality. -/
theorem conjecture180_witnesses_of_dist_le_four_of_clique_holes
    [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I : Finset V) (hI : G.IsIndepSet (I : Set V))
    (hWcl : G.IsClique (radius4W G r I : Set V))
    (hWn : (radius4W G r I).Nonempty) :
    ∃ (B : Finset V) (T : SimpleGraph V) (_ : DecidableRel T.Adj),
      I.filter (fun y => Even (G.dist r y)) ⊆ B ∧
      (G.induce (B : Set V)).IsBipartite ∧ T ≤ G ∧ T.IsTree ∧
      1 + I.card + (Finset.univ.filter (fun y => Even (G.dist r y))).card ≤
        (Finset.univ.filter (fun y => T.degree y = 1)).card + B.card := by
  classical
  let U := radius4U G r I
  let W := radius4W G r I
  by_cases ha : ∃ w ∈ W, ∃ x ∈ I, G.dist r x = 4 ∧ G.Adj w x
  · obtain ⟨w,hw,x,hx,hx₄,e⟩ := ha
    exact conjecture180_witnesses_of_dist_le_four_of_clique_with_anchor G hG r hr I hI
      hWcl w x hw e hx hx₄
  by_cases ht : ∃ w ∈ W, ∃ u ∈ U, ∃ v ∈ U, u ≠ v ∧ G.Adj u w ∧ G.Adj v w
  · obtain ⟨w,hw,u,hu,v,hv,hne,eu,ev⟩ := ht
    exact conjecture180_witnesses_of_dist_le_four_of_clique_two_parents G hG r hr I hI
      hWcl w u v hw hu hv hne eu ev
  obtain ⟨s,hs⟩ := hWn
  obtain ⟨hs₄, _, u, hu, eu⟩ := radius4W_has_parent G hG r I hI s hs
  by_cases hall : ∀ w ∈ W, G.Adj u w
  · apply conjecture180_witnesses_of_dist_le_four_of_parent_cover G hG r hr I {u} {s} hI
    · simpa using hu
    · exact ⟨u,Finset.mem_singleton_self _⟩
    · exact fun w hw => ⟨u,Finset.mem_singleton_self _,hall w hw⟩
    · simpa using hs
    · exact radius4_indep_singleton G s
    · simp
  · push Not at hall
    obtain ⟨t,htW,htno⟩ := hall
    obtain ⟨hI', hcard, hpins, hW⟩ := radius4_exchange_hard_hole G hG r hr I hI s u hs hu
      (fun v hv ev => by by_contra! h; exact ht ⟨s,hs,v,hv,u,hu,h,ev,eu⟩)
      (fun v hv hd e => ha ⟨s,hs,v,hv,hd,e⟩)
    let I' := insert s (I.erase u)
    have ht' : t ∈ radius4W G r I' := (hW t).mpr ⟨htW,htno⟩
    have hcl' : G.IsClique (radius4W G r I' : Set V) :=
      fun x hx y hy hne => hWcl ((hW x).mp hx).1 ((hW y).mp hy).1 hne
    have hne : t ≠ s := fun e => htno (e.symm ▸ eu)
    obtain ⟨B,T,d,hBp,hBb,hTG,hT,hbound⟩ :=
      conjecture180_witnesses_of_dist_le_four_of_clique_with_anchor G hG r hr I' hI'
        hcl' t s ht' (hWcl htW hs hne) (Finset.mem_insert_self _ _) hs₄
    change I'.card = I.card at hcard
    exact ⟨B,T,d,hpins.trans hBp,hBb,hTG,hT,by simpa only [hcard] using hbound⟩

/-- WOWII #180 when a maximizing even root has eccentricity at most
four and its nonempty hard holes form a clique. -/
theorem conjecture180_of_max_even_root_dist_le_four_of_clique_holes [Fintype V] [Nontrivial V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4)
    (I : Finset V) (hi : G.IsIndepSet (I : Set V)) (hcard : I.card = G.indepNum)
    (hWcl : G.IsClique (radius4W G r I : Set V))
    (hWn : (radius4W G r I).Nonempty)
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
    conjecture180_witnesses_of_dist_le_four_of_clique_holes G hG r hr I hi hWcl hWn
  refine ⟨B, T, i, hb, hTG, ht, ?_⟩
  change 1 + G.indepNum + M ≤ _
  rw [← hx, ← hcard]
  exact (Nat.add_le_add_left (hmax x) (1 + I.card)).trans hbound

end WOWII180

#print axioms WOWII180.radius_four_dominating_by_layer_attachment

#print axioms WOWII180.radius_four_dominating_budget

#print axioms WOWII180.radius_four_dominating_by_connected_neighbors
#print axioms WOWII180.radius_four_dominating_budget_of_connected_neighbors

#print axioms WOWII180.exists_predecessor_cover_of_shared

#print axioms WOWII180.radius_four_upper_attachment

#print axioms WOWII180.radius_four_standard_budget

#print axioms WOWII180.radius4W_has_parent

#print axioms WOWII180.radius_four_witnesses_of_budget

#print axioms WOWII180.radius4_bipartite_of_extension

#print axioms WOWII180.radius_four_parent_cover_budget

#print axioms WOWII180.radius4_bipartite_of_low_extension

#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_parent_cover

#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_independent_holes

#print axioms WOWII180.conjecture180_of_max_even_root_dist_le_four_of_parent_cover

#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_repair
#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_repair_or_root_mem

#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_clique_two_parents
#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_clique_anchor

#print axioms WOWII180.radius4_exchange_hard_hole

#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_clique_holes

#print axioms WOWII180.conjecture180_of_max_even_root_dist_le_four_of_clique_holes
