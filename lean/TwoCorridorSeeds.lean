/- SPDX-License-Identifier: MIT -/
import TwoCorridors

namespace WOWII180
open SimpleGraph

variable {V W : Type*}

private theorem hom_dist_le_of_connected {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hG : G.Connected) (a b : V) :
    H.dist (f a) (f b) ≤ G.dist a b := by
  obtain ⟨p,hp⟩ := hG.exists_walk_length_eq_dist a b
  have h := SimpleGraph.dist_le (p.map f)
  rw [Walk.length_map,hp] at h
  exact h

/-- An isomorphism of connected graphs preserves every distance. -/
theorem connected_iso_dist_eq {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : G.Connected) (a b : V) :
    H.dist (e a) (e b) = G.dist a b := by
  let f : G →g H := ⟨e,e.map_rel_iff.mpr⟩
  let g : H →g G := ⟨e.symm,e.symm.map_rel_iff.mpr⟩
  have hH := e.connected_iff.mp hG
  apply Nat.le_antisymm
  · exact hom_dist_le_of_connected f hG a b
  · have h := hom_dist_le_of_connected g hH (e a) (e b)
    change G.dist (e.symm (e a)) (e.symm (e b)) ≤ H.dist (e a) (e b) at h
    simpa using h

private theorem iso_even_card [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : G.Connected) (a : V) :
    (Finset.univ.filter (fun x => Even (G.dist a x))).card =
      (Finset.univ.filter (fun y => Even (H.dist (e a) y))).card := by
  classical
  apply Finset.card_bij (fun x _ => e x)
  · intro x hx
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and,connected_iso_dist_eq e hG] using hx
  · intro x _ y _ h
    exact e.injective h
  · intro y hy
    obtain ⟨x,rfl⟩ := e.surjective y
    refine ⟨x,?_,rfl⟩
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and,connected_iso_dist_eq e hG] using hy

/-- Transport the entire fixed-root witness statement through an isomorphism. -/
theorem iso_subdivisionWitnesses [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : G.Connected) (h : subdivisionWitnesses G) :
    subdivisionWitnesses H := by
  classical
  intro r J hJ
  let a := e.symm r
  have ha : e a = r := by simp [a]
  let I := J.map e.symm.toEquiv.toEmbedding
  have hI : G.IsIndepSet (I : Set V) := iso_finite_indep_image e.symm J hJ
  obtain ⟨B,T,dec,hB,hTle,hT,hbudget⟩ := h a I hI
  let D := B.map e.toEquiv.toEmbedding
  have hD := iso_finite_bipartite_image e B hB
  obtain ⟨S,decS,hSle,hS,hLS⟩ := @iso_spanning_tree_transport _ _ _ _ _ _ e T dec hTle hT
  have hE := iso_even_card e hG a
  rw [ha] at hE
  have hIcard : I.card = J.card := Finset.card_map _
  have hDcard : D.card = B.card := Finset.card_map _
  refine ⟨D,S,decS,hD,hSle,hS,?_⟩
  rw [hIcard,hE] at hbudget
  rw [hLS,hDcard]
  exact hbudget

private theorem twoCorridors_connected {G : SimpleGraph V} (hG : G.Connected)
    (u v s t : V) (n m : ℕ) :
    (twoCorridors G u v s t n m).Connected :=
  corridor_connected _ _ _ _ (corridor_connected G u v n hG)

/-- Grow both corridors from their simultaneous residue seeds. -/
theorem twoCorridors_witnesses_of_residue_seeds [Fintype V]
    (G : SimpleGraph V) (u v s t : V) (n m : ℕ) (hG : G.Connected)
    (huv : u ≠ v) (hst : s ≠ t) (hn : G.dist u v ≤ n) (hm : G.dist s t ≤ m)
    (hseed : subdivisionWitnesses (twoCorridors G u v s t
      (corridorSeed (G.dist u v) n) (corridorSeed (G.dist s t) m))) :
    subdivisionWitnesses (twoCorridors G u v s t n m) := by
  let a := corridorSeed (G.dist u v) n
  let b := corridorSeed (G.dist s t) m
  have hb : G.dist s t ≤ b := (corridorSeed_bounds _ _ hm).1
  have hs' : subdivisionWitnesses (twoCorridors G s t u v b a) :=
    iso_subdivisionWitnesses (twoCorridorsExchangeIso G u v s t a b)
      (twoCorridors_connected hG u v s t a b) hseed
  have hfirst : subdivisionWitnesses (twoCorridors G s t u v b n) :=
    twoCorridors_witnesses_of_second_seed G s t u v b n hG huv (by omega) hn hs'
  have hback : subdivisionWitnesses (twoCorridors G u v s t n b) :=
    iso_subdivisionWitnesses (twoCorridorsExchangeIso G s t u v b n)
      (twoCorridors_connected hG s t u v b n) hfirst
  exact twoCorridors_witnesses_of_second_seed G u v s t n m hG hst (by omega) hm hback

/-- Sixteen starting length pairs suffice for two arbitrary long
corridors on a fixed core with fixed terminals. -/
theorem twoCorridors_witnesses_of_sixteen_seeds [Fintype V]
    (G : SimpleGraph V) (u v s t : V) (hG : G.Connected)
    (huv : u ≠ v) (hst : s ≠ t)
    (hs : ∀ i j : Fin 4, subdivisionWitnesses (twoCorridors G u v s t
      (G.dist u v+i.val) (G.dist s t+j.val)))
    (n m : ℕ) (hn : G.dist u v ≤ n) (hm : G.dist s t ≤ m) :
    subdivisionWitnesses (twoCorridors G u v s t n m) := by
  apply twoCorridors_witnesses_of_residue_seeds G u v s t n m hG huv hst hn hm
  exact hs ⟨(n-G.dist u v)%4,by omega⟩ ⟨(m-G.dist s t)%4,by omega⟩

end WOWII180

#print axioms WOWII180.iso_subdivisionWitnesses
#print axioms WOWII180.twoCorridors_witnesses_of_sixteen_seeds
