/- SPDX-License-Identifier: MIT -/
import RadiusFourLeakage

namespace WOWII180
open SimpleGraph

variable {V : Type*} [Fintype V] [Nontrivial V] [DecidableEq V]

/-- Two unsupported edges crossing out of an independent set must have
a cross edge. This makes all leakage neighborhoods nested, so a
positive deficiency pays for one extra pivot. -/
theorem conjecture180_witnesses_of_dist_le_four_of_parent_cross_edges
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist r v ≤ 4) (I : Finset V)
    (hI : G.IsIndepSet (I : Set V)) (hWn : (radius4W G r I).Nonempty)
    (hCross : ∀ x ∈ radius4W G r I, ∀ y ∈ radius4W G r I,
      ∀ a ∈ radius4W G r I, ∀ b ∈ radius4W G r I,
      x ≠ y → a ≠ b → x ≠ a → x ≠ b → y ≠ a → y ≠ b →
      ¬ G.Adj x y → G.Adj x a → G.Adj y b →
      (¬ ∃ p ∈ radius4U G r I, G.Adj p x ∧ G.Adj p a) →
      (¬ ∃ p ∈ radius4U G r I, G.Adj p y ∧ G.Adj p b) →
      G.Adj x b ∨ G.Adj y a) :
    RadiusFourWitnesses G r I := by
  classical
  rcases radius4_witnesses_or_nonempty_strict G hG r hr I hI hWn with
    h | ⟨K,hi,hk,hpin,hs,hn,hstr⟩
  · exact h
  let W := radius4W G r K
  let U := radius4U G r K
  have step : RadiusFourWitnesses G r K := by
    refine radius4_witnesses_of_parent_leakage G hG r hr K hi hn hstr ?_
    intro S hSW hiS C hδ
    let L := W.filter (fun w => (¬ ∃ p ∈ C, G.Adj p w) ∧ ∃ x ∈ S, G.Adj x w)
    let N (x : V) := L.filter (G.Adj x)
    have hwL (w : V) (hw : w ∈ L) : w ∈ W ∧ (¬ ∃ p ∈ C, G.Adj p w) ∧
        ∃ x ∈ S, G.Adj x w := Finset.mem_filter.mp hw
    have hpC (x : V) (hx : x ∈ S) (p : V) (hp : p ∈ U) (e : G.Adj p x) : p ∈ C := by
      simpa only [C,Finset.mem_filter] using And.intro hp (show ∃ y ∈ S, G.Adj p y from ⟨x,hx,e⟩)
    have hSL (x : V) (hx : x ∈ S) (w : V) (hw : w ∈ L) : x ≠ w := by
      intro e
      obtain rfl := e
      obtain ⟨p,hp,ep⟩ := (radius4W_has_parent G hG r K hi x (hSW hx)).2.2
      exact (hwL x hw).2.1 ⟨p,hpC x hx p hp ep,ep⟩
    have hNo (x : V) (hx : x ∈ S) (w : V) (hw : w ∈ L) :
        ¬ ∃ p ∈ radius4U G r I, G.Adj p x ∧ G.Adj p w := by
      rintro ⟨p,hp,ex,ew⟩
      have hp' := radius4_parent_of_hole_of_dist_three G r K (hSW hx)
        (radius4_parent_layer_three G r I hp) ex
      exact (hwL w hw).2.1 ⟨p,hpC x hx p hp' ex,ew⟩
    have hSn : S.Nonempty := Finset.card_pos.mp (Nat.zero_le C.card |>.trans_lt hδ)
    obtain ⟨x,hx,hmax⟩ := Finset.exists_max_image S (fun v => (N v).card) hSn
    refine ⟨{x},by simpa using hx,by simpa using Nat.succ_le_of_lt hδ,?_⟩
    intro b hb hbc hby
    have hbL : b ∈ L := Finset.mem_filter.mpr ⟨hb,hbc,hby⟩
    obtain ⟨y,hy,ey⟩ := hby
    refine ⟨x,by simp,?_⟩
    by_contra ex
    have hxy : x ≠ y := fun e => ex (e ▸ ey)
    have hbyN : b ∈ N y := Finset.mem_filter.mpr ⟨hbL,ey⟩
    have hbxN : b ∉ N x := fun h => ex (Finset.mem_filter.mp h).2
    have hns : ¬ N x ⊆ N y := by
      intro hsub
      have hd : N x ≠ N y := fun e => hbxN (e ▸ hbyN)
      exact (not_lt_of_ge (hmax y hy))
        (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hd⟩))
    obtain ⟨a,ha,hnay⟩ := Finset.not_subset.mp hns
    obtain ⟨haL,ea⟩ := Finset.mem_filter.mp ha
    have hab : a ≠ b := fun e => hbxN (e ▸ ha)
    have e' := hCross x (hs (hSW hx)) y (hs (hSW hy))
      a (hs (hwL a haL).1) b (hs hb) hxy hab (hSL x hx a haL) (hSL x hx b hbL)
      (hSL y hy a haL) (hSL y hy b hbL) (hiS hx hy hxy) ea ey
      (hNo x hx a haL) (hNo y hy b hbL)
    exact e'.elim ex (fun e => hnay (Finset.mem_filter.mpr ⟨haL,e⟩))
  obtain ⟨B,T,dec,hp,hb,hle,ht,hbnd⟩ := step
  exact ⟨B,T,dec,hpin.trans hp,hb,hle,ht,(Nat.add_le_add_right (Nat.add_le_add_left hk 1) _).trans hbnd⟩

end WOWII180

#print axioms WOWII180.conjecture180_witnesses_of_dist_le_four_of_parent_cross_edges
