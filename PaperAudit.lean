import MainTheorem

namespace GalvinRuns
open Finset
open scoped Classical
variable {m t : ℕ} {G : SimpleGraph (Vertex m t)}

noncomputable def paperD (G : SimpleGraph (Vertex m t)) (k : ℕ) : ℝ :=
  (count G (k-1) : ℝ) * count G (k+1) / (count G k : ℝ)^2

lemma interior_ratio {k : ℕ} (kp : 0 < k) (u : run G k) :
    0 < k ∧ k < G.indepNum ∧ 0 < count G k ∧ 1 < paperD G k := by
  unfold run at u
  have pos : 0 < count G (k-1) * count G (k+1) := lt_of_le_of_lt (Nat.zero_le _) u
  have plus : 0 < count G (k+1) := Nat.pos_of_mul_pos_left pos
  obtain ⟨s,hs⟩ := card_pos.mp (show 0 < (G.indepSetFinset (k+1)).card from plus)
  have a := SimpleGraph.mem_indepSetFinset_iff.mp hs
  have hnum := a.isIndepSet.card_le_indepNum
  rw [a.card_eq] at hnum
  obtain ⟨v,hv,sz⟩ := exists_subset_card_eq (show k ≤ s.card by rw [a.card_eq]; omega)
  have cp : 0 < count G k := by
    apply card_pos.mpr
    refine ⟨v,SimpleGraph.mem_indepSetFinset_iff.mpr ⟨?_,sz⟩⟩
    rw [SimpleGraph.isIndepSet_iff]
    intro x hx y hy ne
    exact G.isIndepSet_iff.mp a.isIndepSet (hv hx) (hv hy) ne
  refine ⟨kp,hnum,cp,?_⟩
  unfold paperD
  rw [lt_div_iff₀ (by positivity),one_mul]
  exact_mod_cast u

theorem paper_window {L : ℕ} (ht : 2^40 ≤ t) (hL : 16^L ≤ t) (hm : Rounded m t) :
    ∃ p, t < p ∧ p ≤ 4*t ∧
    ∀ G : SimpleGraph (Vertex m t), family G →
    ∀ i : ℕ, p ≤ i+L → i ≤ p+L →
      0 < m*t-i ∧ m*t-i < G.indepNum ∧ 0 < count G (m*t-i) ∧ 1 < paperD G (m*t-i) := by
  obtain ⟨p,hp,hq,w⟩ := galvin_window ht hL hm
  have large := rounded_large (by omega) hm
  have big := Nat.mul_le_mul_right t large
  have le : L < 16^L := (Nat.lt_two_pow_self (n := L)).trans_le (Nat.pow_le_pow_left (by decide) _)
  exact ⟨p,hp,hq,fun G hg i a b => interior_ratio (by omega) (w G hg i a b)⟩

#print axioms paper_window
end GalvinRuns
