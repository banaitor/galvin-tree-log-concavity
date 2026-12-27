import FamilyTail
namespace GalvinRuns
open Finset
variable {m t : ℕ} {G : SimpleGraph (Vertex m t)}

/-- Any finite prefix starting at 8t+1. For the exact tail take N = m-8*t.
The proof also permits the zero padding used by normalized_partition. -/
theorem sum_family_tail (hg : family G) (ht : 128 ≤ t) (hm : Rounded m t)
    {h : ℝ} (hh : 3/4 ≤ h) {i : ℕ} (hi : i ≤ 5*t) (N : ℕ) :
    (∑ j ∈ range N, normalizedLayer G h i (8*t+1+j)) ≤
      4*term (4*X m t) 0 (8*t) ∧
    4*term (4*X m t) 0 (8*t) ≤ 4*(1/2:ℝ)^t := by
  have large : 21 ≤ m := by
    have b := hm.1
    by_contra! h
    have c : m^2 ≤ 20^2 := Nat.pow_le_pow_left (by omega) _
    have := Nat.mul_le_mul_left (2*t) (show 2 ≤ 2^t from
      le_trans (show 2 ≤ t by omega) Nat.lt_two_pow_self.le)
    omega
  have upper := hm.2
  have u : 4*(m:ℝ)^2 ≤ 9*(t:ℝ)*2^t := by
    have d := Nat.pow_le_pow_left (show 20*m ≤ 21*(m-1) by omega) 2
    rw [mul_pow,mul_pow] at d
    exact_mod_cast (show 4*m^2 ≤ 9*t*2^t by nlinarith only [d,upper,Nat.zero_le (t*2^t)])
  have tp : 0 < t := by omega
  have mp : 0 < m := by omega
  have xp : 0 < X m t := by unfold X; positivity
  have xh : 8*X m t ≤ 9*(t:ℝ)^2 := by
    unfold X
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α := ℝ) t)]
  refine ⟨sum_tail xp xh (fun j => normalizedLayer G h i (8*t+1+j)) N ?_,
    mul_le_mul_of_nonneg_left (cutoff xp xh) (by norm_num)⟩
  intro j _
  rw [show 8*t+j+1 = 8*t+1+j by omega]
  exact family_tail hg mp tp hh (by omega)

theorem paper_tail (hg : family G) (ht : 128 ≤ t) (hm : Rounded m t)
    {h ρ : ℝ} (f : EdgeFactors m t G h ρ) {i : ℕ} (hi : i ≤ 5*t) :
    (∑ j ∈ range (m-8*t), normalizedLayer G h i (8*t+1+j)) ≤ 4*(1/2:ℝ)^t := by
  have hh : 3/4 ≤ h := by cases f <;> norm_num
  obtain ⟨a,b⟩ := sum_family_tail hg ht hm hh hi (m-8*t)
  exact a.trans b

#print axioms sum_family_tail
#print axioms paper_tail
end GalvinRuns
