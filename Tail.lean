import Binomial
namespace GalvinRuns
open Finset

lemma majorant {t : ℕ} {x : ℝ} (hx : 0 < x)
    (hi : 8*x ≤ 9*(t:ℝ)^2) :
    ∀ j ≤ 8*t, term (4*x) 0 j ≤ (9/128:ℝ)^j * (bin (80*t) j (1/9))^2 := by
  intro j hj
  induction j with
  | zero => simp [term,bin]
  | succ j ih =>
    have h := ih (by omega)
    have jr : (j:ℝ) ≤ 8*t := by exact_mod_cast (show j ≤ 8*t by omega)
    have a : 4*x ≤ 9/128 * (((↑(80*t:ℕ):ℝ)-j)*(1/9))^2 := by
      push_cast
      nlinarith [mul_nonneg (show 0 ≤ 8*(t:ℝ)-j by linarith)
        (show 0 ≤ 152*(t:ℝ)-j by linarith)]
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < ((j:ℝ)+1)*(↑(0:ℕ)+j+1:ℝ) by positivity)
    rw [nextJ, pow_succ (9/128:ℝ)]
    have b := bin_step (80*t) j (1/9) (by omega)
    simp only [Nat.cast_zero,zero_add]
    calc
      _ ≤ (9/128 * (((↑(80*t:ℕ):ℝ)-j)*(1/9))^2) *
          ((9/128:ℝ)^j * (bin (80*t) j (1/9))^2) :=
        mul_le_mul a h (term_pos (show 0 < 4*x by positivity) 0 j).le (by positivity)
      _ = (9/128:ℝ)^j * (9/128) * (((j:ℝ)+1)*bin (80*t) (j+1) (1/9))^2 := by
        rw [b]; ring
      _ = _ := by ring

lemma cutoff {t : ℕ} {x : ℝ} (hx : 0 < x)
    (hi : 8*x ≤ 9*(t:ℝ)^2) :
    term (4*x) 0 (8*t) ≤ (1/2:ℝ)^t := by
  have b : bin (80*t) (8*t) (1/9) ≤ (1+1/9:ℝ)^(80*t) := by
    rw [← bin_sum]
    exact single_le_sum (f := fun j => bin (80*t) j (1/9))
      (fun j _ => by unfold bin; positivity) (mem_range.mpr (by omega))
  apply (majorant hx hi (8*t) le_rfl).trans
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by unfold bin; positivity) b 2) (by positivity : 0 ≤ (9/128:ℝ)^(8*t))).trans
  rw [pow_mul,pow_mul,← pow_mul ((1+1/9:ℝ)^80) t 2,Nat.mul_comm t 2,pow_mul ((1+1/9:ℝ)^80),← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) _

#print axioms cutoff


lemma exp_bound {t : ℕ} (ht : 128 ≤ t) :
    1000000*(t:ℝ)^8 ≤ 2^t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    have h : (128:ℝ) ≤ t := by exact_mod_cast ht
    push_cast
    rw [pow_succ (2:ℝ) t]
    have a := pow_le_pow_left₀ (by positivity)
      (show (t:ℝ)+1 ≤ 129/128*t by linarith) 8
    rw [mul_pow] at a
    linarith only [a,ih,show (0:ℝ) ≤ (t:ℝ)^8 by positivity]

lemma error_budget {t m : ℕ} {x : ℝ} (ht : 128 ≤ t)
    (lo : 2*(t:ℝ)*2^t ≤ (m:ℝ)^2) (hx : 0 < x)
    (hi : 8*x ≤ 9*(t:ℝ)^2) :
    500*(t:ℝ)^2/m + 4*term (4*x) 0 (8*t) ≤ (1/(t:ℝ))^2 := by
  have tr : (128:ℝ) ≤ t := by exact_mod_cast ht
  have tp : (0:ℝ) < t := by linarith
  have e := exp_bound ht
  have u : 1000*(t:ℝ)^4 ≤ m := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [e,lo,mul_le_mul_of_nonneg_right
      (show (1:ℝ) ≤ 2*t by linarith) (show (0:ℝ) ≤ 2^t by positivity)]
  have mp : (0:ℝ) < m := lt_of_lt_of_le (by positivity) u
  have a : 500*(t:ℝ)^2/m ≤ (1/(t:ℝ))^2/2 := by
    field_simp
    linarith only [u]
  have b : 4*(1/2:ℝ)^t ≤ (1/(t:ℝ))^2/2 := by
    rw [one_div,inv_pow]
    field_simp
    have d := pow_le_pow_right₀ (show (1:ℝ) ≤ t by linarith) (show 2 ≤ 8 by decide)
    linarith only [e,d,sq_nonneg (t:ℝ)]
  linarith only [a,b,cutoff hx hi]

#print axioms error_budget
end GalvinRuns
