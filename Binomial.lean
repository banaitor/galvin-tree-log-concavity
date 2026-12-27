import Series
namespace GalvinRuns
open Finset
noncomputable section

def bin (n j : ℕ) (c : ℝ) : ℝ := n.choose j * c^j

theorem bin_step (n j : ℕ) (c : ℝ) (hj : j ≤ n) :
    (j+1:ℝ)*bin n (j+1) c = (n-j:ℝ)*c*bin n j c := by
  have eq := congrArg (fun z : ℕ => (z:ℝ)) (Nat.choose_succ_right_eq n j)
  dsimp at eq
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hj,Nat.cast_add,Nat.cast_one] at eq
  unfold bin
  rw [pow_succ]
  linarith only [congrArg (fun z : ℝ => z * c^j * c) eq]

theorem bin_sum (n : ℕ) (c : ℝ) :
    ∑ j ∈ range (n+1), bin n j c = (1+c)^n := by
  induction n with
  | zero => simp [bin]
  | succ n ih =>
    rw [sum_range_succ']
    have eq (i : ℕ) : bin (n+1) (i+1) c = bin n (i+1) c + c * bin n i c := by
      unfold bin
      rw [Nat.choose_succ_succ,Nat.cast_add,pow_succ]
      ring
    simp_rw [eq]
    rw [sum_add_distrib,← mul_sum,ih]
    have aux := ih
    rw [sum_range_succ'] at aux
    rw [sum_range_succ]
    have z : bin n (n+1) c = 0 := by simp [bin,Nat.choose_eq_zero_of_lt]
    rw [z,pow_succ]
    have a : bin (n+1) 0 c = bin n 0 c := by simp [bin]
    rw [a]
    linarith

theorem compare_terms {N p J : ℕ} {X c : ℝ}
    (hX : 0 < X) (hc : 0 < c) (hJ : J ≤ N)
    (low : ∀ j : ℕ, j < J → (N-j:ℝ)*c*(p+j+1:ℝ) ≤ X) :
    ∀ j ≤ J, bin N j c ≤ term X p j := by
  intro j hj
  induction j with
  | zero =>
    simp [term,bin, Nat.factorial_ne_zero]
  | succ j ih =>
    have h := ih (by omega)
    have h₁ := low j hj
    have h₂ : (0:ℝ) ≤ (N-j:ℝ) := sub_nonneg.mpr (by exact_mod_cast (show j ≤ N by omega))
    apply le_of_mul_le_mul_left _ (show 0 < ((j:ℝ)+1)*(p+j+1:ℝ) by positivity)
    rw [nextJ, mul_right_comm, bin_step _ _ _ (by omega)]
    have b : 0 ≤ bin N j c := by unfold bin; positivity
    linarith only [mul_le_mul_of_nonneg_right h₁ b,mul_le_mul_of_nonneg_left h hX.le]

theorem compare_upper {N p J : ℕ} {X c : ℝ}
    (hX : 0 < X) (hJ : J ≤ N)
    (high : ∀ j : ℕ, j < J → X ≤ (N-j:ℝ)*c*(p+j+1:ℝ)) :
    ∀ j ≤ J, term X p j ≤ bin N j c := by
  intro j hj
  induction j with
  | zero => simp [term,bin,Nat.factorial_ne_zero]
  | succ j ih =>
    have h := ih (by omega)
    have h₁ := high j hj
    apply le_of_mul_le_mul_left _ (show 0 < ((j:ℝ)+1)*(p+j+1:ℝ) by positivity)
    rw [nextJ, mul_right_comm ((j:ℝ)+1), bin_step _ _ _ (by omega)]
    have b := (term_pos hX p j).le
    linarith only [mul_le_mul_of_nonneg_right h₁ (b.trans h),
      mul_le_mul_of_nonneg_left h hX.le]

theorem endpoints {t : ℕ} {X : ℝ} (ht : 128 ≤ t) (hX : 0 < X)
    (lo : (t:ℝ)^2 ≤ X) (hi : 8*X ≤ 9*(t:ℝ)^2) :
    (3/2:ℝ)^t ≤ S X (8*t) t ∧ S X (8*t) (4*t) ≤ (197/196:ℝ)^(64*t) := by
  have tr : (128:ℝ) ≤ t := by exact_mod_cast ht
  constructor
  · have cmp := compare_terms (p := t) (N := t) (J := t) hX
        (show (0:ℝ)<1/2 by norm_num) le_rfl (by
          intro j _
          nlinarith [Nat.cast_nonneg (α := ℝ) j])
    rw [show (3/2:ℝ) = 1+1/2 by norm_num,← bin_sum]
    exact (sum_le_sum (fun j hj => cmp j (Nat.le_of_lt_succ (mem_range.mp hj)))).trans
      (sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
        (fun j _ _ => (term_pos hX t j).le))
  · have cmp := compare_upper (p := 4*t) (N := 64*t) (J := 8*t) hX (by omega)
        (c := 1/196) (by
          intro j hj
          have jr : (j:ℝ) ≤ 8*t := by exact_mod_cast hj.le
          push_cast
          nlinarith [mul_nonneg (show 0 ≤ 64*(t:ℝ)-j by linarith)
            (show 0 ≤ (j:ℝ)+1 by positivity)])
    rw [show (197/196:ℝ) = 1+1/196 by norm_num,← bin_sum]
    exact (sum_le_sum (fun j hj => cmp j (Nat.le_of_lt_succ (mem_range.mp hj)))).trans
      (sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
        (fun j _ _ => by unfold bin; positivity))

end
end GalvinRuns
