import RootFamily
namespace GalvinRuns

lemma choose_upper_real {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (n.choose k : ℝ) ≤ (n:ℝ)^k / k.factorial := by
  by_cases hk : k ≤ n
  · have u := (qBounds hn (show 0+k ≤ n by omega)).2
    unfold qRoot at u
    rw [Nat.sub_zero,div_le_iff₀ (by positivity),one_mul] at u
    have := Nat.factorial_pos k
    exact (le_div_iff₀ (by positivity)).mpr u
  · rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero]
    positivity

lemma term_le_zero_index {x : ℝ} (hx : 0 < x) (i j : ℕ) :
    term x i j ≤ term x 0 j := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    apply le_trans _ ih
    rw [nextP,div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) j])
      (term_pos hx i j).le

lemma tail_power {x : ℝ} (hx : 0 < x) {i j : ℕ} (hij : i ≤ j) :
    2^(i+j) * term x i j ≤ term (4*x) 0 j := by
  have p : (2:ℝ)^(i+j) ≤ 4^j := by
    rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    _ ≤ 4^j * term x 0 j := mul_le_mul p (term_le_zero_index hx i j)
      (term_pos hx i j).le (by positivity)
    _ = _ := by unfold term; rw [mul_pow]; ring

/-- Conversion of the crude orientation bound into the normalized model. -/
theorem layer_scale {m t j : ℕ} (hj : j ≤ m) (i : ℕ) :
    ((m:ℝ)^j / j.factorial) * ((↑(m*t:ℕ):ℝ)^(i+j) / (i+j).factorial) *
      2^((m-j)*t) =
    base (m*t) 1 i * (2^(i+j) * term (X m t) i j) := by
  have ep : (2:ℝ)^(m*t) = 2^((m-j)*t) * (2^t)^j := by
    rw [← pow_mul,← pow_add,show (m-j)*t+t*j = m*t by
      rw [Nat.mul_comm t j,← Nat.add_mul,Nat.sub_add_cancel hj]]
  unfold base term X
  rw [ep,Nat.cast_mul]
  simp only [div_pow,mul_pow,pow_add,← pow_mul (m:ℝ) 2 j,
    Nat.mul_comm 2 j,pow_mul (m:ℝ) j 2]
  have := Nat.factorial_pos i
  have := Nat.factorial_pos j
  have := Nat.factorial_pos (i+j)
  field_simp

#print axioms layer_scale
#print axioms tail_power
end GalvinRuns
