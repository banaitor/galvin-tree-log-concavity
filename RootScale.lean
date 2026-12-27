import CountReduction
namespace GalvinRuns
noncomputable section

def qRoot (n d r : ℕ) : ℝ :=
  ((n-d).choose r : ℝ) * r.factorial / (n:ℝ)^r

lemma qNext {n d r : ℕ} (hn : 0 < n) (hr : d+r ≤ n) :
    qRoot n d (r+1) * n = qRoot n d r * ((n:ℝ)-d-r) := by
  have eq := congrArg (fun z : ℕ => (z:ℝ)) (Nat.choose_succ_right_eq (n-d) r)
  dsimp at eq
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (show r ≤ n-d by omega),
    Nat.cast_sub (show d ≤ n by omega),Nat.cast_add,Nat.cast_one] at eq
  unfold qRoot
  rw [Nat.factorial_succ,pow_succ]
  push_cast
  field_simp
  linarith only [eq,congrArg (fun y : ℝ => y * (r.factorial:ℝ)) eq]

lemma qBounds {n d r : ℕ} (hn : 0 < n) (hr : d+r ≤ n) :
    1 - (r:ℝ)*(d+r:ℝ)/n ≤ qRoot n d r ∧ qRoot n d r ≤ 1 := by
  induction r with
  | zero => simp [qRoot]
  | succ r ih =>
    obtain ⟨l,u⟩ := ih (by omega)
    have h := qNext (d := d) (r := r) hn (by omega)
    have np : (0:ℝ) < n := by positivity
    have a : (d:ℝ)+r ≤ n := by exact_mod_cast (show d+r ≤ n by omega)
    have b := mul_le_mul_of_nonneg_right u (show 0 ≤ (d:ℝ)+r by positivity)
    have ll := mul_le_mul_of_nonneg_right l np.le
    rw [sub_mul,div_mul_cancel₀ _ np.ne'] at ll
    constructor
    · push_cast
      apply le_of_mul_le_mul_right _ np
      rw [sub_mul,div_mul_cancel₀ _ np.ne']
      linarith only [h,b,ll,Nat.cast_nonneg (α := ℝ) d,
        Nat.cast_nonneg (α := ℝ) r]
    · apply le_of_mul_le_mul_right _ np
      rw [h]
      nlinarith only [mul_le_mul_of_nonneg_right u (show 0 ≤ (n:ℝ)-d-r by linarith),
        Nat.cast_nonneg (α := ℝ) d,Nat.cast_nonneg (α := ℝ) r]

def rawRoot (n i d : ℕ) : ℝ :=
  ((n-d).choose (i+1) : ℝ) * 2^(n-d-(i+1))

lemma raw_eq {n i d : ℕ} (hr : d+(i+1) ≤ n) :
    rawRoot n i d = base n 1 i * W n i * qRoot n d (i+1) / 2^d := by
  have hn : 0 < n := by omega
  have pow : (2:ℝ)^n = 2^(n-d-(i+1))*2^d*2^(i+1) := by
    rw [← pow_add,← pow_add,show n-d-(i+1)+d+(i+1) = n by omega]
  unfold rawRoot base W qRoot
  rw [pow,Nat.factorial_succ,div_pow,pow_succ (2:ℝ) i,pow_succ (n:ℝ) i]
  push_cast
  have := Nat.factorial_pos i
  field_simp

#print axioms raw_eq
#print axioms qBounds
end
end GalvinRuns
