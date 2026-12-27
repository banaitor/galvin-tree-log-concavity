import Runs

namespace GalvinRuns

/-- First crossing. No monotonicity needed for existence. -/
theorem crossing (z : ℕ → ℝ) (t : ℕ)
    (lo : 1 < z t) (hi : z (4*t) ≤ 1)
    (step : ∀ i, t ≤ i → i < 4*t → z i ≤ 4*z (i+1)) :
    ∃ p, t < p ∧ p ≤ 4*t ∧ 1 < 4*z p ∧ z p ≤ 1 := by
  classical
  have ex : ∃ p, t ≤ p ∧ z p ≤ 1 := ⟨4*t, by omega, hi⟩
  let p := Nat.find ex
  have spec : t ≤ p ∧ z p ≤ 1 := Nat.find_spec ex
  have ub : p ≤ 4*t := Nat.find_min' ex ⟨by omega,hi⟩
  have lt : t < p := lt_of_le_of_ne spec.1 (by
    intro e
    exact lo.not_ge (e.symm ▸ spec.2))
  refine ⟨p,lt,ub,?_,spec.2⟩
  have prev : 1 < z (p-1) := by
    by_contra! h
    have : p ≤ p-1 := Nat.find_min' ex ⟨by omega,h⟩
    omega
  have h := step (p-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at h
  exact prev.trans_le h

theorem travel {z : ℕ → ℝ} {a b d : ℕ}
    (step : ∀ i, a ≤ i → i < b → z (i+1) ≤ z i ∧ z i ≤ 4*z (i+1))
    (za : 0 ≤ z a) (ab : a ≤ b) (dist : b ≤ a+d) :
    z b ≤ z a ∧ z a ≤ 4^d*z b := by
  induction d generalizing b with
  | zero =>
    have : b = a := by omega
    simp [this]
  | succ d ih =>
    by_cases h : a = b
    · subst b
      exact ⟨le_rfl, le_mul_of_one_le_left za (one_le_pow₀ (by norm_num))⟩
    obtain ⟨x,y⟩ := ih (b := b-1) (fun i l r => step i l (by omega)) (by omega) (by omega)
    have k := step (b-1) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ b)] at k
    refine ⟨k.1.trans x, y.trans ?_⟩
    rw [pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left k.2 (by positivity)

theorem band {z : ℕ → ℝ} {p i L : ℕ}
    (pos : ∀ k, 0 < z k)
    (step : ∀ k, min p i ≤ k → k < max p i →
       z (k+1) ≤ z k ∧ z k ≤ 4*z (k+1))
    (lo : 1 < 4*z p) (hi : z p ≤ 1)
    (l : p ≤ i+L) (r : i ≤ p+L) :
    1 ≤ 4*(4:ℝ)^L*z i ∧ z i ≤ (4:ℝ)^L := by
  have pow : (1:ℝ) ≤ 4^L := one_le_pow₀ (by norm_num)
  rcases le_total p i with h|h
  · rw [min_eq_left h,max_eq_right h] at step
    obtain ⟨a,b⟩ := travel step (pos p).le h r
    exact ⟨by linarith, a.trans (hi.trans pow)⟩
  · rw [min_eq_right h,max_eq_left h] at step
    obtain ⟨a,b⟩ := travel step (pos i).le h l
    have c := mul_le_mul_of_nonneg_right pow (pos i).le
    exact ⟨by linarith, b.trans (mul_le_of_le_one_right (by positivity) hi)⟩

#print axioms transfer
#print axioms band
end GalvinRuns
