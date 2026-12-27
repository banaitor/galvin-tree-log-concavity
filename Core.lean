import Size
namespace GalvinRuns
noncomputable section

def base (n : ℕ) (h : ℝ) (i : ℕ) : ℝ :=
  h * 2^n * ((n:ℝ)/2)^i / i.factorial

lemma base_pos {h : ℝ} {n : ℕ} (hn : 0 < n) (hh : 0 < h) (i : ℕ) :
    0 < base n h i := by
  unfold base
  have := Nat.factorial_pos i
  positivity

lemma base_next {h : ℝ} (n i : ℕ) :
    base n h (i+1) * (i+1:ℝ) = base n h i * ((n:ℝ)/2) := by
  unfold base
  rw [Nat.factorial_succ,pow_succ ((n:ℝ)/2)]
  push_cast
  field_simp

lemma base_scale {h : ℝ} {n t i : ℕ} (ht : 128 ≤ t) (l : t/2 ≤ i)
    :
    (1-2*(1/(t:ℝ)))*base n h i^2 ≤ base n h (i-1)*base n h (i+1) := by
  cases i with
  | zero => omega
  | succ i =>
    rw [Nat.succ_sub_one]
    have tp : (0:ℝ) < t := by exact_mod_cast (show 0<t by omega)
    have a := base_next (h := h) n i
    have b := base_next (h := h) n (i+1)
    push_cast at b
    have c : ((i:ℝ)+1)*base n h (i+1)^2 =
        ((i:ℝ)+1+1)*(base n h i * base n h (i+1+1)) := by
      linarith only [congrArg (fun z : ℝ => z * base n h (i+1)) a,
        congrArg (fun z : ℝ => z * base n h i) b]
    have bound : (t:ℝ) ≤ 2*((i:ℝ)+1+1) := by
      exact_mod_cast (show t ≤ 2*(i+1+1) by omega)
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < i+1+1 by positivity)
    rw [← c,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    field_simp
    linarith

/-- Only the analytic counting estimate is assumed in this interface.
The functions S,W and X are the actual finite model, not parameters. -/
def CountingBound (m t : ℕ) (G : SimpleGraph (Vertex m t)) : Prop :=
  ∃ h ρ : ℝ, 0 < h ∧ (ρ = 1/2 ∨ ρ = 1) ∧
  ∀ i : ℕ, t/2 ≤ i → i ≤ 5*t →
    let a : ℝ := count G (m*t-i)
    let b := base (m*t) h i *
      (S (X m t) (8*t) i + ρ * W ((m:ℝ)*t) i)
    b*(1-(1/(t:ℝ))^2) ≤ a ∧ a ≤ b*(1+(1/(t:ℝ))^2)

theorem conditional_runs {m t L : ℕ}
    (ht : 128 ≤ t) (hs : L+2 ≤ t/2)
    (wide : 969600*(4:ℝ)^L ≤ t)
    (lo : 2*(t:ℝ)*2^t ≤ (m:ℝ)^2)
    (hi : 4*(m:ℝ)^2 ≤ 9*(t:ℝ)*2^t)
    (big : 5*t < m*t)
    (bounds : ∀ G : SimpleGraph (Vertex m t), family G → CountingBound m t G) :
    ∃ p, t < p ∧ p ≤ 4*t ∧
    ∀ G : SimpleGraph (Vertex m t), family G →
    ∀ i : ℕ, p ≤ i+L → i ≤ p+L → run G (m*t-i) := by
  refine graph_reduction (verifiedShape ht hs wide lo hi) ?_ big
  intro G hG
  obtain ⟨h,ρ,hh,hρ,approx⟩ := bounds G hG
  have hn : 0 < m*t := by omega
  refine ⟨base (m*t) h,ρ,?_,?_,base_pos hn hh,?_,?_,approx⟩
  · rcases hρ with e|e <;> rw [e] <;> norm_num
  · rcases hρ with e|e <;> rw [e] <;> norm_num
  · intro i; exact Nat.cast_nonneg _
  · intro i hl _; exact base_scale ht hl (n := m*t) (h := h)

#print axioms conditional_runs
end
end GalvinRuns
