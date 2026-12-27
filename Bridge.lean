import Parameters
import Tail
namespace GalvinRuns

/-- Equation (1) of the manuscript for the finite sum. -/
def Enumeration (m t : ℕ) (G : SimpleGraph (Vertex m t)) : Prop :=
  ∃ h ρ : ℝ, 0 < h ∧ (ρ = 1/2 ∨ ρ = 1) ∧
  ∀ i : ℕ, t/2 ≤ i → i ≤ 5*t →
    let b := base (m*t) h i *
      (S (X m t) (8*t) i + ρ * W ((m:ℝ)*t) i)
    ∃ δ : ℝ, |δ| ≤ 500*(t:ℝ)^2/m + 4*term (4*X m t) 0 (8*t) ∧
      (count G (m*t-i) : ℝ) = b*(1+δ)

theorem reduce_error {m t : ℕ} (ht : 128 ≤ t) (hm : Rounded m t)
    {G : SimpleGraph (Vertex m t)} (e : Enumeration m t G) :
    CountingBound m t G := by
  obtain ⟨lo,upper⟩ := hm
  have large : 21 ≤ m := by
    by_contra! h
    have b : m^2 ≤ 20^2 := Nat.pow_le_pow_left (by omega) _
    have := Nat.mul_le_mul_left (2*t) (show 2 ≤ 2^t from
      le_trans (show 2 ≤ t by omega) Nat.lt_two_pow_self.le)
    omega
  have hi : 4*(m:ℝ)^2 ≤ 9*(t:ℝ)*2^t := by
    have d := Nat.pow_le_pow_left (show 20*m ≤ 21*(m-1) by omega) 2
    rw [mul_pow,mul_pow] at d
    exact_mod_cast (show 4*m^2 ≤ 9*t*2^t by nlinarith only [d,upper,Nat.zero_le (t*2^t)])
  have tp : 0 < t := by omega
  have mp : 0 < m := by omega
  have xp : 0 < X m t := by unfold X; positivity
  have xh : 8*X m t ≤ 9*(t:ℝ)^2 := by
    unfold X
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α := ℝ) t)]
  have err := error_budget (m := m) ht (by exact_mod_cast lo) xp xh
  obtain ⟨h,ρ,hh,hρ,v⟩ := e
  refine ⟨h,ρ,hh,hρ,?_⟩
  intro i l r
  obtain ⟨δ,hd,eq⟩ := v i l r
  have a := abs_le.mp (hd.trans err)
  have rp : 0 < ρ := by rcases hρ with e|e <;> rw [e] <;> norm_num
  have bp := base_pos (Nat.mul_pos mp tp) hh i
  have sp := spos xp (8*t) i
  have wp : 0 < W ((m:ℝ)*t) i := by unfold W; positivity
  dsimp only
  rw [eq]
  exact ⟨mul_le_mul_of_nonneg_left (by linarith [a.1]) (by positivity),
    mul_le_mul_of_nonneg_left (by linarith [a.2]) (by positivity)⟩

theorem from_enumeration
    (enum : ∀ m t : ℕ, 2^40 ≤ t → Rounded m t →
      ∀ G : SimpleGraph (Vertex m t), family G → Enumeration m t G)
    (L : ℕ) :
    ∃ m t k : ℕ, 0 < k ∧
    ∀ G : SimpleGraph (Vertex m t), family G →
    ∀ d : ℕ, d ≤ 2*L → run G (k+d) :=
  unbounded (fun m t ht hm G hG =>
    reduce_error (by omega) hm (enum m t ht hm G hG)) L

#print axioms from_enumeration
end GalvinRuns
