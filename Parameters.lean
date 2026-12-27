import Core
namespace GalvinRuns

/-- Characterization of the ceiling of the square root without real logarithms. -/
def Rounded (m t : ℕ) : Prop :=
  2*t*2^t ≤ m^2 ∧ (m-1)^2 < 2*t*2^t

lemma width_bound (L : ℕ) : L+2 ≤ 2*4^L := by
  induction L with
  | zero => norm_num
  | succ L ih => rw [pow_succ]; omega

theorem paper_parameters {m t L : ℕ}
    (ht : 2^40 ≤ t) (hL : 16^L ≤ t) (hm : Rounded m t)
    (bounds : ∀ G : SimpleGraph (Vertex m t), family G → CountingBound m t G) :
    ∃ p, t < p ∧ p ≤ 4*t ∧
    ∀ G : SimpleGraph (Vertex m t), family G →
    ∀ i : ℕ, p ≤ i+L → i ≤ p+L → run G (m*t-i) := by
  obtain ⟨lo,upper⟩ := hm
  have large : 21 ≤ m := by
    have a : 1 ≤ 2^t := Nat.one_le_two_pow
    by_contra! h
    have b : m^2 ≤ 20^2 := Nat.pow_le_pow_left (by omega) _
    have := Nat.mul_le_mul_left (2*t) a
    omega
  have hi : 4*m^2 ≤ 9*t*2^t := by
    have d := Nat.pow_le_pow_left (show 20*m ≤ 21*(m-1) by omega) 2
    rw [mul_pow,mul_pow] at d
    nlinarith only [d,upper,Nat.zero_le (t*2^t)]
  have w : 969600*4^L ≤ t := by
    have a : (969600*4^L)^2 ≤ t^2 := by
      rw [mul_pow,← pow_mul,Nat.mul_comm L 2,pow_mul,show (4:ℕ)^2=16 by decide,sq t]
      exact Nat.mul_le_mul (by omega) hL
    nlinarith
  have hs : L+2 ≤ t/2 := by
    have := width_bound L
    omega
  apply conditional_runs (by omega) hs (by exact_mod_cast w)
    (by exact_mod_cast lo) (by exact_mod_cast hi) _ bounds
  exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)

#print axioms paper_parameters

lemma rounded_exists (t : ℕ) (ht : 0 < t) : ∃ m, Rounded m t := by
  let a := 2*t*2^t
  have ha : 0 < a := by unfold a; positivity
  have ex : ∃ m : ℕ, a ≤ m^2 := ⟨a,by nlinarith⟩
  have h := Nat.find_spec ex
  have hp : 0 < Nat.find ex := by
    by_contra! h0
    rw [show Nat.find ex = 0 by omega] at h
    simp at h
    omega
  exact ⟨Nat.find ex,h,lt_of_not_ge (Nat.find_min ex (show Nat.find ex - 1 < Nat.find ex by omega))⟩

theorem unbounded
    (bounds : ∀ m t : ℕ, 2^40 ≤ t → Rounded m t →
      ∀ G : SimpleGraph (Vertex m t), family G → CountingBound m t G)
    (L : ℕ) :
    ∃ m t k : ℕ, 0 < k ∧
    ∀ G : SimpleGraph (Vertex m t), family G →
    ∀ d : ℕ, d ≤ 2*L → run G (k+d) := by
  let t := 2^40 + 16^L
  have ht : 2^40 ≤ t := Nat.le_add_right _ _
  have hL : 16^L ≤ t := Nat.le_add_left _ _
  obtain ⟨m,hm⟩ := rounded_exists t (by omega)
  obtain ⟨p,hp,hq,h⟩ := paper_parameters ht hL hm (bounds m t ht hm)
  have size := hm.1
  have a : 1 ≤ 2^t := Nat.one_le_two_pow
  have b := Nat.mul_le_mul_left (2*t) a
  have large : 5 < m := by
    by_contra! hl
    have := Nat.pow_le_pow_left hl 2
    omega
  have big := Nat.mul_lt_mul_of_pos_right large (show 0 < t by omega)
  have le : L < 16^L := (Nat.lt_two_pow_self (n := L)).trans_le (Nat.pow_le_pow_left (by decide) _)
  refine ⟨m,t,m*t-(p+L),by omega,?_⟩
  intro G hG d hd
  rw [show m*t-(p+L)+d = m*t-(p+L-d) by omega]
  exact h G hG _ (by omega) (by omega)

#print axioms unbounded
end GalvinRuns
