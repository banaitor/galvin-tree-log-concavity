import Binomial
import Graph
namespace GalvinRuns

lemma bigPow (t : ℕ) (ht : 128 ≤ t) :
    3*(t:ℝ)*(2:ℝ)^t < (((3:ℝ)/2)^t)^2 := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    have h : (128:ℝ) ≤ t := by exact_mod_cast ht
    push_cast
    rw [pow_succ (2:ℝ) t,pow_succ (3/2:ℝ) t]
    have a := mul_le_mul_of_nonneg_right
      (show 3*((t:ℝ)+1)*2 ≤ 9/4*(3*t) by linarith)
      (show (0:ℝ) ≤ 2^t by positivity)
    nlinarith only [a,ih]

lemma compareW {t : ℕ} {m : ℝ} (ht : 128 ≤ t) (hm : 0 < m)
    (lo : 2*(t:ℝ)*2^t ≤ m^2) (hi : m^2 ≤ 3*(t:ℝ)*2^t) :
    W (m*t) t < (3/2:ℝ)^t ∧ (197/196:ℝ)^(64*t) ≤ W (m*t) (4*t) := by
  have tr : (128:ℝ) ≤ t := by exact_mod_cast ht
  have hp := bigPow t ht
  have pp : (0:ℝ) < (3/2:ℝ)^t := by positivity
  have ma : m < (3/2:ℝ)^t := by nlinarith
  constructor
  · have a : W (m*t) t ≤ m := by
      unfold W
      field_simp
      linarith
    exact a.trans_lt ma
  · have a : m/10 ≤ W (m*t) (4*t) := by
      unfold W
      push_cast
      field_simp
      linarith
    have r : ((197/196:ℝ)^(64*t))^2 ≤ (2:ℝ)^t := by
      rw [← pow_mul,show 64*t*2 = 128*t by ring,pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) _
    apply le_trans _ a
    have c := mul_le_mul_of_nonneg_right tr (by positivity : (0:ℝ) ≤ 2^t)
    have e : ((197/196:ℝ)^(64*t))^2 ≤ (m/10)^2 := by
      linarith only [lo,c,r,show (0:ℝ) < 2^t by positivity]
    exact le_of_sq_le_sq e (by positivity)

end GalvinRuns
namespace GalvinRuns

noncomputable def X (m t : ℕ) : ℝ := ((m:ℝ)^2*t)/(2*2^t)

lemma verifiedShape {m t L : ℕ}
    (ht : 128 ≤ t) (hs : L+2 ≤ t/2)
    (wide : 969600*(4:ℝ)^L ≤ t)
    (lo : 2*(t:ℝ)*2^t ≤ (m:ℝ)^2)
    (hi : 4*(m:ℝ)^2 ≤ 9*(t:ℝ)*2^t) :
    Shape (S (X m t) (8*t)) (W ((m:ℝ)*t)) t L := by
  have tr : (128:ℝ) ≤ t := by exact_mod_cast ht
  have tp : (0:ℝ) < t := by linarith
  have mp : (0:ℝ) < m := by
    by_contra! h
    have e : (m:ℝ) = 0 := le_antisymm h (by positivity)
    rw [e] at lo
    nlinarith [show (0:ℝ) < 2*(t:ℝ)*2^t by positivity]
  have np : 0 < (m:ℝ)*t := by positivity
  have xp : 0 < X m t := by unfold X; positivity
  have xl : (t:ℝ)^2 ≤ X m t := by
    unfold X
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right lo tp.le]
  have xh : 8*X m t ≤ 9*(t:ℝ)^2 := by
    unfold X
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hi tp.le]
  obtain ⟨l,r⟩ := endpoints ht xp xl xh
  obtain ⟨a,b⟩ := compareW ht mp lo (by linarith [show (0:ℝ) < (t:ℝ)*2^t by positivity])
  refine ⟨by linarith,hs,wide,spos xp _,fun i => ?_,a.trans_le l,r.trans b,
    fun i il ir => slopes ht xp xl xh np il ir,?_⟩
  · unfold W; positivity
  · intro i il _
    cases i with
    | zero => omega
    | succ i => exact ⟨convexS xp _ i,convexW np i⟩

#print axioms verifiedShape
end GalvinRuns
