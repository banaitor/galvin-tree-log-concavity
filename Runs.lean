import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Data.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace GalvinRuns

/-- Curvature gain when adding two log-convex triples. -/
theorem mixture {a b A B u v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hA : 0 < A) (hB : 0 < B) (sep : 101 * B ≤ 100 * A)
    (hu : a ≤ A * u) (hv : b ≤ B * v) :
    (a + b)^2 + a*b/10100 ≤ (A*a + B*b)*(u+v) := by
  have gap : A*B ≤ 10100*(A-B)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr sep)
      (show 0 ≤ 101*A - 100*B by linarith)]
  have step : A*B*((a+b)^2+a*b/10100) ≤ (A*a+B*b)*(B*a+A*b) := by
    linarith only [mul_le_mul_of_nonneg_left gap (show 0 ≤ a*b by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < A*B by positivity)
  calc
    _ ≤ _ := step
    _ ≤ (A*a+B*b)*(B*(A*u)+A*(B*v)) := by gcongr
    _ = _ := by ring

/-- For y = a/b in [1/(4s),2s]. -/
theorem balanced {a b s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h₁ : b ≤ 4*s*a) (h₂ : a ≤ 2*s*b) (hs : 1 ≤ s) :
    (a+b)^2 ≤ 16*s*(a*b) := by
  nlinarith only [mul_le_mul_of_nonneg_right h₁ hb.le,
    mul_le_mul_of_nonneg_right h₂ ha.le,
    mul_le_mul_of_nonneg_right hs (show 0 ≤ a*b by positivity),
    show 0 < a*b by positivity]

end GalvinRuns

namespace GalvinRuns

theorem cost {x : ℝ} (hx : 0 < x) (h : x ≤ 1/16) :
    (1+x^2)^2 < (1-2*x)*(1+6*x)*(1-x^2)^2 := by
  have a : 1+3*x ≤ (1-2*x)*(1+6*x) := by nlinarith
  have b : 1-x ≤ (1-x^2)^2 := by nlinarith [sq_nonneg (x^2)]
  have c := mul_le_mul a b (by linarith) (by nlinarith)
  have d : 1+x^2 ≤ 1+x/4 := by nlinarith
  have e := mul_self_le_mul_self (by positivity : 0 ≤ 1+x^2) d
  nlinarith only [c,e,hx,show x*x ≤ x/16 by nlinarith]

theorem gain {a b A B u v s x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hA : 0 < A) (hB : 0 < B) (sep : 101 * B ≤ 100 * A)
    (hu : a ≤ A * u) (hv : b ≤ B * v)
    (h₁ : b ≤ 4*s*a) (h₂ : a ≤ 2*s*b) (hs : 1 ≤ s)
    (hx : 0 < x) (size : 969600*s*x ≤ 1) :
    (1+6*x)*(a+b)^2 ≤ (A*a+B*b)*(u+v) := by
  have l := mul_le_mul_of_nonneg_right (balanced ha hb h₁ h₂ hs) hx.le
  have r := mul_le_mul_of_nonneg_right size (show 0 ≤ a*b by positivity)
  linarith only [l,r,mixture ha hb hA hB sep hu hv]

/-- Recover raw coefficients from the normalized model on three adjacent indices.
    x=1/t, s=4^L. The scale includes h and B. -/
theorem transfer {a b A B u v s x l c r f g h : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hA : 0 < A) (hB : 0 < B) (sep : 101 * B ≤ 100 * A)
    (hu : a ≤ A * u) (hv : b ≤ B * v)
    (h₁ : b ≤ 4*s*a) (h₂ : a ≤ 2*s*b) (hs : 1 ≤ s)
    (hx : 0 < x) (small : x ≤ 1/16) (size : 969600*s*x ≤ 1)
    (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (scale : (1-2*x)*g^2 ≤ f*h)
    (left : f*(A*a+B*b)*(1-x^2) ≤ l)
    (mid : c ≤ g*(a+b)*(1+x^2)) (hc : 0 ≤ c)
    (right : h*(u+v)*(1-x^2) ≤ r) : c^2 < l*r := by
  have pu : 0 < u := pos_of_mul_pos_right (ha.trans_le hu) hA.le
  have pv : 0 < v := pos_of_mul_pos_right (hb.trans_le hv) hB.le
  have he : 0 < 1-x^2 := by nlinarith
  have hp : 0 < 1-2*x := by linarith
  have hl : 0 < l := lt_of_lt_of_le (by positivity) left
  have inc := gain ha hb hA hB sep hu hv h₁ h₂ hs hx size
  calc
    c^2 ≤ (g*(a+b)*(1+x^2))^2 := by gcongr
    _ = (1+x^2)^2 * (g^2*(a+b)^2) := by ring
    _ < (1-2*x)*(1+6*x)*(1-x^2)^2 * (g^2*(a+b)^2) :=
      mul_lt_mul_of_pos_right (cost hx small) (by positivity)
    _ = ((1-2*x)*g^2)*((1+6*x)*(a+b)^2)*(1-x^2)^2 := by ring
    _ ≤ (f*h)*((A*a+B*b)*(u+v))*(1-x^2)^2 := by gcongr
    _ = f*(A*a+B*b)*(1-x^2)*(h*(u+v)*(1-x^2)) := by ring
    _ ≤ l*r := mul_le_mul left right (by positivity) hl.le
end GalvinRuns
