import Tail
namespace GalvinRuns
open Finset

lemma decay {x : ℝ} {t : ℕ} (hx : 0 < x)
    (hi : 8*x ≤ 9*(t:ℝ)^2) {j : ℕ} (hj : 8*t ≤ j) :
    2*term (4*x) 0 (j+1) ≤ term (4*x) 0 j := by
  have jr : 8*(t:ℝ) ≤ j := by exact_mod_cast hj
  have a : 8*x ≤ ((j:ℝ)+1)*(↑(0:ℕ)+j+1:ℝ) := by
    push_cast
    nlinarith [pow_le_pow_left₀ (by positivity) jr 2]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < ((j:ℝ)+1)*(↑(0:ℕ)+j+1:ℝ) by positivity)
  rw [mul_left_comm, nextJ]
  linarith only [mul_le_mul_of_nonneg_right a (term_pos (show 0 < 4*x by positivity) 0 j).le]

lemma sum_tail {x : ℝ} {t : ℕ} (hx : 0 < x)
    (hi : 8*x ≤ 9*(t:ℝ)^2) (f : ℕ → ℝ) (N : ℕ)
    (bound : ∀ j ∈ range N, f j ≤ 4/3*term (4*x) 0 (8*t+j+1)) :
    ∑ j ∈ range N, f j ≤ 4*term (4*x) 0 (8*t) := by
  have aux : ∑ j ∈ range N, f j + 4*term (4*x) 0 (8*t+N) ≤ 4*term (4*x) 0 (8*t) := by
    induction N with
    | zero => simp
    | succ N ih =>
      have u := ih (fun j hj => bound j (mem_range.mpr (by have := mem_range.mp hj; omega)))
      rw [sum_range_succ,← Nat.add_assoc]
      linarith only [u,bound N (mem_range.mpr (by omega)),decay hx hi (Nat.le_add_right (8*t) N),
        term_pos (show 0 < 4*x by positivity) 0 (8*t+N+1)]
  linarith only [aux,term_pos (show 0 < 4*x by positivity) 0 (8*t+N)]

/-- f is the contribution without the root, normalized by h B.
R is the normalized contribution with the root. -/
theorem assemble {x R w e : ℝ} {t i N : ℕ} (hx : 0 < x)
    (hi : 8*x ≤ 9*(t:ℝ)^2) (hw : 0 ≤ w)
    (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j)
    (head : ∀ j ≤ 8*t, term x i j*(1-e) ≤ f j ∧ f j ≤ term x i j*(1+e))
    (rest : ∀ j ∈ range N, f (8*t+1+j) ≤ 4/3*term (4*x) 0 (8*t+j+1))
    (root : w*(1-e) ≤ R ∧ R ≤ w*(1+e)) :
    ∃ δ : ℝ, |δ| ≤ e + 4*term (4*x) 0 (8*t) ∧
      (∑ j ∈ range (8*t+1+N), f j) + R = (S x (8*t) i + w)*(1+δ) := by
  have lo : S x (8*t) i*(1-e) ≤ ∑ j ∈ range (8*t+1), f j := by
    unfold S
    rw [sum_mul]
    exact sum_le_sum (fun j hj => (head j (Nat.le_of_lt_succ (mem_range.mp hj))).1)
  have up : ∑ j ∈ range (8*t+1), f j ≤ S x (8*t) i*(1+e) := by
    unfold S
    rw [sum_mul]
    exact sum_le_sum (fun j hj => (head j (Nat.le_of_lt_succ (mem_range.mp hj))).2)
  have unit : 1 ≤ S x (8*t) i := by
    have u : term x i 0 = 1 := by simp [term,Nat.factorial_ne_zero]
    rw [← u]
    exact single_le_sum (f := term x i) (fun j _ => (term_pos hx i j).le)
      (mem_range.mpr (by omega))
  have pos : 0 < S x (8*t) i + w := by linarith
  have a := sum_tail hx hi (fun j => f (8*t+1+j)) N rest
  have b : 0 ≤ ∑ j ∈ range N, f (8*t+1+j) := sum_nonneg (fun _ _ => hf _)
  have c := term_pos (show 0 < 4*x by positivity) 0 (8*t)
  have d := mul_le_mul_of_nonneg_right (show 1 ≤ S x (8*t) i + w by linarith) c.le
  rw [sum_range_add]
  refine ⟨((∑ j ∈ range (8*t+1), f j) + (∑ j ∈ range N, f (8*t+1+j)) + R) /
    (S x (8*t) i + w) - 1, ?_, ?_⟩
  · rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ pos]
      linarith only [lo,root.1,b,d,c]
    · rw [sub_le_iff_le_add, div_le_iff₀ pos]
      linarith only [up,root.2,a,d]
  · rw [add_comm 1, sub_add_cancel, mul_div_cancel₀ _ pos.ne']

#print axioms assemble
end GalvinRuns
