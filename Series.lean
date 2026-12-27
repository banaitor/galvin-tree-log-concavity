import Model
namespace GalvinRuns
open Finset
noncomputable section

def term (X : ℝ) (p j : ℕ) : ℝ :=
  X^j * p.factorial / ((j.factorial : ℝ) * (p+j).factorial)

def S (X : ℝ) (J p : ℕ) := ∑ j ∈ range (J+1), term X p j

def W (n : ℝ) (p : ℕ) := n / (2*((p:ℝ)+1))

variable {X : ℝ}
theorem term_pos (h : 0 < X) (p j : ℕ) : 0 < term X p j := by
  unfold term
  have := Nat.factorial_pos p
  have := Nat.factorial_pos j
  have := Nat.factorial_pos (p+j)
  positivity

theorem spos (h : 0 < X) (J p : ℕ) : 0 < S X J p :=
  sum_pos (fun j _ => term_pos h p j) (nonempty_range_iff.mpr (by omega))

theorem nextP (X : ℝ) (p j : ℕ) :
    term X (p+1) j = term X p j * ((p:ℝ)+1)/(p+j+1 : ℝ) := by
  unfold term
  rw [show p+1+j = (p+j)+1 by omega,Nat.factorial_succ,Nat.factorial_succ]
  push_cast
  ring_nf
  field_simp
  ring

theorem nextJ (X : ℝ) (p j : ℕ) :
    ((j:ℝ)+1)*(p+j+1:ℝ)*term X p (j+1) = X * term X p j := by
  unfold term
  rw [← Nat.add_assoc, Nat.factorial_succ,Nat.factorial_succ,pow_succ]
  push_cast
  field_simp

theorem convexS (h : 0 < X) (J p : ℕ) :
    S X J (p+1)^2 ≤ S X J p * S X J (p+2) := by
  rw [mul_comm (S X J p), ← div_le_iff₀ (spos h J p)]
  refine (sq_sum_div_le_sum_sq_div _ (term X (p+1)) (g := term X p)
    (fun j _ => term_pos h p j)).trans ?_
  apply sum_le_sum
  intro j _
  rw [nextP X (p+1), nextP X p]
  have ht := term_pos h p j
  push_cast
  field_simp
  nlinarith [Nat.cast_nonneg (α := ℝ) j]

theorem convexW {n : ℝ} (hn : 0 < n) (p : ℕ) :
    W n (p+1)^2 ≤ W n p * W n (p+2) := by
  unfold W
  push_cast
  field_simp
  nlinarith
def moment (X : ℝ) (J p : ℕ) :=
  ∑ j ∈ range (J+1), (j:ℝ)*term X p j

def second (X : ℝ) (J p : ℕ) :=
  ∑ j ∈ range (J+1), (j:ℝ)*((p:ℝ)+j)*term X p j

theorem shift (X : ℝ) (J p : ℕ) :
    second X J p = X * ∑ j ∈ range J, term X p j := by
  unfold second
  rw [sum_range_succ', mul_sum]
  simp only [Nat.cast_zero,zero_mul,add_zero,Nat.cast_succ,← add_assoc]
  exact sum_congr rfl fun j _ => nextJ X p j

theorem prev (X : ℝ) (J p : ℕ) :
    ((p:ℝ)+1)*S X J p =
      ((p:ℝ)+1)*S X J (p+1) + moment X J (p+1) := by
  unfold S moment
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [nextP]
  field_simp
  ring

theorem moments {t p : ℕ} (ht : 128 ≤ t) (h : 0 < X)
    (lo : (t:ℝ)^2 ≤ X) (hi : 8*X ≤ 9*(t:ℝ)^2)
    (hp : p ≤ 5*t) :
    (t:ℝ)*S X (8*t) p ≤ 14*moment X (8*t) p ∧
    16*moment X (8*t) p ≤ 17*(t:ℝ)*S X (8*t) p := by
  have tr : (0:ℝ) < t := by exact_mod_cast (show 0<t by omega)
  have pr : (p:ℝ) ≤ 5*t := by exact_mod_cast hp
  have id := shift X (8*t) p
  have split : S X (8*t) p =
      (∑ j ∈ range (8*t), term X p j) + term X p (8*t) := sum_range_succ _ _
  have top : (t:ℝ)*term X p (8*t) ≤ moment X (8*t) p := by
    unfold moment
    have le := single_le_sum (f := fun j : ℕ => (j:ℝ)*term X p j)
      (fun j _ => mul_nonneg (Nat.cast_nonneg _) (term_pos h p j).le)
      (mem_range.mpr (Nat.lt_succ_self (8*t)))
    refine le_trans ?_ le
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show t ≤ 8*t by omega)) (term_pos h p (8*t)).le
  have cap : second X (8*t) p ≤ 13*(t:ℝ)*moment X (8*t) p := by
    unfold moment second
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    have jr : (j:ℝ) ≤ 8*t := by exact_mod_cast (Nat.le_of_lt_succ (mem_range.mp hj))
    linarith only [mul_le_mul_of_nonneg_right
      (show (p:ℝ)+j ≤ 13*t by linarith)
      (show 0 ≤ (j:ℝ)*term X p j from mul_nonneg (Nat.cast_nonneg _) (term_pos h p j).le)]
  have floor : 2*(t:ℝ)*moment X (8*t) p ≤
      second X (8*t) p + (t:ℝ)^2*S X (8*t) p := by
    unfold moment second S
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro j _
    have nn := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (Nat.cast_nonneg (α := ℝ) p)
    linarith only [mul_nonneg (add_nonneg (sq_nonneg ((j:ℝ)-t)) nn) (term_pos h p j).le]
  have z := (spos h (8*t) p).le
  have tail := (term_pos h p (8*t)).le
  have init : 0 ≤ ∑ j ∈ range (8*t), term X p j :=
    sum_nonneg fun j _ => (term_pos h p j).le
  constructor
  · apply le_of_mul_le_mul_left _ tr
    linarith only [id,cap,mul_le_mul_of_nonneg_left top tr.le,
      mul_le_mul_of_nonneg_right lo init,
      congrArg (fun a : ℝ => (t:ℝ)^2*a) split]
  · apply le_of_mul_le_mul_left _ tr
    linarith only [floor,id,mul_nonneg h.le tail,
      mul_le_mul_of_nonneg_right hi z,congrArg (fun a : ℝ => X*a) split]

theorem slopes {t p : ℕ} {n : ℝ} (ht : 128 ≤ t) (h : 0 < X)
    (lo : (t:ℝ)^2 ≤ X) (hi : 8*X ≤ 9*(t:ℝ)^2)
    (hn : 0 < n) (bot : t/2 ≤ p) (top : p ≤ 5*t) :
    101*(W n (p-1)/W n p) ≤ 100*(S X (8*t) (p-1)/S X (8*t) p) ∧
    S X (8*t) (p-1)/S X (8*t) p ≤ 4*(W n (p-1)/W n p) := by
  obtain ⟨l,r⟩ := moments ht h lo hi top
  have tr : (128:ℝ) ≤ t := by exact_mod_cast ht
  have pr : (p:ℝ) ≤ 5*t := by exact_mod_cast top
  have br : (t:ℝ) ≤ 2*p+1 := by exact_mod_cast (show t ≤ 2*p+1 by omega)
  cases p with
  | zero => omega
  | succ p =>
    rw [Nat.succ_sub_one]
    have sp := spos h (8*t) (p+1)
    have eq := prev X (8*t) p
    have low := mul_le_mul_of_nonneg_right (show (p:ℝ)+102 ≤ 100*(t:ℝ)/14 by
      push_cast at pr; linarith) sp.le
    have high := mul_le_mul_of_nonneg_right (show 17*(t:ℝ) ≤ 16*(3*p+7:ℝ) by
      push_cast at br; linarith) sp.le
    unfold W
    push_cast
    constructor <;> field_simp <;> linarith only [l,r,low,high,eq]
#print axioms slopes
end
end GalvinRuns
