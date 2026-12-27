import HeadWeight
namespace GalvinRuns
noncomputable section

def mass (m t i j : ℕ) : ℝ :=
  ((m:ℝ)^j / j.factorial) * ((↑(m*t:ℕ):ℝ)^(i+j) / (i+j).factorial) * 2^((m-j)*t)

def delta (m t : ℕ) : ℝ := (t:ℝ)^2/m

def floorMass (m t i j : ℕ) : ℝ :=
  ((m-2).choose j : ℝ) * ((m*t-2).choose (i+j) : ℝ) * 2^((m-j)*t)

lemma linear_pow {x : ℝ} (hx : 0 ≤ x) (l : ℕ) (hl : (l:ℝ)*x ≤ 1/2) :
    (1+x)^l ≤ 1+2*l*x := by
  induction l with
  | zero => simp
  | succ l ih =>
    push_cast at hl ⊢
    have a : (l:ℝ)*x ≤ 1/2 := by linarith
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_right (ih a) (show 0 ≤ 1+x by positivity),
      mul_le_mul_of_nonneg_right a hx]

lemma size_head {m t : ℕ} (ht : 128 ≤ t) (hm : Rounded m t) :
    15*t ≤ m ∧ 104*delta m t ≤ 1/2 := by
  have tr : (128:ℝ) ≤ t := by exact_mod_cast ht
  have tp : (0:ℝ) < t := by linarith
  have lo : 2*(t:ℝ)*2^t ≤ (m:ℝ)^2 := by exact_mod_cast hm.1
  have e := exp_bound ht
  have u : 1000*(t:ℝ)^4 ≤ m := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [e,lo,mul_le_mul_of_nonneg_right
      (show (1:ℝ) ≤ 2*t by linarith) (show (0:ℝ) ≤ 2^t by positivity)]
  have mp : (0:ℝ) < m := lt_of_lt_of_le (by positivity) u
  have b := pow_le_pow_right₀ (show (1:ℝ) ≤ t by linarith) (show 2 ≤ 4 by decide)
  constructor
  · have c : 15*(t:ℝ) ≤ m := by nlinarith
    exact_mod_cast c
  · unfold delta
    field_simp
    linarith only [u,b,sq_nonneg (t:ℝ)]

lemma head_tree_upper {m t i j : ℕ} (ht : 128 ≤ t) (hm : Rounded m t)
    (hi : i ≤ 5*t) (hj : j ≤ 8*t) :
    ((layer (tree m t) i j).card : ℝ) * 2^(i+j) ≤ mass m t i j * (1+208*delta m t) := by
  obtain ⟨mb,small⟩ := size_head ht hm
  have mp : 0 < m := by omega
  have tp : 0 < t := by omega
  have n : 0 < m*t+j*t := by positivity
  have r : ((↑(i+j:ℕ):ℝ))*((j:ℝ)/m) ≤ 104*delta m t := by
    have a : (↑(i+j:ℕ):ℝ) ≤ 13*t := by exact_mod_cast (show i+j ≤ 13*t by omega)
    have b : (j:ℝ) ≤ 8*t := by exact_mod_cast hj
    have u := mul_le_mul a b (by positivity) (by positivity)
    unfold delta
    rw [← mul_div_assoc,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [u]) (by positivity)
  have p := linear_pow (by positivity : 0 ≤ (j:ℝ)/m) (i+j) (r.trans small)
  have b : (1+(j:ℝ)/m)^(i+j) ≤ 1+208*delta m t := by linarith only [p,r]
  have w : ((layer (tree m t) i j).card : ℝ) * 2^(i+j) ≤
      (m.choose j : ℝ) * ((m*t+j*t).choose (i+j) : ℝ) * 2^((m-j)*t) := by
    exact_mod_cast weighted_upper m t i j
  apply w.trans
  calc
    _ ≤ ((m:ℝ)^j / j.factorial) * ((↑(m*t+j*t:ℕ):ℝ)^(i+j) / (i+j).factorial) *
        2^((m-j)*t) := mul_le_mul_of_nonneg_right
          (mul_le_mul (choose_upper_real mp j) (choose_upper_real n _) (by positivity)
            (by positivity)) (by positivity)
    _ = mass m t i j * (1+(j:ℝ)/m)^(i+j) := by
      have e : (↑(m*t+j*t:ℕ):ℝ) = (↑(m*t:ℕ):ℝ)*(1+(j:ℝ)/m) := by
        push_cast
        field_simp
      rw [e,mul_pow]
      unfold mass
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left b (by unfold mass; positivity)

#print axioms head_tree_upper


lemma q_lower_head {m n t r : ℕ} (hm : 15*t ≤ m) (ht : 128 ≤ t)
    (mn : m ≤ n) (hr : r ≤ 13*t) :
    1-195*delta m t ≤ qRoot n 2 r ∧ qRoot n 2 r ≤ 1 := by
  have mp : 0 < m := by omega
  have np : 0 < n := by omega
  obtain ⟨l,u⟩ := qBounds np (show 2+r ≤ n by omega)
  refine ⟨le_trans (sub_le_sub_left ?_ _) l,u⟩
  have a : (r:ℝ) ≤ 13*t := by exact_mod_cast hr
  have b : ((2:ℕ):ℝ)+r ≤ 15*t := by exact_mod_cast (show 2+r ≤ 15*t by omega)
  have c := mul_le_mul a b (by positivity) (by positivity)
  unfold delta
  rw [← mul_div_assoc]
  apply le_trans _ (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (show (m:ℝ) ≤ n by exact_mod_cast mn))
  exact div_le_div_of_nonneg_right (by linarith only [c]) (by positivity)

lemma q_lower_kids {m t j : ℕ} (hm : 15*t ≤ m) (ht : 128 ≤ t)
    (hj : j ≤ 8*t) : 1-80*delta m t ≤ qRoot m 2 j ∧ qRoot m 2 j ≤ 1 := by
  have mp : 0 < m := by omega
  obtain ⟨l,u⟩ := qBounds mp (show 2+j ≤ m by omega)
  refine ⟨le_trans (sub_le_sub_left ?_ _) l,u⟩
  have a : (j:ℝ) ≤ 8*t := by exact_mod_cast hj
  have b : ((2:ℕ):ℝ)+j ≤ 10*t := by exact_mod_cast (show 2+j ≤ 10*t by omega)
  have c := mul_le_mul a b (by positivity) (by positivity)
  unfold delta
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith only [c]) (by positivity)

lemma floor_lower {m t i j : ℕ} (ht : 128 ≤ t) (hm : Rounded m t)
    (hi : i ≤ 5*t) (hj : j ≤ 8*t) :
    mass m t i j * (1-275*delta m t) ≤ floorMass m t i j := by
  have mb := (size_head ht hm).1
  have mp : 0 < m := by omega
  have tp : 0 < t := by omega
  have mn : m ≤ m*t := by simpa using Nat.mul_le_mul_left m (show 1 ≤ t by omega)
  obtain ⟨a,b⟩ := q_lower_kids mb ht hj
  obtain ⟨c,d⟩ := q_lower_head mb ht mn (show i+j ≤ 13*t by omega)
  have v : 1-275*delta m t ≤ qRoot m 2 j * qRoot (m*t) 2 (i+j) := by
    linarith only [a,c,mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr d)]
  apply (mul_le_mul_of_nonneg_left v (show 0 ≤ mass m t i j by unfold mass; positivity)).trans
  apply le_of_eq
  unfold mass qRoot floorMass
  have := Nat.factorial_pos j
  have := Nat.factorial_pos (i+j)
  field_simp

#print axioms floor_lower
end
end GalvinRuns
