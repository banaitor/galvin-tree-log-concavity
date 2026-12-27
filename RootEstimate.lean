import RootLoss
namespace GalvinRuns
noncomputable section
variable {m t : ℕ} {G : SimpleGraph (Vertex m t)}

def RootEstimate (G : SimpleGraph (Vertex m t)) (h ρ : ℝ) : Prop :=
  ∀ i : ℕ, i ≤ 5*t →
    ρ * W ((m:ℝ)*t) i * (1-500*(t:ℝ)^2/m) ≤ normalizedRoot G h i ∧
    normalizedRoot G h i ≤ ρ * W ((m:ℝ)*t) i * (1+500*(t:ℝ)^2/m)

lemma qSmall (hm : 8 ≤ m) (ht : 0 < t) {i d : ℕ} (hi : i ≤ 5*t) (hd : d ≤ 2) :
    1 - (500*(t:ℝ)^2/m)/2 ≤ qRoot (m*t) d (i+1) ∧ qRoot (m*t) d (i+1) ≤ 1 := by
  have mp : 0 < m := by omega
  have big := Nat.mul_le_mul_right t hm
  obtain ⟨l,r⟩ := qBounds (Nat.mul_pos mp ht) (show d+(i+1) ≤ m*t by omega)
  refine ⟨le_trans (sub_le_sub_left ?_ _) l,r⟩
  have a : ((i+1:ℕ):ℝ) ≤ 6*t := by exact_mod_cast (show i+1 ≤ 6*t by omega)
  have b : (d:ℝ)+((i+1:ℕ):ℝ) ≤ 8*t := by exact_mod_cast (show d+(i+1) ≤ 8*t by omega)
  have u := mul_le_mul a b (by positivity) (by positivity)
  have tr : (1:ℝ) ≤ t := by exact_mod_cast ht
  rw [Nat.cast_mul]
  field_simp
  linarith only [u,mul_le_mul_of_nonneg_right tr (sq_nonneg (t:ℝ)),sq_nonneg (t:ℝ)]

lemma difference {a b p e : ℝ} (p1 : 1/2 ≤ p) (p2 : p ≤ 1)
    (he : 0 ≤ e) (ha : 1-e/2 ≤ a ∧ a ≤ 1) (hb : 1-e/2 ≤ b ∧ b ≤ 1) :
    p*(1-e) ≤ a - (1-p)*b ∧ a - (1-p)*b ≤ p*(1+e) := by
  have q : 0 ≤ 1-p := by linarith
  have u := mul_le_mul_of_nonneg_left hb.2 q
  have v := mul_le_mul_of_nonneg_left hb.1 q
  have w := mul_le_mul_of_nonneg_right p1 he
  constructor <;> linarith [ha.1,ha.2]

theorem root_estimate (hm : 8 ≤ m) (ht : 0 < t)
    {h ρ : ℝ} {d : ℕ} (hh : 0 < h) (hd : d ≤ 2)
    (p1 : 1/2 ≤ h*ρ) (p2 : h*ρ ≤ 1) (law : RootLaw G h ρ d) :
    RootEstimate G h ρ := by
  intro i hi
  have mp : 0 < m := by omega
  have big := Nat.mul_le_mul_right t hm
  have np := Nat.mul_pos mp ht
  have b := base_pos np (show (0:ℝ) < 1 by norm_num) i
  have w : 0 < W ((m:ℝ)*t) i := by unfold W; positivity
  have u := difference p1 p2 (by positivity : 0 ≤ 500*(t:ℝ)^2/m)
    (qSmall hm ht hi (show 0 ≤ 2 by decide)) (qSmall hm ht hi hd)
  have c := law i (by omega)
  rw [raw_eq (show 0+(i+1) ≤ m*t by omega),raw_eq (show d+(i+1) ≤ m*t by omega),
    Nat.cast_mul,pow_zero,div_one] at c
  have eq : ((rootSets G (m*t-i)).card : ℝ) =
      base (m*t) 1 i * W ((m:ℝ)*t) i *
        (qRoot (m*t) 0 (i+1) - (1-h*ρ)*qRoot (m*t) d (i+1)) := by
    rw [c,mul_assoc ((1-h*ρ)),mul_div_cancel₀ _ (by positivity : (2:ℝ)^d ≠ 0)]
    ring
  have sc : base (m*t) h i = h * base (m*t) 1 i := by unfold base; ring
  unfold normalizedRoot
  rw [le_div_iff₀ (base_pos np hh i),div_le_iff₀ (base_pos np hh i),eq,sc]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left u.1 (mul_pos b w).le]
  · linarith only [mul_le_mul_of_nonneg_left u.2 (mul_pos b w).le]

#print axioms root_estimate
end
end GalvinRuns
