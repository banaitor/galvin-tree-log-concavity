import LayerUpper
import LayerScale
namespace GalvinRuns
open Finset
open scoped Classical
variable {m t : ℕ} {G : SimpleGraph (Vertex m t)}

theorem raw_layer_model (hg : family G) (hm : 0 < m) (ht : 0 < t)
    {i j : ℕ} (hj : j ≤ m) :
    ((layer G i j).card : ℝ) ≤
      base (m*t) 1 i * (2^(i+j) * term (X m t) i j) := by
  rw [← layer_scale hj i]
  have h := (Nat.cast_le (α := ℝ)).mpr (layer_upper hg i j)
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_mul (choose_upper_real hm j)
    (choose_upper_real (Nat.mul_pos hm ht) (i+j)) (by positivity) (by positivity)

/-- Applies as soon as j ≥ i, including empty layers above m. -/
theorem family_tail (hg : family G) (hm : 0 < m) (ht : 0 < t)
    {h : ℝ} (hh : 3/4 ≤ h) {i j : ℕ} (hij : i ≤ j) :
    normalizedLayer G h i j ≤ 4/3 * term (4*X m t) 0 j := by
  have hp : 0 < h := by linarith
  have xp : 0 < X m t := by unfold X; positivity
  have tp := term_pos (show 0 < 4*X m t by positivity) 0 j
  by_cases hj : j ≤ m
  · have bp := base_pos (Nat.mul_pos hm ht) (show (0:ℝ) < 1 by norm_num) i
    have sc : base (m*t) h i = h * base (m*t) 1 i := by unfold base; ring
    rw [normalizedLayer,div_le_iff₀ (base_pos (Nat.mul_pos hm ht) hp i),sc]
    apply (raw_layer_model hg hm ht hj).trans
    apply (mul_le_mul_of_nonneg_left (tail_power xp hij) bp.le).trans
    linarith only [mul_le_mul_of_nonneg_right hh (mul_pos bp tp).le]
  · have z : layer G i j = ∅ := by
      apply eq_empty_of_forall_notMem
      intro c hc
      have a : c.kids.card ≤ m := (card_le_univ _).trans (by simp)
      exact hj ((mem_filter.mp hc).2.1 ▸ a)
    rw [normalizedLayer,z,card_empty,Nat.cast_zero,zero_div]
    positivity

theorem factors_tail (hg : family G) (hm : 0 < m) (ht : 0 < t)
    {h ρ : ℝ} (f : EdgeFactors m t G h ρ) :
    ∀ i : ℕ, t/2 ≤ i → i ≤ 5*t → ∀ j : ℕ, 8*t < j → j ≤ m →
      normalizedLayer G h i j ≤ 4/3*term (4*X m t) 0 j := by
  intro i _ hi j hj _
  exact family_tail hg hm ht (by cases f <;> norm_num) (by omega)

def HeadEstimate (G : SimpleGraph (Vertex m t)) (h : ℝ) : Prop :=
  ∀ i : ℕ, t/2 ≤ i → i ≤ 5*t → ∀ j ≤ 8*t,
    term (X m t) i j * (1-500*(t:ℝ)^2/m) ≤ normalizedLayer G h i j ∧
    normalizedLayer G h i j ≤ term (X m t) i j * (1+500*(t:ℝ)^2/m)

theorem local_of_head (hg : family G) (ht : 128 ≤ t) (hm : Rounded m t)
    {h ρ : ℝ} (f : EdgeFactors m t G h ρ) (head : HeadEstimate G h) :
    LocalCounts m t G := by
  have hp := rounded_large ht hm
  exact local_of_layers hg ht hm f head (factors_tail hg (by omega) (by omega) f)

theorem runs_of_head
    (head : ∀ m t : ℕ, 2^40 ≤ t → Rounded m t →
      ∀ G : SimpleGraph (Vertex m t), family G →
      ∀ h ρ, EdgeFactors m t G h ρ → HeadEstimate G h)
    (L : ℕ) :
    ∃ m t k : ℕ, 0 < k ∧
    ∀ G : SimpleGraph (Vertex m t), family G →
    ∀ d : ℕ, d ≤ 2*L → run G (k+d) := by
  refine from_local_counts ?_ L
  intro m t ht hm G hg
  obtain ⟨h,ρ,f⟩ := factors_exist hg
  exact local_of_head hg (by omega) hm f (head m t ht hm G hg h ρ f)

#print axioms family_tail
#print axioms factors_tail
#print axioms local_of_head
#print axioms runs_of_head
end GalvinRuns
