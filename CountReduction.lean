import Partition
import GalvinRuns

namespace GalvinRuns
open Finset
open scoped Classical
noncomputable section
variable {m t : ℕ} (G : SimpleGraph (Vertex m t))

def normalizedLayer (h : ℝ) (i j : ℕ) : ℝ :=
  (layer G i j).card / base (m*t) h i

def normalizedRoot (h : ℝ) (i : ℕ) : ℝ :=
  (rootSets G (m*t-i)).card / base (m*t) h i

theorem normalized_partition (hg : family G) (hp : 0 < m*t)
    {h : ℝ} (hh : 0 < h) {i : ℕ} (hi : i ≤ m*t) :
    (count G (m*t-i) : ℝ) = base (m*t) h i *
      ((∑ j ∈ range (8*t+1+m), normalizedLayer G h i j) + normalizedRoot G h i) := by
  have eq := partition_count hg hi (show m < 8*t+1+m by omega)
  rw [eq]
  push_cast
  unfold normalizedLayer normalizedRoot
  rw [mul_add,mul_sum]
  simp only [mul_div_cancel₀ _ (base_pos hp hh i).ne']

/-- Only inequalities for the actual finite cardinalities remain. -/
theorem local_of_bounds (hg : family G) (ht : 0 < t) (hm : 5 ≤ m)
    (h ρ : ℝ) (hh : 0 < h) (hr : ρ = 1/2 ∨ ρ = 1)
    (head : ∀ i : ℕ, t/2 ≤ i → i ≤ 5*t → ∀ j ≤ 8*t,
      term (X m t) i j * (1-500*(t:ℝ)^2/m) ≤ normalizedLayer G h i j ∧
      normalizedLayer G h i j ≤ term (X m t) i j * (1+500*(t:ℝ)^2/m))
    (tail : ∀ i : ℕ, t/2 ≤ i → i ≤ 5*t → ∀ j : ℕ, 8*t < j → j ≤ m →
      normalizedLayer G h i j ≤ 4/3*term (4*X m t) 0 j)
    (root : ∀ i : ℕ, t/2 ≤ i → i ≤ 5*t →
      ρ * W ((m:ℝ)*t) i * (1-500*(t:ℝ)^2/m) ≤ normalizedRoot G h i ∧
      normalizedRoot G h i ≤ ρ * W ((m:ℝ)*t) i * (1+500*(t:ℝ)^2/m)) :
    LocalCounts m t G := by
  have hp := Nat.mul_pos (show 0 < m by omega) ht
  refine ⟨h,ρ,hh,hr,?_⟩
  intro i l r
  have hi := r.trans (Nat.mul_le_mul_right t hm)
  have bp := base_pos hp hh i
  refine ⟨normalizedLayer G h i,normalizedRoot G h i,m,normalized_partition G hg hp hh hi,
    fun j => ?_,head i l r,?_,root i l r⟩
  · unfold normalizedLayer
    positivity
  · intro j _
    rw [show 8*t+j+1 = 8*t+1+j by omega]
    by_cases hj : 8*t+1+j ≤ m
    · exact tail i l r _ (by omega) hj
    have z : layer G i (8*t+1+j) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro c hc
      have a : c.kids.card ≤ m := (card_le_univ _).trans (by simp)
      exact hj ((mem_filter.mp hc).2.1 ▸ a)
    have mp : 0 < m := by omega
    have xp : 0 < X m t := by unfold X; positivity
    rw [normalizedLayer,z,card_empty,Nat.cast_zero,zero_div]
    exact mul_nonneg (by norm_num) (term_pos (by positivity) _ _).le

#print axioms local_of_bounds
end
end GalvinRuns
