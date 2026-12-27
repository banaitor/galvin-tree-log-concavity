import HeadSum

namespace GalvinRuns
variable {m t : ℕ} {G : SimpleGraph (Vertex m t)}

lemma head_squeeze {h T C M F e : ℝ} (hh : h = 1 ∨ h = 3/4)
    (mp : 0 ≤ M) (ep : 0 ≤ e)
    (lo : M*(1-275*e) ≤ F) (up : T ≤ M*(1+208*e))
    (keep : h*F ≤ C) (loss : (1-h)*F ≤ T-C) :
    h*M*(1-500*e) ≤ C ∧ C ≤ h*M*(1+500*e) := by
  have pos := mul_nonneg mp ep
  rcases hh with rfl|rfl <;> constructor <;> linarith only [pos,lo,up,keep,loss]

theorem head_estimate (ht : 128 ≤ t) (hm : Rounded m t)
    {h ρ : ℝ} (f : EdgeFactors m t G h ρ) : HeadEstimate G h := by
  intro i _ hi j hj
  have mb := (size_head ht hm).1
  have mp : 0 < m := by omega
  have tp : 0 < t := by omega
  have hp : 0 < h := by cases f <;> norm_num
  have hh : h = 1 ∨ h = 3/4 := by cases f <;> norm_num
  have bp := base_pos (Nat.mul_pos mp tp) hp i
  obtain ⟨keep,loss⟩ := floor_both i j f
  have p := head_squeeze hh (show 0 ≤ mass m t i j by unfold mass; positivity)
    (show 0 ≤ delta m t by unfold delta; positivity)
    (floor_lower ht hm hi hj) (head_tree_upper ht hm hi hj) keep loss
  have eq : h * mass m t i j = base (m*t) h i * (2^(i+j) * term (X m t) i j) := by
    unfold mass
    rw [layer_scale (show j ≤ m by omega)]
    unfold base
    ring
  rw [eq] at p
  unfold delta at p
  rw [← mul_div_assoc (500:ℝ) ((t:ℝ)^2) (m:ℝ)] at p
  rw [normalizedLayer,le_div_iff₀ bp,div_le_iff₀ bp]
  constructor
  · apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^(i+j) by positivity)
    exact le_trans (le_of_eq (by ring)) p.1
  · apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^(i+j) by positivity)
    exact le_trans p.2 (le_of_eq (by ring))

theorem all_local_counts (ht : 128 ≤ t) (hm : Rounded m t)
    (hg : family G) : LocalCounts m t G := by
  obtain ⟨h,ρ,f⟩ := factors_exist hg
  exact local_of_head hg ht hm f (head_estimate ht hm f)

theorem all_counting_bounds (ht : 128 ≤ t) (hm : Rounded m t)
    (hg : family G) : CountingBound m t G :=
  reduce_error ht hm (local_to_enum ht hm (all_local_counts ht hm hg))

/-- The window belongs to the whole family simultaneously. -/
theorem galvin_window {L : ℕ} (ht : 2^40 ≤ t) (hL : 16^L ≤ t) (hm : Rounded m t) :
    ∃ p, t < p ∧ p ≤ 4*t ∧
    ∀ G : SimpleGraph (Vertex m t), family G →
    ∀ i : ℕ, p ≤ i+L → i ≤ p+L → run G (m*t-i) :=
  paper_parameters ht hL hm (fun _ hg => all_counting_bounds (by omega) hm hg)

/-- Arbitrarily long blocks of strict failures, with no counting hypothesis. -/
theorem galvin_unbounded (L : ℕ) :
    ∃ m t k : ℕ, 0 < k ∧
    ∀ G : SimpleGraph (Vertex m t), family G →
    ∀ d : ℕ, d ≤ 2*L → run G (k+d) :=
  runs_of_head (fun _ _ ht hm _ _ _ _ f => head_estimate (by omega) hm f) L

/-- Statement directly in terms of independent-set cardinalities. -/
theorem galvin_consecutive (N : ℕ) :
    ∃ m t k : ℕ, 0 < k ∧
    ∀ G : SimpleGraph (Vertex m t), family G →
    ∀ d : ℕ, d < N →
      count G (k+d)^2 < count G (k+d-1) * count G (k+d+1) := by
  obtain ⟨m,t,k,hk,v⟩ := galvin_unbounded N
  exact ⟨m,t,k,hk,fun G hg d hd => v G hg d (by omega)⟩

#print axioms head_estimate
#print axioms all_local_counts
#print axioms galvin_window
#print axioms galvin_unbounded
#print axioms galvin_consecutive
end GalvinRuns
