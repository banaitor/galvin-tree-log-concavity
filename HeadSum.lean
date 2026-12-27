import HeadNumeric
import HeadFiber
namespace GalvinRuns
open Finset
open scoped Classical
noncomputable section
variable {m t : ℕ} {G : SimpleGraph (Vertex m t)}

lemma restrict_sum {α : Type} [Fintype α] [DecidableEq α] (A : Finset α)
    (a : A.card ≤ 2) (j : ℕ) (g : Finset α → ℝ) (c : ℝ) (cp : 0 ≤ c)
    (gp : ∀ s, 0 ≤ g s) (lo : ∀ s ⊆ Aᶜ, s.card = j → c ≤ g s) :
    (((Fintype.card α - 2).choose j : ℕ) : ℝ) * c ≤
      ∑ s ∈ powersetCard j (univ : Finset α), g s := by
  have sub : powersetCard j Aᶜ ⊆ powersetCard j (univ : Finset α) :=
    fun s hs => mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hs).2⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun s _ _ => gp s))
  calc
    _ ≤ ∑ _s ∈ powersetCard j Aᶜ, c := by
      rw [sum_const,nsmul_eq_mul,card_powersetCard,card_compl]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.choose_le_choose j (show Fintype.card α - 2 ≤ Fintype.card α - A.card by omega)) cp
    _ ≤ _ := sum_le_sum (fun s hs => lo s (mem_powersetCard.mp hs).1 (mem_powersetCard.mp hs).2)

lemma floor_sum (i j : ℕ) (A : Finset (Fin m)) (D : Finset (Arm m t))
    (a : A.card ≤ 2) (d : D.card ≤ 2)
    (g : Finset (Fin m) → Finset (Arm m t) → ℝ) (p : ℝ) (hp : 0 ≤ p)
    (gp : ∀ K E, 0 ≤ g K E)
    (good : ∀ K ⊆ Aᶜ, ∀ E ⊆ Dᶜ, g K E = p * (fiber K E).card) :
    p * floorMass m t i j ≤
      (∑ K ∈ powersetCard j (univ : Finset (Fin m)),
       ∑ E ∈ powersetCard (i+j) (univ : Finset (Arm m t)), g K E) * 2^(i+j) := by
  let c := p * 2^((m-j)*t)
  have cp : 0 ≤ c := by unfold c; positivity
  let B := (((m*t-2).choose (i+j) : ℕ) : ℝ) * c
  have eq : p * floorMass m t i j =
      (((Fintype.card (Fin m)-2).choose j : ℕ) : ℝ) * B := by
    unfold B c floorMass
    rw [Fintype.card_fin]
    ring
  rw [eq,sum_mul]
  apply restrict_sum A a j _ B (by unfold B; positivity)
  · intro K
    exact mul_nonneg (sum_nonneg fun E _ => gp K E) (by positivity)
  intro K hk kj
  rw [sum_mul]
  have z : Fintype.card (Arm m t) = m*t := by simp [Arm]
  have b : B = (((Fintype.card (Arm m t)-2).choose (i+j) : ℕ) : ℝ) * c := by rw [z]
  rw [b]
  apply restrict_sum D d (i+j) _ c cp
  · intro E
    exact mul_nonneg (gp K E) (by positivity)
  intro E he ej
  rw [good K hk E he,fiber_size,Nat.cast_pow,Nat.cast_ofNat,mul_assoc,← pow_add]
  have v := free_size K E
  rw [kj,ej] at v
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hp

lemma kept_tree (K : Finset (Fin m)) (E : Finset (Arm m t)) :
    kept (tree m t) K E = fiber K E := by
  ext c
  simp [kept,c.independent]

lemma floor_both (i j : ℕ) {h ρ : ℝ} (f : EdgeFactors m t G h ρ) :
    h * floorMass m t i j ≤ ((layer G i j).card : ℝ)*2^(i+j) ∧
    (1-h) * floorMass m t i j ≤
      ((layer (tree m t) i j).card : ℝ)*2^(i+j) - ((layer G i j).card : ℝ)*2^(i+j) := by
  obtain ⟨A,D,a,d,good⟩ := good_fibers f
  have hp : 0 ≤ h := by cases f <;> norm_num
  have np : 0 ≤ 1-h := by cases f <;> norm_num
  rw [kept_sum G,kept_sum (tree m t),← sub_mul]
  constructor
  · exact floor_sum i j A D a d (fun K E => ((kept G K E).card : ℝ)) h hp
      (fun _ _ => by positivity) good
  · have u := floor_sum i j A D a d
      (fun K E => ((fiber K E).card : ℝ) - (kept G K E).card) (1-h) np
      (fun K E => sub_nonneg.mpr (by exact_mod_cast
        (show (kept G K E).card ≤ (fiber K E).card from card_filter_le _ _)))
      (fun K hk E he => by dsimp only; rw [good K hk E he]; ring)
    simpa only [kept_tree,sum_sub_distrib] using u

#print axioms floor_both
end
end GalvinRuns
