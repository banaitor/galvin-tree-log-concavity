import RootFamily
namespace GalvinRuns
open Finset
open scoped Classical
variable {m t : ℕ} {G : SimpleGraph (Vertex m t)}

/-- Even if one ignores all vacancies, only arms below omitted children
can have two possible orientations. -/
lemma freeArms_upper (K : Finset (Fin m)) (E : Finset (Arm m t)) :
    (freeArms K E).card ≤ (m-K.card)*t := by
  have sub : freeArms K E ⊆ Kᶜ ×ˢ (univ : Finset (Fin t)) := by
    intro a ha
    exact mem_product.mpr ⟨mem_compl.mpr (mem_filter.mp ha).2.2,mem_univ _⟩
  simpa [card_product,card_compl] using card_le_card sub

theorem layer_subset_tree (hg : family G) (i j : ℕ) :
    layer G i j ⊆ layer (tree m t) i j := by
  intro c hc
  obtain ⟨hk,he,hs⟩ := (mem_filter.mp hc).2
  exact mem_filter.mpr ⟨mem_univ _,hk,he,subtree hg hs⟩

theorem layer_upper (hg : family G) (i j : ℕ) :
    (layer G i j).card ≤ m.choose j * (m*t).choose (i+j) * 2^((m-j)*t) := by
  apply (card_le_card (layer_subset_tree hg i j)).trans
  rw [tree_layer]
  let K := powersetCard j (univ : Finset (Fin m))
  let E := powersetCard (i+j) (univ : Finset (Arm m t))
  calc
    _ ≤ ∑ _k ∈ K, ∑ _e ∈ E, (2:ℕ)^((m-j)*t) := by
      apply sum_le_sum
      intro k hk
      apply sum_le_sum
      intro e _
      have h := freeArms_upper k e
      rw [(mem_powersetCard.mp hk).2] at h
      exact Nat.pow_le_pow_right (by decide) h
    _ = _ := by
      simp [K,E,sum_const,smul_eq_mul,card_powersetCard,Arm,mul_assoc]

#print axioms layer_upper
end GalvinRuns
