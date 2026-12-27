import FamilyTail
import Mathlib.Data.Finset.Sum
namespace GalvinRuns
open Finset
open scoped Classical
variable {m t : ℕ}

lemma marked_sets {α : Type} [Fintype α] [DecidableEq α] (B : Finset α) (l : ℕ) :
    (∑ E ∈ powersetCard l (univ : Finset α), 2^(E ∩ B).card) ≤
    (Fintype.card α + B.card).choose l := by
  let S := powersetCard l (univ : Finset α)
  let A := S.sigma (fun E => (E ∩ B).powerset)
  let T := powersetCard l (univ.disjSum B : Finset (α ⊕ α))
  have eq : A.card = ∑ E ∈ S, 2^(E ∩ B).card := by simp [A,card_sigma]
  have te : T.card = (Fintype.card α + B.card).choose l := by
    simp [T,card_powersetCard,card_disjSum]
  rw [← te,← eq]
  let f := fun p : Σ _ : Finset α, Finset α => (p.1 \ p.2).disjSum p.2
  apply card_le_card_of_injOn f
  · rintro ⟨E,I⟩ h
    obtain ⟨e,z⟩ := mem_sigma.mp h
    have sub : I ⊆ E ∩ B := mem_powerset.mp z
    have u : I ⊆ E := fun _ h => (mem_inter.mp (sub h)).1
    have v : I ⊆ B := fun _ h => (mem_inter.mp (sub h)).2
    refine mem_powersetCard.mpr ⟨disjSum_mono (subset_univ _) v,?_⟩
    change ((E \ I).disjSum I).card = l
    rw [card_disjSum,card_sdiff_add_card_eq_card u]
    exact (mem_powersetCard.mp e).2
  · rintro ⟨E,I⟩ ha ⟨F,J⟩ hb h
    have a : I ⊆ E ∩ B := mem_powerset.mp (mem_sigma.mp ha).2
    have b : J ⊆ F ∩ B := mem_powerset.mp (mem_sigma.mp hb).2
    change (E \ I).disjSum I = (F \ J).disjSum J at h
    obtain ⟨h,rfl⟩ := disjSum_inj.mp h
    have u : E = F := by
      ext x
      by_cases hx : x ∈ I
      · exact iff_of_true (mem_inter.mp (a hx)).1 (mem_inter.mp (b hx)).1
      · have : x ∈ E \ I ↔ x ∈ F \ I := by rw [h]
        simpa [hx] using this
    subst F
    rfl

def blocked (K : Finset (Fin m)) (t : ℕ) := K ×ˢ (univ : Finset (Fin t))

lemma free_size (K : Finset (Fin m)) (E : Finset (Arm m t)) :
    (freeArms K E).card + E.card = (m-K.card)*t + (E ∩ blocked K t).card := by
  have eq : freeArms K E = (E ∪ blocked K t)ᶜ := by
    ext a
    simp [freeArms,blocked]
  have a := card_compl_add_card (E ∪ blocked K t)
  have b := card_union_add_card_inter E (blocked K t)
  have d : (blocked K t).card = K.card*t := by simp [blocked]
  have u : K.card ≤ m := (card_le_univ _).trans (by simp)
  have w := Nat.mul_le_mul_right t u
  rw [eq,Nat.sub_mul]
  simp only [Arm,Fintype.card_prod,Fintype.card_fin] at a
  omega

lemma weighted_upper (m t i j : ℕ) :
    (layer (tree m t) i j).card * 2^(i+j) ≤
      m.choose j * (m*t+j*t).choose (i+j) * 2^((m-j)*t) := by
  rw [tree_layer,sum_mul]
  let S := powersetCard j (univ : Finset (Fin m))
  calc
    _ ≤ ∑ _ ∈ S, (m*t+j*t).choose (i+j) * 2^((m-j)*t) := by
      apply sum_le_sum
      intro K hK
      have hk := (mem_powersetCard.mp hK).2
      have a := marked_sets (blocked K t) (i+j)
      have d : (blocked K t).card = j*t := by simp [blocked,hk]
      rw [d] at a
      simp only [Fintype.card_prod,Fintype.card_fin] at a
      apply le_trans _ (Nat.mul_le_mul_right (2^((m-j)*t)) a)
      rw [sum_mul,sum_mul]
      apply sum_le_sum
      intro E hE
      have v := free_size K E
      rw [hk,(mem_powersetCard.mp hE).2] at v
      rw [← pow_add,← pow_add,v,add_comm ((m-j)*t)]
    _ = _ := by simp [S,card_powersetCard,mul_assoc]

#print axioms weighted_upper
end GalvinRuns
