import Partition
namespace GalvinRuns
open Finset
open scoped Classical
noncomputable section
variable {m t : ℕ}

def freeArms (K : Finset (Fin m)) (E : Finset (Arm m t)) :=
  univ.filter (fun a : Arm m t => a ∉ E ∧ a.1 ∉ K)

theorem orientation_count (K : Finset (Fin m)) (E : Finset (Arm m t)) :
    (univ.filter (fun c : Config m t => c.kids = K ∧ c.vacant = E)).card =
    2 ^ (freeArms K E).card := by
  rw [← card_powerset]
  apply card_bij (fun c _ => c.inner)
  · intro c hc
    obtain ⟨rfl,rfl⟩ := (mem_filter.mp hc).2
    exact mem_powerset.mpr (fun a ha => mem_filter.mpr ⟨mem_univ _,c.free a ha⟩)
  · intro a ha b hb eq
    obtain ⟨ka,ea⟩ := (mem_filter.mp ha).2
    obtain ⟨kb,eb⟩ := (mem_filter.mp hb).2
    exact Config.ext (ka.trans kb.symm) (ea.trans eb.symm) eq
  · intro I hI
    let c : Config m t := ⟨K,E,I,fun a ha => (mem_filter.mp (mem_powerset.mp hI ha)).2⟩
    exact ⟨c,mem_filter.mpr ⟨mem_univ _,rfl,rfl⟩,rfl⟩

/-- Exact double sum before adding the edge. -/
theorem tree_layer (m t i j : ℕ) :
    (layer (tree m t) i j).card =
      ∑ K ∈ powersetCard j (univ : Finset (Fin m)),
      ∑ E ∈ powersetCard (i+j) (univ : Finset (Arm m t)), 2 ^ (freeArms K E).card := by
  have maps : (layer (tree m t) i j).toSet.MapsTo Config.kids
      (powersetCard j (univ : Finset (Fin m))) := by
    intro c hc
    exact mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp hc).2.1⟩
  rw [card_eq_sum_card_fiberwise maps]
  apply sum_congr rfl
  intro K hK
  have sub : ((layer (tree m t) i j).filter (fun c => c.kids = K)).toSet.MapsTo
      Config.vacant (powersetCard (i+j) (univ : Finset (Arm m t))) := by
    intro c hc
    exact mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp (mem_filter.mp hc).1).2.2.1⟩
  rw [card_eq_sum_card_fiberwise sub]
  apply sum_congr rfl
  intro E hE
  rw [← orientation_count K E]
  congr 1
  ext c
  simp only [layer,mem_filter,mem_univ,true_and]
  constructor
  · exact fun h => ⟨h.1.2,h.2⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨⟨⟨(mem_powersetCard.mp hK).2,(mem_powersetCard.mp hE).2,c.independent⟩,rfl⟩,rfl⟩

#print axioms tree_layer
end
end GalvinRuns
