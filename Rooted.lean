import Orientations
namespace GalvinRuns
open Finset
open scoped Classical
noncomputable section
variable {m t : ℕ}

theorem insert_root (c : Config m t) :
    (tree m t).IsIndepSet (↑(insert none c.vertices : Finset (Vertex m t))) ↔
      c.kids = ∅ := by
  constructor
  · intro h
    apply eq_empty_of_forall_notMem
    intro i hi
    have ne : (child i : Vertex m t) ≠ none := by simp [child]
    have a : child i ∈ insert none c.vertices := mem_insert_of_mem ((c.memKid i).mpr hi)
    exact ((tree m t).isIndepSet_iff.mp h) a (mem_insert_self _ _) ne ⟨ne,Or.inl rfl⟩
  · intro h
    have safe : ∀ a ∈ c.vertices, ¬ (tree m t).Adj a none := by
      rintro (_|⟨i,_|⟨j,_|_⟩⟩) ha adj
      · exact c.noRoot ha
      · have := (c.memKid i).mp ha
        simp [h] at this
      · simp [tree,SimpleGraph.fromRel_adj,parent] at adj
      · simp [tree,SimpleGraph.fromRel_adj,parent] at adj
    rw [SimpleGraph.isIndepSet_iff]
    intro a ha b hb ne adj
    rcases mem_insert.mp ha with rfl|a'
    · rcases mem_insert.mp hb with rfl|b'
      · exact ne rfl
      · exact safe b b' adj.symm
    · rcases mem_insert.mp hb with rfl|b'
      · exact safe a a' adj
      · exact ((tree m t).isIndepSet_iff.mp c.independent) a' b' ne adj

theorem tree_root_card {i : ℕ} (hi : i ≤ m*t) :
    (rootSets (tree m t) (m*t-i)).card =
    (m*t).choose (i+1) * 2^(m*t-(i+1)) := by
  let A := univ.filter (fun c : Config m t => c.kids = ∅ ∧ c.vacant.card = i+1)
  have eq : A.card = (rootSets (tree m t) (m*t-i)).card := by
    apply card_bij (fun c _ => insert none c.vertices)
    · intro c hc
      obtain ⟨k,e⟩ := (mem_filter.mp hc).2
      have u := c.size
      rw [k,card_empty] at u
      rw [rootSets,mem_filter,SimpleGraph.mem_indepSetFinset_iff]
      exact ⟨⟨(insert_root c).mpr k,by rw [card_insert_of_notMem c.noRoot]; omega⟩,
        mem_insert_self _ _⟩
    · intro a _ b _ hab
      apply config_inj
      simpa [a.noRoot,b.noRoot] using congrArg (fun s : Finset (Vertex m t) => s.erase none) hab
    · intro s hs
      rw [rootSets,mem_filter,SimpleGraph.mem_indepSetFinset_iff] at hs
      have h : (tree m t).IsIndepSet (↑(s.erase none)) := by
        rw [SimpleGraph.isIndepSet_iff]
        intro a ha b hb ne
        exact ((tree m t).isIndepSet_iff.mp hs.1.isIndepSet)
          (mem_of_mem_erase ha) (mem_of_mem_erase hb) ne
      let c := encode _ h
      have ed : c.vertices = s.erase none := decode_encode _ h (notMem_erase _ _)
      have recov : insert none c.vertices = s := by rw [ed,insert_erase hs.2]
      have k := (insert_root c).mp (by rw [recov]; exact hs.1.isIndepSet)
      have u := c.size
      rw [k,card_empty] at u
      have v := congrArg Finset.card recov
      rw [card_insert_of_notMem c.noRoot,hs.1.card_eq] at v
      exact ⟨c,mem_filter.mpr ⟨mem_univ _,k,by omega⟩,recov⟩
  rw [← eq]
  have maps : A.toSet.MapsTo Config.vacant (powersetCard (i+1) (univ : Finset (Arm m t))) :=
    fun _ h => mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp h).2.2⟩
  rw [card_eq_sum_card_fiberwise maps]
  have u (E : Finset (Arm m t)) (h : E ∈ powersetCard (i+1) univ) :
      (A.filter (fun c => c.vacant = E)).card = 2^(m*t-(i+1)) := by
    have e := (mem_powersetCard.mp h).2
    have f : freeArms ∅ E = Eᶜ := by ext a; simp [freeArms]
    have g := orientation_count ∅ E
    rw [f,card_compl,e] at g
    simp only [Arm,Fintype.card_prod,Fintype.card_fin] at g
    rw [← g]
    congr 1
    ext c
    by_cases hc : c.vacant = E <;> simp [A,hc,e]
  rw [sum_congr rfl u,sum_const,smul_eq_mul,card_powersetCard]
  simp [Arm]

#print axioms tree_root_card
end
end GalvinRuns
