import Rooted
import Closures
namespace GalvinRuns
open Finset
open scoped Classical
noncomputable section
variable {m t : ℕ}

def pinned (D : Finset (Arm m t)) (b : Arm m t → Bool) (s : Finset (Vertex m t)) :=
  ∀ a ∈ D, tip a (b a) ∈ s

lemma pin_iff (D : Finset (Arm m t)) (b : Arm m t → Bool) (c : Config m t) :
    pinned D b (insert none c.vertices) ↔
    c.vacant ⊆ Dᶜ ∧ ∀ a ∈ D, (a ∈ c.inner ↔ b a = false) := by
  have p (a : Arm m t) : tip a (b a) ∈ insert none c.vertices ↔
      a ∉ c.vacant ∧ (a ∈ c.inner ↔ b a = false) := by
    have ne : tip a (b a) ≠ none := by simp [tip]
    rw [mem_insert,or_iff_right ne,Config.memTip]
    cases b a <;> by_cases h : a ∈ c.inner <;> simp [h]
  exact ⟨fun h => ⟨fun a ha => mem_compl.mpr (fun z => ((p a).mp (h a z)).1 ha),
    fun a ha => ((p a).mp (h a ha)).2⟩,
    fun ⟨s,h⟩ a ha => (p a).mpr ⟨fun e => mem_compl.mp (s e) ha,h a ha⟩⟩

theorem pinned_card {i : ℕ} (hi : i ≤ m*t) (D : Finset (Arm m t)) (b : Arm m t → Bool) :
    ((rootSets (tree m t) (m*t-i)).filter (pinned D b)).card =
    (m*t-D.card).choose (i+1) * 2^(m*t-D.card-(i+1)) := by
  let A := univ.filter (fun c : Config m t => c.kids = ∅ ∧ c.vacant.card = i+1 ∧
    pinned D b (insert none c.vertices))
  have eq : A.card = ((rootSets (tree m t) (m*t-i)).filter (pinned D b)).card := by
    apply card_bij (fun c _ => insert none c.vertices)
    · intro c hc
      obtain ⟨k,e,p⟩ := (mem_filter.mp hc).2
      have u := c.size
      rw [k,card_empty] at u
      refine mem_filter.mpr ⟨?_,p⟩
      rw [rootSets,mem_filter,SimpleGraph.mem_indepSetFinset_iff]
      exact ⟨⟨(insert_root c).mpr k,by rw [card_insert_of_notMem c.noRoot]; omega⟩,
        mem_insert_self _ _⟩
    · intro a _ b _ hab
      apply config_inj
      simpa [a.noRoot,b.noRoot] using congrArg (fun s : Finset (Vertex m t) => s.erase none) hab
    · intro s hsp
      obtain ⟨hs,p⟩ := mem_filter.mp hsp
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
      exact ⟨c,mem_filter.mpr ⟨mem_univ _,k,by omega,by rw [recov]; exact p⟩,recov⟩
  rw [← eq]
  have maps : A.toSet.MapsTo Config.vacant (powersetCard (i+1) Dᶜ) := by
    intro c hc
    obtain ⟨_,e,p⟩ := (mem_filter.mp hc).2
    exact mem_powersetCard.mpr ⟨((pin_iff D b c).mp p).1,e⟩
  rw [card_eq_sum_card_fiberwise maps]
  have u (E : Finset (Arm m t)) (h : E ∈ powersetCard (i+1) Dᶜ) :
      (A.filter (fun c => c.vacant = E)).card = 2^(m*t-D.card-(i+1)) := by
    obtain ⟨sub,e⟩ := mem_powersetCard.mp h
    have sz : (Dᶜ \ E).card = m*t-D.card-(i+1) := by
      rw [card_sdiff_of_subset sub,card_compl,e]
      simp [Arm]
    rw [← sz,← card_powerset]
    apply card_bij (fun c _ => c.inner \ D)
    · intro c hc
      obtain ⟨_,rfl⟩ := mem_filter.mp hc
      apply mem_powerset.mpr
      intro a ha
      obtain ⟨h1,h2⟩ := mem_sdiff.mp ha
      exact mem_sdiff.mpr ⟨mem_compl.mpr h2,(c.free a h1).1⟩
    · intro c hc d hd eq
      obtain ⟨C,ce⟩ := mem_filter.mp hc
      obtain ⟨B,de⟩ := mem_filter.mp hd
      obtain ⟨ck,_,cp⟩ := (mem_filter.mp C).2
      obtain ⟨dk,_,dp⟩ := (mem_filter.mp B).2
      apply Config.ext (ck.trans dk.symm) (ce.trans de.symm)
      ext a
      by_cases ha : a ∈ D
      · exact (((pin_iff D b c).mp cp).2 a ha).trans (((pin_iff D b d).mp dp).2 a ha).symm
      · have v : a ∈ c.inner \ D ↔ a ∈ d.inner \ D := by rw [eq]
        simpa [ha] using v
    · intro I hI
      have s := mem_powerset.mp hI
      let J := I ∪ D.filter (fun a => b a = false)
      have good : ∀ a ∈ J, a ∉ E ∧ a.1 ∉ (∅ : Finset (Fin m)) := by
        intro a ha
        refine ⟨?_,notMem_empty _⟩
        rcases mem_union.mp ha with l|r
        · exact (mem_sdiff.mp (s l)).2
        · exact fun he => mem_compl.mp (sub he) (mem_filter.mp r).1
      let c : Config m t := ⟨∅,E,J,good⟩
      have off (a : Arm m t) (ha : a ∈ D) : a ∉ I :=
        fun z => mem_compl.mp (mem_sdiff.mp (s z)).1 ha
      refine ⟨c,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,rfl,e,?_⟩,rfl⟩,?_⟩
      · apply (pin_iff D b c).mpr
        exact ⟨sub,fun a ha => by simp [c,J,ha,off a ha]⟩
      · ext a
        by_cases ha : a ∈ D
        · simp [c,J,ha,off a ha]
        · simp [c,J,ha]
  rw [sum_congr rfl u,sum_const,smul_eq_mul,card_powersetCard,card_compl]
  simp [Arm]

#print axioms pinned_card
end
end GalvinRuns
