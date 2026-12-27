import FamilyTail
namespace GalvinRuns
open Finset
open scoped Classical
noncomputable section
variable {m t : ℕ}

def fiber (K : Finset (Fin m)) (E : Finset (Arm m t)) :=
  univ.filter (fun c : Config m t => c.kids = K ∧ c.vacant = E)

def kept (G : SimpleGraph (Vertex m t)) (K : Finset (Fin m)) (E : Finset (Arm m t)) :=
  (fiber K E).filter fun c => G.IsIndepSet c.vertices

lemma fiber_size (K : Finset (Fin m)) (E : Finset (Arm m t)) :
    (fiber K E).card = 2^(freeArms K E).card := orientation_count K E

lemma fixed_fiber (K : Finset (Fin m)) (E D : Finset (Arm m t)) (b : Arm m t → Bool)
    (sub : D ⊆ freeArms K E) :
    ((fiber K E).filter (fun c => pinned D b (insert none c.vertices))).card =
    2^((freeArms K E).card-D.card) := by
  rw [← card_sdiff_of_subset sub,← card_powerset]
  apply card_bij (fun c _ => c.inner \ D)
  · intro c hc
    obtain ⟨cf,_⟩ := mem_filter.mp hc
    obtain ⟨rfl,rfl⟩ := (mem_filter.mp cf).2
    apply mem_powerset.mpr
    intro a ha
    obtain ⟨h1,h2⟩ := mem_sdiff.mp ha
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,c.free a h1⟩,h2⟩
  · intro c hc d hd eq
    obtain ⟨C,cp⟩ := mem_filter.mp hc
    obtain ⟨B,dp⟩ := mem_filter.mp hd
    obtain ⟨ck,ce⟩ := (mem_filter.mp C).2
    obtain ⟨dk,de⟩ := (mem_filter.mp B).2
    apply Config.ext (ck.trans dk.symm) (ce.trans de.symm)
    ext a
    by_cases ha : a ∈ D
    · exact (((pin_iff D b c).mp cp).2 a ha).trans (((pin_iff D b d).mp dp).2 a ha).symm
    · have v : a ∈ c.inner \ D ↔ a ∈ d.inner \ D := by rw [eq]
      simpa [ha] using v
  · intro I hI
    have s := mem_powerset.mp hI
    let J := I ∪ D.filter (fun a => b a = false)
    have good : ∀ a ∈ J, a ∉ E ∧ a.1 ∉ K := by
      intro a ha
      rcases mem_union.mp ha with l|r
      · exact (mem_filter.mp (mem_sdiff.mp (s l)).1).2
      · exact (mem_filter.mp (sub (mem_filter.mp r).1)).2
    let c : Config m t := ⟨K,E,J,good⟩
    have off (a : Arm m t) (ha : a ∈ D) : a ∉ I :=
      fun z => (mem_sdiff.mp (s z)).2 ha
    refine ⟨c,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,rfl,rfl⟩,?_⟩,?_⟩
    · apply (pin_iff D b c).mpr
      exact ⟨fun a he => mem_compl.mpr (fun z => (mem_filter.mp (sub z)).2.1 he),
        fun a ha => by simp [c,J,ha,off a ha]⟩
    · ext a
      by_cases ha : a ∈ D
      · simp [c,J,ha,off a ha]
      · simp [c,J,ha]

lemma pair_kept (K : Finset (Fin m)) (E : Finset (Arm m t))
    (a z : Arm m t) (x y : Bool) (az : a ≠ z) (ne : tip a x ≠ tip z y)
    (sub : ({a,z} : Finset _) ⊆ freeArms K E) :
    ((kept (closed m t (tip a x) (tip z y)) K E).card : ℝ) =
      3/4 * (fiber K E).card := by
  let D : Finset (Arm m t) := {a,z}
  let b := fun w : Arm m t => if w = a then x else y
  let p := fun c : Config m t => pinned D b (insert none c.vertices)
  have eq : kept (closed m t (tip a x) (tip z y)) K E =
      (fiber K E).filter (fun c => ¬ p c) := by
    ext c
    have u : tip a x ≠ none := by simp [tip]
    have v : tip z y ≠ none := by simp [tip]
    simp only [kept,mem_filter,closure_iff ne,c.independent,true_and]
    simp [p,pinned,D,b,Ne.symm az,u,v]
  have k := filter_card_add_filter_neg_card_eq_card (s := fiber K E) p
  have fixed : ((fiber K E).filter p).card = 2^((freeArms K E).card-D.card) :=
    fixed_fiber K E D b sub
  have two : D.card = 2 := by simp [D,az]
  have l : D.card ≤ (freeArms K E).card := card_le_card sub
  have f : (fiber K E).card = ((fiber K E).filter p).card * 4 := by
    rw [fixed,fiber_size,show (4:ℕ) = 2^D.card by rw [two]; decide,
      ← pow_add,Nat.sub_add_cancel l]
  rw [eq]
  have a1 : (((fiber K E).filter p).card : ℝ) + ((fiber K E).filter (fun c => ¬p c)).card =
      (fiber K E).card := by exact_mod_cast k
  have a2 : ((fiber K E).card : ℝ) = ((fiber K E).filter p).card * 4 := by exact_mod_cast f
  linarith

variable {G : SimpleGraph (Vertex m t)}

lemma good_fibers {h ρ : ℝ} (f : EdgeFactors m t G h ρ) :
    ∃ (A : Finset (Fin m)) (D : Finset (Arm m t)), A.card ≤ 2 ∧ D.card ≤ 2 ∧
    ∀ K ⊆ Aᶜ, ∀ E ⊆ Dᶜ, ((kept G K E).card : ℝ) = h * (fiber K E).card := by
  cases f with
  | bare =>
    refine ⟨∅,∅,by simp,by simp,fun K _ E _ => ?_⟩
    simp [kept,Config.independent]
  | kid ne _ a ends =>
    refine ⟨{a},∅,by simp,by simp,fun K k E _ => ?_⟩
    have na : a ∉ K := fun z => mem_compl.mp (k z) (mem_singleton_self _)
    rw [one_mul]
    congr 2
    ext c
    by_cases hc : c ∈ fiber K E
    · rcases ends with rfl|rfl <;> simp [kept,hc,closure_iff ne,c.independent,(mem_filter.mp hc).2.1,na]
    · simp [kept,hc]
  | single ne a x ends =>
    refine ⟨∅,∅,by simp,by simp,fun K _ E _ => ?_⟩
    rcases ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [kept,closure_iff ne,Config.independent]
  | pair a z x y az ne =>
    refine ⟨{a.1,z.1},{a,z},?_,?_,fun K k E e => pair_kept K E a z x y az ne ?_⟩
    · by_cases s : a.1 = z.1 <;> simp [s]
    · simp [az]
    · intro w hw
      apply mem_filter.mpr
      refine ⟨mem_univ _,fun he => mem_compl.mp (e he) hw,fun hk => mem_compl.mp (k hk) ?_⟩
      rcases mem_insert.mp hw with rfl|hw
      · simp
      · rw [mem_singleton.mp hw]; simp

lemma kept_sum (G : SimpleGraph (Vertex m t)) (i j : ℕ) :
    ((layer G i j).card : ℝ) =
      ∑ K ∈ powersetCard j (univ : Finset (Fin m)),
      ∑ E ∈ powersetCard (i+j) (univ : Finset (Arm m t)), ((kept G K E).card : ℝ) := by
  have maps : (layer G i j).toSet.MapsTo Config.kids
      (powersetCard j (univ : Finset (Fin m))) := by
    intro c hc
    exact mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp hc).2.1⟩
  rw [card_eq_sum_card_fiberwise maps,Nat.cast_sum]
  apply sum_congr rfl
  intro K hK
  have sub : ((layer G i j).filter (fun c => c.kids = K)).toSet.MapsTo
      Config.vacant (powersetCard (i+j) (univ : Finset (Arm m t))) := by
    intro c hc
    exact mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp (mem_filter.mp hc).1).2.2.1⟩
  rw [card_eq_sum_card_fiberwise sub,Nat.cast_sum]
  apply sum_congr rfl
  intro E hE
  congr 2
  ext c
  simp only [layer,kept,fiber,mem_filter,mem_univ,true_and]
  constructor
  · exact fun h => ⟨⟨h.1.2,h.2⟩,h.1.1.2.2⟩
  · rintro ⟨⟨rfl,rfl⟩,v⟩
    exact ⟨⟨⟨(mem_powersetCard.mp hK).2,(mem_powersetCard.mp hE).2,v⟩,rfl⟩,rfl⟩

#print axioms good_fibers
#print axioms kept_sum
end
end GalvinRuns
