import Pinned
import RootScale
namespace GalvinRuns
open Finset
open scoped Classical
noncomputable section
variable {m t : ℕ} {u v : Vertex m t}

/-- A common exact formula. The value d = 0 carries zero loss. -/
def RootLaw (G : SimpleGraph (Vertex m t)) (h ρ : ℝ) (d : ℕ) : Prop :=
  ∀ i ≤ m*t, ((rootSets G (m*t-i)).card : ℝ) =
    rawRoot (m*t) i 0 - (1-h*ρ)*2^d*rawRoot (m*t) i d

lemma tree_raw {i : ℕ} (hi : i ≤ m*t) :
    ((rootSets (tree m t) (m*t-i)).card : ℝ) = rawRoot (m*t) i 0 := by
  rw [tree_root_card hi]
  simp [rawRoot]

lemma root_unchanged {G : SimpleGraph (Vertex m t)}
    (same : ∀ k, rootSets G k = rootSets (tree m t) k) : RootLaw G 1 1 0 := by
  intro i hi
  rw [same,tree_raw hi]
  ring

lemma root_loss (ne : u ≠ v) (D : Finset (Arm m t)) (b : Arm m t → Bool)
    (test : ∀ s : Finset (Vertex m t), none ∈ s →
      ((u ∈ s ∧ v ∈ s) ↔ pinned D b s))
    {i : ℕ} (hi : i ≤ m*t) :
    ((rootSets (closed m t u v) (m*t-i)).card : ℝ) =
      rawRoot (m*t) i 0 - rawRoot (m*t) i D.card := by
  let S := rootSets (tree m t) (m*t-i)
  have eq : rootSets (closed m t u v) (m*t-i) ∪ S.filter (pinned D b) = S := by
    rw [closed_root ne]
    ext s
    simp only [mem_union,mem_filter]
    constructor
    · exact fun o => o.elim And.left And.left
    · intro hs
      by_cases a : pinned D b s
      · exact Or.inr ⟨hs,a⟩
      · exact Or.inl ⟨hs,fun z => a ((test s (mem_filter.mp hs).2).mp z)⟩
  have dis : Disjoint (rootSets (closed m t u v) (m*t-i)) (S.filter (pinned D b)) := by
    rw [closed_root ne,disjoint_left]
    intro s ha hb
    simp only [mem_filter] at ha
    obtain ⟨hs,he⟩ := ha
    exact he ((test s (mem_filter.mp hs).2).mpr (mem_filter.mp hb).2)
  have c := card_union_of_disjoint dis
  rw [eq] at c
  have a : ((rootSets (closed m t u v) (m*t-i)).card : ℝ) +
      (S.filter (pinned D b)).card = S.card := by exact_mod_cast c.symm
  unfold S at a
  rw [tree_raw hi,pinned_card hi] at a
  rw [eq_sub_iff_add_eq]
  unfold rawRoot at *
  push_cast at a
  exact a

lemma one_pin (ne : u ≠ v) (a : Arm m t) (x : Bool)
    (ends : (u = none ∧ v = tip a x) ∨ (v = none ∧ u = tip a x)) :
    RootLaw (closed m t u v) 1 (1/2) 1 := by
  intro i hi
  have test : ∀ s : Finset (Vertex m t), none ∈ s →
      ((u ∈ s ∧ v ∈ s) ↔ pinned {a} (fun _ => x) s) := by
    intro s hs
    rcases ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [pinned,hs]
  rw [root_loss ne _ _ test hi,card_singleton]
  ring

lemma two_pins (a z : Arm m t) (x y : Bool) (az : a ≠ z)
    (ne : tip a x ≠ tip z y) :
    RootLaw (closed m t (tip a x) (tip z y)) (3/4) 1 2 := by
  intro i hi
  let b := fun w : Arm m t => if w = a then x else y
  have test : ∀ s : Finset (Vertex m t), none ∈ s →
      ((tip a x ∈ s ∧ tip z y ∈ s) ↔ pinned {a,z} b s) := by
    intro s _
    simp [pinned,b,Ne.symm az]
  rw [root_loss ne _ _ test hi,card_insert_of_notMem (by simpa using az),card_singleton]
  norm_num

#print axioms one_pin
#print axioms two_pins
end
end GalvinRuns
