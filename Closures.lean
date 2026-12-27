import Partition
namespace GalvinRuns
open Finset
open scoped Classical
noncomputable section
variable {m t : ℕ} {u v : Vertex m t}

lemma closed_layer (ne : u ≠ v) (i j : ℕ) :
    layer (closed m t u v) i j =
      (layer (tree m t) i j).filter (fun c => ¬(u ∈ c.vertices ∧ v ∈ c.vertices)) := by
  ext c
  simp only [layer,mem_filter,mem_univ,true_and,closure_iff ne,c.independent]
  simp [and_assoc]

lemma closed_root (ne : u ≠ v) (k : ℕ) :
    rootSets (closed m t u v) k =
      (rootSets (tree m t) k).filter (fun s => ¬(u ∈ s ∧ v ∈ s)) := by
  ext s
  simp only [rootSets,mem_filter,SimpleGraph.mem_indepSetFinset_iff,
    SimpleGraph.isNIndepSet_iff,closure_iff ne]
  exact ⟨fun ⟨⟨⟨a,b⟩,c⟩,d⟩ => ⟨⟨⟨a,c⟩,d⟩,b⟩,fun ⟨⟨⟨a,c⟩,d⟩,b⟩ => ⟨⟨⟨a,b⟩,c⟩,d⟩⟩

theorem root_edge_layer (ne : u ≠ v) (hr : u = none ∨ v = none) (i j : ℕ) :
    layer (closed m t u v) i j = layer (tree m t) i j := by
  rw [closed_layer ne]
  ext c
  rcases hr with rfl|rfl <;> simp

lemma child_absent (a : Fin m) (k : ℕ) (s : Finset (Vertex m t)) (hs : s ∈ rootSets (tree m t) k) :
    child a ∉ s := by
  intro ha
  have ne : (child a : Vertex m t) ≠ none := by simp [child]
  rw [rootSets,mem_filter,SimpleGraph.mem_indepSetFinset_iff] at hs
  exact ((tree m t).isIndepSet_iff.mp hs.1.isIndepSet) ha hs.2 ne ⟨ne,Or.inl rfl⟩

theorem child_edge_root (ne : u ≠ v) (a : Fin m)
    (hc : u = child a ∨ v = child a) (k : ℕ) :
    rootSets (closed m t u v) k = rootSets (tree m t) k := by
  rw [closed_root ne]
  ext s
  simp only [mem_filter]
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  rcases hc with rfl|rfl <;> simp [child_absent a k s h]

#print axioms closed_layer
#print axioms child_edge_root
end
end GalvinRuns
