import Rooted
import Closures
import CountReduction

namespace GalvinRuns
open Finset

/-- All sizes up to mt, including the empty set. -/
theorem exact_tree_count {m t i : ℕ} (hi : i ≤ m*t) :
    count (tree m t) (m*t-i) =
      (∑ j ∈ range (m+1),
        ∑ K ∈ powersetCard j (univ : Finset (Fin m)),
        ∑ E ∈ powersetCard (i+j) (univ : Finset (Arm m t)),
          2 ^ (freeArms K E).card) +
      (m*t).choose (i+1) * 2^(m*t-(i+1)) := by
  have g : family (tree m t) := Or.inl rfl
  rw [partition_count g hi (Nat.lt_succ_self m),tree_root_card hi]
  simp_rw [tree_layer]

#print axioms rootlessEquiv
#print axioms Config.size
#print axioms closure_iff
#print axioms closed_layer
#print axioms closed_root
#print axioms root_edge_layer
#print axioms child_edge_root
#print axioms exact_tree_count
#print axioms normalized_partition
#print axioms local_of_bounds
#print axioms from_local_counts
end GalvinRuns
