import Configurations
namespace GalvinRuns
open Finset
open scoped Classical
noncomputable section
variable {m t : ℕ} {G : SimpleGraph (Vertex m t)}

theorem closure_iff {u v : Vertex m t} (hne : u ≠ v) (s : Finset (Vertex m t)) :
    (closed m t u v).IsIndepSet s ↔
      (tree m t).IsIndepSet s ∧ ¬(u ∈ s ∧ v ∈ s) := by
  simp only [SimpleGraph.isIndepSet_iff]
  constructor
  · intro h
    constructor
    · intro a ha b hb ne adj
      apply h ha hb ne
      refine ⟨ne,?_⟩
      rcases adj.2 with e|e
      · exact Or.inl (Or.inl e)
      · exact Or.inr (Or.inl e)
    · rintro ⟨hu,hv⟩
      exact h hu hv hne ⟨hne,Or.inl (Or.inr ⟨rfl,rfl⟩)⟩
  · rintro ⟨h,no⟩ a ha b hb ne adj
    rcases adj.2 with (e|⟨rfl,rfl⟩)|(e|⟨rfl,rfl⟩)
    · exact h ha hb ne ⟨ne,Or.inl e⟩
    · exact no ⟨ha,hb⟩
    · exact h ha hb ne ⟨ne,Or.inr e⟩
    · exact no ⟨hb,ha⟩

lemma subtree (hg : family G) {s : Finset (Vertex m t)} (h : G.IsIndepSet s) :
    (tree m t).IsIndepSet s := by
  rcases hg with rfl|⟨u,v,ne,_,rfl⟩
  · exact h
  · exact ((closure_iff ne s).mp h).1

instance configFinite (m t : ℕ) : Fintype (Config m t) :=
  Fintype.ofEquiv _ (rootlessEquiv m t)

def nKids (s : Finset (Vertex m t)) :=
  (univ.filter (fun i => child i ∈ s)).card

def layer (G : SimpleGraph (Vertex m t)) (i j : ℕ) : Finset (Config m t) :=
  univ.filter fun c : Config m t =>
    c.kids.card = j ∧ c.vacant.card = i+j ∧ G.IsIndepSet c.vertices

def noRootSets (G : SimpleGraph (Vertex m t)) (k : ℕ) :=
  (G.indepSetFinset k).filter (fun s => none ∉ s)

def rootSets (G : SimpleGraph (Vertex m t)) (k : ℕ) :=
  (G.indepSetFinset k).filter (fun s => none ∈ s)

lemma config_inj : Function.Injective (Config.vertices (m := m) (t := t)) := by
  intro a b h
  apply (rootlessEquiv m t).symm.injective
  exact Subtype.ext h

lemma nKids_vertices (c : Config m t) : nKids c.vertices = c.kids.card := by
  unfold nKids
  congr 1
  ext i
  simp

theorem layer_card (hg : family G) {i : ℕ} (hi : i ≤ m*t) (j : ℕ) :
    (layer G i j).card =
      ((noRootSets G (m*t-i)).filter (fun s => nKids s = j)).card := by
  apply card_bij (fun c _ => c.vertices)
  · intro c hc
    simp only [layer,mem_filter,mem_univ,true_and] at hc
    simp only [mem_filter,noRootSets,SimpleGraph.mem_indepSetFinset_iff]
    exact ⟨⟨⟨hc.2.2,by have := c.size; omega⟩,c.noRoot⟩,by rw [nKids_vertices,hc.1]⟩
  · exact fun _ _ _ _ h => config_inj h
  · intro s hs
    simp only [mem_filter,noRootSets,SimpleGraph.mem_indepSetFinset_iff] at hs
    let c := encode s (subtree hg hs.1.1.isIndepSet)
    have eq : c.vertices = s := decode_encode _ _ hs.1.2
    have k : c.kids.card = j := hs.2
    have a := c.size
    rw [eq,hs.1.1.card_eq] at a
    refine ⟨c,?_,eq⟩
    simp only [layer,mem_filter,mem_univ,true_and]
    exact ⟨k,by omega,by rw [eq]; exact hs.1.1.isIndepSet⟩

theorem partition_count (hg : family G) {i : ℕ} (hi : i ≤ m*t) {n : ℕ} (hn : m < n) :
    count G (m*t-i) = (∑ j ∈ range n, (layer G i j).card) +
      (rootSets G (m*t-i)).card := by
  have maps : (noRootSets G (m*t-i)).toSet.MapsTo nKids (range n) := by
    intro s _
    have a : nKids s ≤ m := by
      unfold nKids
      exact (card_filter_le _ _).trans (by simp)
    exact mem_range.mpr (a.trans_lt hn)
  simp_rw [layer_card hg hi]
  rw [← card_eq_sum_card_fiberwise maps,add_comm]
  have dis : Disjoint (rootSets G (m*t-i)) (noRootSets G (m*t-i)) := by
    exact disjoint_left.mpr fun _ h k => (mem_filter.mp k).2 (mem_filter.mp h).2
  rw [← card_union_of_disjoint dis]
  unfold count
  congr 1
  ext s
  by_cases h : none ∈ s <;> simp [rootSets,noRootSets,h]

#print axioms partition_count
end
end GalvinRuns
