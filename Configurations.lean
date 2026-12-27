import Graph

namespace GalvinRuns
open Finset
variable {m t : ℕ}

abbrev Arm (m t : ℕ) := Fin m × Fin t
def child (i : Fin m) : Vertex m t := some (i,none)
def tip (a : Arm m t) (b : Bool) : Vertex m t := some (a.1,some (a.2,b))

/-- Inner orientations are chosen only on occupied arms under omitted children.
All other occupied arms point outwards. -/
@[ext] structure Config (m t : ℕ) where
  kids : Finset (Fin m)
  vacant : Finset (Arm m t)
  inner : Finset (Arm m t)
  free : ∀ a ∈ inner, a ∉ vacant ∧ a.1 ∉ kids

namespace Config

def orient (c : Config m t) (a : Arm m t) : Vertex m t :=
  tip a (if a ∈ c.inner then false else true)

def vertices (c : Config m t) : Finset (Vertex m t) :=
  c.kids.image child ∪ c.vacantᶜ.image c.orient

variable (c : Config m t)

@[simp] theorem noRoot : none ∉ c.vertices := by
  simp [vertices,orient,child,tip]

@[simp] theorem memKid (i : Fin m) :
    child i ∈ c.vertices ↔ i ∈ c.kids := by
  simp [vertices,child,orient,tip]

theorem memTip (a : Arm m t) (b : Bool) :
    tip a b ∈ c.vertices ↔ a ∉ c.vacant ∧
      (if a ∈ c.inner then false else true) = b := by
  simp only [vertices,mem_union,mem_image,mem_compl]
  constructor
  · rintro (⟨i,_,e⟩|⟨d,h,e⟩)
    · simp [child,tip] at e
    · simp [orient,tip] at e
      have eq : d = a := Prod.ext e.1 e.2.1
      subst d
      exact ⟨h,by simpa using e.2.2⟩
  · rintro ⟨h,e⟩
    exact Or.inr ⟨a,h,by rw [orient,e]⟩

@[simp] theorem memInner (a : Arm m t) :
    tip a false ∈ c.vertices ↔ a ∈ c.inner := by
  rw [memTip]
  by_cases h : a ∈ c.inner
  · simp [h,(c.free a h).1]
  · simp [h]

@[simp] theorem memOuter (a : Arm m t) :
    tip a true ∈ c.vertices ↔ a ∉ c.vacant ∧ a ∉ c.inner := by
  rw [memTip]
  split <;> simp_all

theorem independent : (tree m t).IsIndepSet c.vertices := by
  have avoid : ∀ v ∈ c.vertices, parent v ∉ c.vertices := by
    rintro (_|⟨i,_|⟨j,_|_⟩⟩) hv
    · exact (c.noRoot hv).elim
    · exact c.noRoot
    · exact mt (c.memKid i).mp (c.free (i,j) ((c.memInner (i,j)).mp hv)).2
    · exact mt (c.memInner (i,j)).mp ((c.memOuter (i,j)).mp hv).2
  rw [SimpleGraph.isIndepSet_iff]
  intro a ha b hb _ hab
  rcases hab.2 with e|e
  · exact avoid a ha (e.symm ▸ (show b ∈ c.vertices from hb))
  · exact avoid b hb (e.symm ▸ (show a ∈ c.vertices from ha))

theorem size : c.vertices.card + c.vacant.card = c.kids.card + m*t := by
  have dis : Disjoint (c.kids.image (child (t := t))) (c.vacantᶜ.image c.orient) := by
    rw [disjoint_left]
    intro v h k
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    obtain ⟨a,_,e⟩ := mem_image.mp k
    simp [orient,tip,child] at e
  have inj : Function.Injective c.orient := by
    intro a b h
    simp [orient,tip] at h
    exact Prod.ext h.1 h.2.1
  have ci : Function.Injective (child (m := m) (t := t)) := by
    intro a b h
    simpa [child] using h
  rw [vertices,card_union_of_disjoint dis,card_image_of_injective _ ci,
    card_image_of_injective _ inj,add_assoc,card_compl_add_card]
  simp [Arm]

end Config

open scoped Classical
noncomputable section

def encode (s : Finset (Vertex m t)) (h : (tree m t).IsIndepSet s) : Config m t where
  kids := univ.filter (fun i => child i ∈ s)
  vacant := univ.filter (fun a : Arm m t => tip a false ∉ s ∧ tip a true ∉ s)
  inner := univ.filter (fun a : Arm m t => tip a false ∈ s)
  free := by
    intro a ha
    have hv : tip a false ∈ s := (mem_filter.mp ha).2
    refine ⟨?_, ?_⟩
    · intro he
      simp only [mem_filter] at he
      exact he.2.1 hv
    intro hk
    have ne : tip a false ≠ child a.1 := by simp [tip,child]
    exact (((tree m t).isIndepSet_iff).mp h) hv (mem_filter.mp hk).2 ne ⟨ne,Or.inl rfl⟩

theorem decode_encode (s : Finset (Vertex m t)) (h : (tree m t).IsIndepSet s)
    (hr : none ∉ s) : (encode s h).vertices = s := by
  ext v
  rcases v with _|⟨i,_|⟨j,_|_⟩⟩
  · simp [hr]
  · rw [show (some (i,none) : Vertex m t) = child i by rfl,Config.memKid]
    simp [encode]
  · change tip (i,j) false ∈ _ ↔ _
    rw [Config.memInner]
    simp [encode,tip]
  · change tip (i,j) true ∈ _ ↔ tip (i,j) true ∈ s
    rw [Config.memOuter]
    simp only [encode,mem_filter,mem_univ,true_and]
    have ne : tip (i,j) true ≠ tip (i,j) false := by simp [tip]
    constructor
    · rintro ⟨a,b⟩
      exact Classical.byContradiction fun hn => a ⟨b,hn⟩
    · intro a
      exact ⟨fun z => z.2 a,fun b => (((tree m t).isIndepSet_iff).mp h) a b ne ⟨ne,Or.inl rfl⟩⟩

theorem encode_decode (c : Config m t) : encode c.vertices c.independent = c := by
  apply Config.ext
  · ext i; simp [encode]
  · ext a
    by_cases h : a ∈ c.inner
    · simp [encode,h,(c.free a h).1]
    · simp [encode,h]
  · ext a; simp [encode]

def rootlessEquiv (m t : ℕ) :
    {s : Finset (Vertex m t) // (tree m t).IsIndepSet s ∧ none ∉ s} ≃ Config m t where
  toFun s := encode s.val s.property.1
  invFun c := ⟨c.vertices,c.independent,c.noRoot⟩
  left_inv s := Subtype.ext (decode_encode _ _ s.property.2)
  right_inv c := encode_decode c

#print axioms rootlessEquiv
#print axioms Config.size
end
end GalvinRuns
