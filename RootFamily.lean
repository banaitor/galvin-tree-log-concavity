import RootEstimate
namespace GalvinRuns
noncomputable section
variable {m t : ℕ} {G : SimpleGraph (Vertex m t)}

/-- The two constants are fixed by the graph presentation, independently of i. -/
inductive EdgeFactors (m t : ℕ) : SimpleGraph (Vertex m t) → ℝ → ℝ → Prop where
  | bare : EdgeFactors m t (tree m t) 1 1
  | kid {u v : Vertex m t} (ne : u ≠ v) (nonedge : ¬ (tree m t).Adj u v)
      (a : Fin m) (ends : u = child a ∨ v = child a) :
      EdgeFactors m t (closed m t u v) 1 1
  | single {u v : Vertex m t} (ne : u ≠ v) (a : Arm m t) (x : Bool)
      (ends : (u = none ∧ v = tip a x) ∨ (v = none ∧ u = tip a x)) :
      EdgeFactors m t (closed m t u v) 1 (1/2)
  | pair (a z : Arm m t) (x y : Bool) (az : a ≠ z) (ne : tip a x ≠ tip z y) :
      EdgeFactors m t (closed m t (tip a x) (tip z y)) (3/4) 1

lemma distinct_arms {a z : Arm m t} {x y : Bool}
    (ne : tip a x ≠ tip z y) (nonedge : ¬ (tree m t).Adj (tip a x) (tip z y)) :
    a ≠ z := by
  rintro rfl
  cases x <;> cases y
  · exact ne rfl
  · exact nonedge ⟨ne,Or.inr rfl⟩
  · exact nonedge ⟨ne,Or.inl rfl⟩
  · exact ne rfl

theorem factors_exist (hg : family G) : ∃ h ρ, EdgeFactors m t G h ρ := by
  rcases hg with rfl|⟨u,v,ne,na,rfl⟩
  · exact ⟨_,_,.bare⟩
  rcases u with _|⟨a,_|⟨b,x⟩⟩
  · rcases v with _|⟨c,_|⟨d,y⟩⟩
    · exact (ne rfl).elim
    · exact (na ⟨ne,Or.inr rfl⟩).elim
    · exact ⟨_,_,.single ne (c,d) y (Or.inl ⟨rfl,rfl⟩)⟩
  · exact ⟨_,_,.kid ne na a (Or.inl rfl)⟩
  · rcases v with _|⟨c,_|⟨d,y⟩⟩
    · exact ⟨_,_,.single ne (a,b) x (Or.inr ⟨rfl,rfl⟩)⟩
    · exact ⟨_,_,.kid ne na c (Or.inr rfl)⟩
    · exact ⟨_,_,.pair (a,b) (c,d) x y (distinct_arms ne na) ne⟩

theorem factors_root {h ρ : ℝ} (f : EdgeFactors m t G h ρ)
    (hm : 8 ≤ m) (ht : 0 < t) : RootEstimate G h ρ := by
  cases f with
  | bare =>
    exact root_estimate hm ht (by norm_num) (by decide : 0 ≤ 2)
      (by norm_num) (by norm_num) (root_unchanged (fun _ => rfl))
  | kid ne _ a ends =>
    exact root_estimate hm ht (by norm_num) (by decide : 0 ≤ 2)
      (by norm_num) (by norm_num) (root_unchanged (child_edge_root ne a ends))
  | single ne a x ends =>
    exact root_estimate hm ht (by norm_num) (by decide : 1 ≤ 2)
      (by norm_num) (by norm_num) (one_pin ne a x ends)
  | pair a z x y az ne =>
    exact root_estimate hm ht (by norm_num) (by decide : 2 ≤ 2)
      (by norm_num) (by norm_num) (two_pins a z x y az ne)

theorem family_root (hg : family G) (hm : 8 ≤ m) (ht : 0 < t) :
    ∃ h ρ, EdgeFactors m t G h ρ ∧ RootEstimate G h ρ := by
  obtain ⟨h,ρ,f⟩ := factors_exist hg
  exact ⟨h,ρ,f,factors_root f hm ht⟩

lemma rounded_large {m t : ℕ} (ht : 128 ≤ t) (hm : Rounded m t) : 8 ≤ m := by
  have a := Nat.mul_le_mul_left (2*t) (Nat.one_le_two_pow (n := t))
  have b := hm.1
  by_contra! h
  have c : m^2 ≤ 7^2 := Nat.pow_le_pow_left (by omega) _
  omega

theorem paper_root (hg : family G) (ht : 128 ≤ t) (hm : Rounded m t) :
    ∃ h ρ, EdgeFactors m t G h ρ ∧ RootEstimate G h ρ :=
  family_root hg (rounded_large ht hm) (by omega)

theorem local_of_layers (hg : family G) (ht : 128 ≤ t) (hm : Rounded m t)
    {h ρ : ℝ} (f : EdgeFactors m t G h ρ)
    (head : ∀ i : ℕ, t/2 ≤ i → i ≤ 5*t → ∀ j ≤ 8*t,
      term (X m t) i j * (1-500*(t:ℝ)^2/m) ≤ normalizedLayer G h i j ∧
      normalizedLayer G h i j ≤ term (X m t) i j * (1+500*(t:ℝ)^2/m))
    (tail : ∀ i : ℕ, t/2 ≤ i → i ≤ 5*t → ∀ j : ℕ, 8*t < j → j ≤ m →
      normalizedLayer G h i j ≤ 4/3*term (4*X m t) 0 j)
    : LocalCounts m t G := by
  have large := rounded_large ht hm
  have hh : 0 < h := by cases f <;> norm_num
  have hr : ρ = 1/2 ∨ ρ = 1 := by cases f <;> norm_num
  exact local_of_bounds G hg (by omega) (by omega) h ρ hh hr head tail
    (fun i _ r => factors_root f large (by omega) i r)

#print axioms family_root
#print axioms paper_root
#print axioms local_of_layers
end
end GalvinRuns
