import Model
namespace GalvinRuns
abbrev Vertex (m t : ℕ) := Option (Fin m × Option (Fin t × Bool))
variable {m t : ℕ}

/-- none is the root, false is inner, true is outer. -/
def parent : Vertex m t → Vertex m t
  | none => none
  | some (_,none) => none
  | some (i,some (_,false)) => some (i,none)
  | some (i,some (j,true)) => some (i,some (j,false))

def tree (m t : ℕ) : SimpleGraph (Vertex m t) :=
  SimpleGraph.fromRel (fun u v => parent u = v)

def closed (m t : ℕ) (u v : Vertex m t) : SimpleGraph (Vertex m t) :=
  SimpleGraph.fromRel (fun a b => parent a = b ∨ (a = u ∧ b = v))

def family (G : SimpleGraph (Vertex m t)) : Prop :=
  G = tree m t ∨ ∃ u v, u ≠ v ∧ ¬(tree m t).Adj u v ∧ G = closed m t u v

noncomputable def count (G : SimpleGraph (Vertex m t)) (k : ℕ) : ℕ := by
  classical
  exact (G.indepSetFinset k).card

def run (G : SimpleGraph (Vertex m t)) (k : ℕ) : Prop :=
  count G k ^2 < count G (k-1) * count G (k+1)

theorem graph_reduction {L : ℕ} {S W : ℕ → ℝ}
    (H : Shape S W t L)
    (bounds : ∀ G : SimpleGraph (Vertex m t), family G →
      ∃ F rho, Estimate (fun i => (count G (m*t-i) : ℝ)) S W F t rho)
    (big : 5*t < m*t) :
    ∃ p, t < p ∧ p ≤ 4*t ∧
    ∀ G : SimpleGraph (Vertex m t), family G →
    ∀ i : ℕ, p ≤ i+L → i ≤ p+L → run G (m*t-i) := by
  obtain ⟨p,h1,h2,all⟩ := common H
  refine ⟨p,h1,h2,?_⟩
  intro G hG i l r
  obtain ⟨F,rho,est⟩ := bounds G hG
  have v := all _ F rho est i l r
  have := H.width
  rw [show m*t-(i-1) = m*t-i+1 by omega,
      show m*t-(i+1) = m*t-i-1 by omega] at v
  unfold run
  rw [mul_comm (count G (m*t-i-1))]
  exact_mod_cast v

#print axioms graph_reduction
end GalvinRuns
