import Layers
import Bridge
namespace GalvinRuns
open Finset

/-- Sufficient local estimates. The intended f j counts independent sets
omitting the root with exactly j children, divided by h B_i. -/
def LocalCounts (m t : ℕ) (G : SimpleGraph (Vertex m t)) : Prop :=
  ∃ h ρ : ℝ, 0 < h ∧ (ρ = 1/2 ∨ ρ = 1) ∧
  ∀ i : ℕ, t/2 ≤ i → i ≤ 5*t →
    let x := X m t
    let w := ρ * W ((m:ℝ)*t) i
    let e := 500*(t:ℝ)^2/m
    ∃ (f : ℕ → ℝ) (R : ℝ) (N : ℕ),
      (count G (m*t-i) : ℝ) = base (m*t) h i * ((∑ j ∈ range (8*t+1+N), f j) + R) ∧
      (∀ j, 0 ≤ f j) ∧
      (∀ j ≤ 8*t, term x i j*(1-e) ≤ f j ∧ f j ≤ term x i j*(1+e)) ∧
      (∀ j ∈ range N, f (8*t+1+j) ≤ 4/3*term (4*x) 0 (8*t+j+1)) ∧
      (w*(1-e) ≤ R ∧ R ≤ w*(1+e))

theorem local_to_enum {m t : ℕ} (ht : 128 ≤ t) (hm : Rounded m t)
    {G : SimpleGraph (Vertex m t)} (e : LocalCounts m t G) :
    Enumeration m t G := by
  obtain ⟨lo,upper⟩ := hm
  have large : 21 ≤ m := by
    by_contra! h
    have b : m^2 ≤ 20^2 := Nat.pow_le_pow_left (by omega) _
    have := Nat.mul_le_mul_left (2*t) (show 2 ≤ 2^t from
      le_trans (show 2 ≤ t by omega) Nat.lt_two_pow_self.le)
    omega
  have hi : 4*(m:ℝ)^2 ≤ 9*(t:ℝ)*2^t := by
    have d := Nat.pow_le_pow_left (show 20*m ≤ 21*(m-1) by omega) 2
    rw [mul_pow,mul_pow] at d
    exact_mod_cast (show 4*m^2 ≤ 9*t*2^t by nlinarith only [d,upper,Nat.zero_le (t*2^t)])
  have tp : 0 < t := by omega
  have mp : 0 < m := by omega
  have xp : 0 < X m t := by unfold X; positivity
  have xh : 8*X m t ≤ 9*(t:ℝ)^2 := by
    unfold X
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α := ℝ) t)]
  obtain ⟨h,ρ,hh,hρ,v⟩ := e
  refine ⟨h,ρ,hh,hρ,?_⟩
  intro i l r
  obtain ⟨f,R,N,eq,hf,head,rest,root⟩ := v i l r
  have rp : 0 < ρ := by rcases hρ with e|e <;> rw [e] <;> norm_num
  have wp : 0 < W ((m:ℝ)*t) i := by unfold W; positivity
  obtain ⟨δ,hd,approx⟩ := assemble xp xh (mul_pos rp wp).le f hf head rest root
  refine ⟨δ,hd,?_⟩
  rw [eq,approx,mul_assoc]

theorem from_local_counts
    (localBound : ∀ m t : ℕ, 2^40 ≤ t → Rounded m t →
      ∀ G : SimpleGraph (Vertex m t), family G → LocalCounts m t G)
    (L : ℕ) :
    ∃ m t k : ℕ, 0 < k ∧
    ∀ G : SimpleGraph (Vertex m t), family G →
    ∀ d : ℕ, d ≤ 2*L → run G (k+d) :=
  from_enumeration (fun m t ht hm G hG =>
    local_to_enum (by omega) hm (localBound m t ht hm G hG)) L

#print axioms from_local_counts
end GalvinRuns
