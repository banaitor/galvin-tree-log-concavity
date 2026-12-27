import Window

namespace GalvinRuns

/-- S is the normalized sum without the root. W is the contribution of
the root before multiplication by the edge-dependent factor rho. -/
structure Shape (S W : ℕ → ℝ) (t L : ℕ) : Prop where
  large : 16 ≤ (t:ℝ)
  width : L+2 ≤ t/2
  size : 969600*(4:ℝ)^L ≤ t
  sPos : ∀ i, 0 < S i
  wPos : ∀ i, 0 < W i
  starts : W t < S t
  ends : S (4*t) ≤ W (4*t)
  bounds : ∀ i, t/2 ≤ i → i ≤ 5*t →
    101*(W (i-1)/W i) ≤ 100*(S (i-1)/S i) ∧
    S (i-1)/S i ≤ 4*(W (i-1)/W i)
  convex : ∀ i, t/2 ≤ i → i ≤ 5*t →
    S i ^2 ≤ S (i-1)*S (i+1) ∧ W i ^2 ≤ W (i-1)*W (i+1)

/-- The combinatorial estimates needed on the band. C i counts sets of
size mt-i. F i incorporates the edge normalization and B_i. -/
structure Estimate (C S W F : ℕ → ℝ) (t : ℕ) (rho : ℝ) : Prop where
  half : 1/2 ≤ rho
  one : rho ≤ 1
  pos : ∀ i, 0 < F i
  nonneg : ∀ i, 0 ≤ C i
  scale : ∀ i, t/2 ≤ i → i ≤ 5*t →
    (1-2*(1/(t:ℝ)))*F i^2 ≤ F (i-1)*F (i+1)
  approx : ∀ i, t/2 ≤ i → i ≤ 5*t →
    F i*(S i+rho*W i)*(1-(1/(t:ℝ))^2) ≤ C i ∧
    C i ≤ F i*(S i+rho*W i)*(1+(1/(t:ℝ))^2)

theorem common {S W : ℕ → ℝ} {t L : ℕ} (H : Shape S W t L) :
    ∃ p, t < p ∧ p ≤ 4*t ∧
    ∀ C F rho, Estimate C S W F t rho →
    ∀ i : ℕ, p ≤ i+L → i ≤ p+L → C i ^2 < C (i-1) * C (i+1) := by
  let z := fun i => S i / W i
  have pos (i) : 0 < z i := div_pos (H.sPos i) (H.wPos i)
  have sw (i) := H.sPos i
  have ww (i) := H.wPos i
  have width := H.width
  have step (i : ℕ) (l : t/2 ≤ i) (r : i < 5*t) :
      z (i+1) ≤ z i ∧ z i ≤ 4*z (i+1) := by
    obtain ⟨a,b⟩ := H.bounds (i+1) (by omega) r
    simp only [Nat.add_sub_cancel] at a b
    have wi := ww i
    have wj := ww (i+1)
    have sj := sw (i+1)
    dsimp [z]
    field_simp at a b ⊢
    constructor <;> nlinarith [mul_pos wi sj]
  obtain ⟨p,pl,pr,lo,hi⟩ := crossing z t
    ((one_lt_div (ww _)).2 H.starts) ((div_le_one (ww _)).2 H.ends)
    (fun i l r => (step i (by omega) (by omega)).2)
  refine ⟨p,pl,pr,?_⟩
  intro C F rho E i l r
  have il : t/2 < i := by omega
  have ir : i < 5*t := by omega
  obtain ⟨low,high⟩ := band pos (fun k a b => step k (by omega) (by omega)) lo hi l r
  obtain ⟨sa,wa⟩ := H.convex i il.le ir.le
  have si := sw i
  have wi := ww i
  have hp : 0 < rho := by linarith [E.half]
  have ht : 0 < (t:ℝ) := by linarith [H.large]
  have sep := (H.bounds i il.le ir.le).1
  have left := (E.approx (i-1) (by omega) (by omega)).1
  have mid := (E.approx i il.le ir.le).2
  have right := (E.approx (i+1) (by omega) (by omega)).1
  have idS : S (i-1)/S i*S i = S (i-1) := div_mul_cancel₀ _ si.ne'
  have idW : W (i-1)/W i*(rho*W i) = rho*W (i-1) := by field_simp
  apply transfer (s := (4:ℝ)^L) si (mul_pos hp wi)
    (div_pos (sw _) si) (div_pos (ww _) wi) sep
    (u := S (i+1)) (v := rho * W (i+1))
    (x := 1/(t:ℝ)) (f := F (i-1)) (g := F i) (h := F (i+1))
  · field_simp; nlinarith
  · have aux : W i ≤ W (i-1)/W i*W (i+1) := by field_simp; nlinarith
    linarith only [mul_le_mul_of_nonneg_left aux hp.le]
  · dsimp [z] at low
    rw [← mul_div_assoc,le_div_iff₀ wi,one_mul] at low
    exact (mul_le_of_le_one_left wi.le E.one).trans low
  · have a := (div_le_iff₀ wi).1 high
    linarith only [a,mul_le_mul_of_nonneg_right E.half
      (show 0 ≤ (4:ℝ)^L*W i by positivity)]
  · exact one_le_pow₀ (by norm_num)
  · positivity
  · exact one_div_le_one_div_of_le (by norm_num) H.large
  · rw [← mul_div_assoc,div_le_iff₀ ht,one_mul,mul_one]; exact H.size
  · exact E.pos _
  · exact E.pos _
  · exact E.pos _
  · exact E.scale i il.le ir.le
  · rw [idS,idW]; exact left
  · exact mid
  · exact E.nonneg _
  · exact right

#print axioms common
end GalvinRuns
