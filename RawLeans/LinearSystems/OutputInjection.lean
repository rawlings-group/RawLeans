/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/
import RawLeans.LinearSystems.Stability.Schur
import Mathlib.Algebra.Order.Field.GeomSum
import RawLeans.Matrix.Recurrence
import RawLeans.Matrix.EuclideanNorm
/-!
# Terminal-state bound through a stabilizing output injection

If some output injection `L` makes `A - LC` Schur, then any trajectory of
`x⁺ = Ax + Bu` has its terminal state controlled by the initial state,
the measured outputs `Cx(k)`, and the inputs, in energy form:
`‖x(T)‖² ≤ c (‖x(0)‖² + Σ (‖Cx(k)‖² + ‖u(k)‖²))`, uniformly in `T`, by a
convolution/Cauchy–Schwarz estimate on `x⁺ = (A − LC)x + (LCx + Bu)`.

`LinearSystems.norm₂_le_of_injection` is the same estimate in the Euclidean
norm with an explicit constant: if `‖(A − LC)ᵏ‖₂ ≤ c_Lλ_Lᵏ` with
`λ_L ∈ [0, 1)`, then
`‖x(T)‖ ≤ c_L‖x(0)‖ + c_L√2 max(‖L‖, ‖B‖)(1 − λ_L²)^{−1/2}
(Σ_{k<T} ‖Cx(k)‖² + ‖u(k)‖²)^{1/2}`.
-/

namespace LinearSystems

open Matrix

open scoped Matrix.Norms.Operator

variable {ι κ σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [Fintype σ]

/-- **Terminal energy bound through output injection**: with `A - LC`
Schur, `‖x(T)‖²` is dominated by the initial state plus the output/input
energies, uniformly in the horizon. -/
theorem exists_terminal_sq_bound_of_injection
    (A : Matrix ι ι ℝ) (C : Matrix κ ι ℝ)
    (B : Matrix ι σ ℝ) {L : Matrix ι κ ℝ}
    (hL : IsSchurStable (A - L * C)) :
    ∃ c : ℝ, 0 < c ∧ ∀ (x : ℕ → ι → ℝ) (u : ℕ → σ → ℝ),
      (∀ k, x (k + 1) = A *ᵥ x k + B *ᵥ u k) → ∀ T : ℕ,
      ‖x T‖ ^ 2 ≤ c * (‖x 0‖ ^ 2
        + ∑ k ∈ Finset.range T, (‖C *ᵥ x k‖ ^ 2 + ‖u k‖ ^ 2)) := by
  obtain ⟨cF, ρ, hcF, hρ0, hρ1, hpow⟩ := hL.exists_norm_pow_le
  set κ := max ‖L‖ ‖B‖ + 1 with hκ
  have hκ0 : 0 < κ := by
    have h1 : (0 : ℝ) ≤ max ‖L‖ ‖B‖ :=
      le_trans (norm_nonneg L) (le_max_left _ _)
    rw [hκ]
    linarith
  have hρinv : 0 < (1 - ρ)⁻¹ := by
    rw [inv_pos]
    linarith
  have hc0 : 0 < 2 * cF ^ 2 + 4 * cF ^ 2 * κ ^ 2 * (1 - ρ)⁻¹ := by
    have h1 : 0 < cF ^ 2 := pow_pos hcF 2
    have h2 : 0 < κ ^ 2 := pow_pos hκ0 2
    nlinarith [mul_pos (mul_pos h1 h2) hρinv]
  refine ⟨2 * cF ^ 2 + 4 * cF ^ 2 * κ ^ 2 * (1 - ρ)⁻¹, hc0, ?_⟩
  intro x u hrec T
  set F := A - L * C with hF
  set w : ℕ → ι → ℝ := fun k => L *ᵥ (C *ᵥ x k) + B *ᵥ u k with hw
  have hrecF : ∀ k, x (k + 1) = F *ᵥ x k + w k := by
    intro k
    rw [hrec k, hF, hw, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec]
    module
  -- pointwise bound on the disturbance
  have hwk : ∀ k, ‖w k‖ ≤ κ * (‖C *ᵥ x k‖ + ‖u k‖) := by
    intro k
    rw [hw]
    have h1 : ‖L *ᵥ (C *ᵥ x k)‖ ≤ ‖L‖ * ‖C *ᵥ x k‖ :=
      Matrix.linfty_opNorm_mulVec _ _
    have h2 : ‖B *ᵥ u k‖ ≤ ‖B‖ * ‖u k‖ := Matrix.linfty_opNorm_mulVec _ _
    have h3 : ‖L‖ ≤ κ := by
      rw [hκ]
      have := le_max_left ‖L‖ ‖B‖
      linarith
    have h4 : ‖B‖ ≤ κ := by
      rw [hκ]
      have := le_max_right ‖L‖ ‖B‖
      linarith
    refine (norm_add_le _ _).trans ?_
    have h5 : ‖L‖ * ‖C *ᵥ x k‖ ≤ κ * ‖C *ᵥ x k‖ :=
      mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
    have h6 : ‖B‖ * ‖u k‖ ≤ κ * ‖u k‖ :=
      mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
    linarith
  -- variation of constants and the convolution bound
  set G := ∑ k ∈ Finset.range T,
    ρ ^ (T - 1 - k) * (‖C *ᵥ x k‖ + ‖u k‖) with hG
  have hxT : ‖x T‖ ≤ cF * ‖x 0‖ + cF * κ * G := by
    have hvc := mulVec_rec_unroll F hrecF T
    have h1 : ‖x T‖ ≤ ‖F ^ T *ᵥ x 0‖
        + ∑ k ∈ Finset.range T, ‖F ^ (T - 1 - k) *ᵥ w k‖ := by
      rw [hvc]
      exact (norm_add_le _ _).trans
        (add_le_add le_rfl (norm_sum_le _ _))
    have h2 : ‖F ^ T *ᵥ x 0‖ ≤ cF * ‖x 0‖ := by
      refine (Matrix.linfty_opNorm_mulVec _ _).trans ?_
      have h3 : ‖F ^ T‖ ≤ cF * ρ ^ T := hpow T
      have h4 : ρ ^ T ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
      have h5 := mul_le_mul_of_nonneg_right h3 (norm_nonneg (x 0))
      have h6 := mul_le_mul_of_nonneg_right h4 (norm_nonneg (x 0))
      nlinarith [norm_nonneg (x 0)]
    have h5 : ∑ k ∈ Finset.range T, ‖F ^ (T - 1 - k) *ᵥ w k‖
        ≤ cF * κ * G := by
      rw [hG, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have h6 : ‖F ^ (T - 1 - k) *ᵥ w k‖
          ≤ (cF * ρ ^ (T - 1 - k)) * ‖w k‖ := by
        refine (Matrix.linfty_opNorm_mulVec _ _).trans ?_
        exact mul_le_mul_of_nonneg_right (hpow _) (norm_nonneg _)
      have h7 : (cF * ρ ^ (T - 1 - k)) * ‖w k‖
          ≤ (cF * ρ ^ (T - 1 - k)) * (κ * (‖C *ᵥ x k‖ + ‖u k‖)) := by
        refine mul_le_mul_of_nonneg_left (hwk k) ?_
        positivity
      calc ‖F ^ (T - 1 - k) *ᵥ w k‖
          ≤ (cF * ρ ^ (T - 1 - k)) * (κ * (‖C *ᵥ x k‖ + ‖u k‖)) :=
            h6.trans h7
      _ = cF * κ * (ρ ^ (T - 1 - k) * (‖C *ᵥ x k‖ + ‖u k‖)) := by ring
    linarith
  -- Cauchy–Schwarz: `G² ≤ (1-ρ)⁻¹ · 2S`
  set S := ∑ k ∈ Finset.range T, (‖C *ᵥ x k‖ ^ 2 + ‖u k‖ ^ 2) with hS
  have hS0 : 0 ≤ S := by
    rw [hS]
    exact Finset.sum_nonneg fun k _ => by positivity
  have hG0 : 0 ≤ G := by
    rw [hG]
    refine Finset.sum_nonneg fun k _ => ?_
    positivity
  have hconv : G ^ 2 ≤ (1 - ρ)⁻¹ * (2 * S) := by
    set r := Real.sqrt ρ with hr
    have hrr : r * r = ρ := Real.mul_self_sqrt hρ0.le
    have hid : ∀ k, r ^ (T - 1 - k)
        * (r ^ (T - 1 - k) * (‖C *ᵥ x k‖ + ‖u k‖))
        = ρ ^ (T - 1 - k) * (‖C *ᵥ x k‖ + ‖u k‖) := by
      intro k
      rw [← mul_assoc, ← mul_pow, hrr]
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range T)
      (fun k => r ^ (T - 1 - k))
      (fun k => r ^ (T - 1 - k) * (‖C *ᵥ x k‖ + ‖u k‖))
    simp only [hid] at hCS
    rw [← hG] at hCS
    -- first factor: reflected geometric sum
    have hgeo : ∑ k ∈ Finset.range T, (r ^ (T - 1 - k)) ^ 2
        ≤ (1 - ρ)⁻¹ := by
      have h1 : ∀ k, (r ^ (T - 1 - k)) ^ 2 = ρ ^ (T - 1 - k) := by
        intro k
        rw [← pow_mul, mul_comm (T - 1 - k) 2, pow_mul, sq, hrr]
      simp only [h1]
      rw [Finset.sum_range_reflect (fun j => ρ ^ j) T]
      have hpos : 0 < 1 - ρ := by linarith
      have hgs := geom_sum_eq (ne_of_lt hρ1) T
      have heq : (ρ ^ T - 1) / (ρ - 1) = (1 - ρ ^ T) / (1 - ρ) := by
        rw [show (1 - ρ ^ T) = -(ρ ^ T - 1) from by ring,
          show (1 - ρ) = -(ρ - 1) from by ring, neg_div_neg_eq]
      rw [hgs, heq, div_le_iff₀ hpos, inv_mul_cancel₀ (ne_of_gt hpos)]
      nlinarith [pow_pos hρ0 T]
    -- second factor: `ρ^j ≤ 1` and `(a+b)² ≤ 2(a²+b²)`
    have hsq : ∑ k ∈ Finset.range T,
        (r ^ (T - 1 - k) * (‖C *ᵥ x k‖ + ‖u k‖)) ^ 2 ≤ 2 * S := by
      rw [hS, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have h1 : (r ^ (T - 1 - k) * (‖C *ᵥ x k‖ + ‖u k‖)) ^ 2
          = ρ ^ (T - 1 - k) * (‖C *ᵥ x k‖ + ‖u k‖) ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm (T - 1 - k) 2, pow_mul, sq, hrr]
      rw [h1]
      have h2 : ρ ^ (T - 1 - k) ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
      have h3 : (‖C *ᵥ x k‖ + ‖u k‖) ^ 2
          ≤ 2 * (‖C *ᵥ x k‖ ^ 2 + ‖u k‖ ^ 2) := by
        nlinarith [sq_nonneg (‖C *ᵥ x k‖ - ‖u k‖)]
      nlinarith [sq_nonneg (‖C *ᵥ x k‖ + ‖u k‖),
        pow_nonneg hρ0.le (T - 1 - k)]
    calc G ^ 2 ≤ (∑ k ∈ Finset.range T, (r ^ (T - 1 - k)) ^ 2)
          * ∑ k ∈ Finset.range T,
            (r ^ (T - 1 - k) * (‖C *ᵥ x k‖ + ‖u k‖)) ^ 2 := hCS
    _ ≤ (1 - ρ)⁻¹ * (2 * S) := by
        have h4 : 0 ≤ ∑ k ∈ Finset.range T,
            (r ^ (T - 1 - k) * (‖C *ᵥ x k‖ + ‖u k‖)) ^ 2 :=
          Finset.sum_nonneg fun k _ => sq_nonneg _
        exact mul_le_mul hgeo hsq h4 hρinv.le
  -- assemble
  have hsq2 : ‖x T‖ ^ 2 ≤ 2 * (cF * ‖x 0‖) ^ 2 + 2 * (cF * κ) ^ 2
      * G ^ 2 := by
    have h1 : ‖x T‖ ^ 2 ≤ (cF * ‖x 0‖ + cF * κ * G) ^ 2 := by
      have h2 : 0 ≤ ‖x T‖ := norm_nonneg _
      nlinarith
    nlinarith [sq_nonneg (cF * ‖x 0‖ - cF * κ * G)]
  have h5 : 2 * (cF * κ) ^ 2 * G ^ 2
      ≤ 2 * (cF * κ) ^ 2 * ((1 - ρ)⁻¹ * (2 * S)) := by
    refine mul_le_mul_of_nonneg_left hconv ?_
    positivity
  have h6 : (0 : ℝ) ≤ ‖x 0‖ ^ 2 := sq_nonneg _
  nlinarith [sq_nonneg cF, sq_nonneg κ, mul_nonneg (sq_nonneg cF) hS0,
    mul_nonneg (mul_nonneg (sq_nonneg cF) (sq_nonneg κ)) h6,
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg cF) (sq_nonneg κ))
      hρinv.le) h6]

end LinearSystems

/-! ### The terminal bound in the Euclidean norm, with an explicit constant -/

namespace LinearSystems

open Matrix Filter

open scoped Matrix.Norms.Operator

section Euclidean

variable {ι κ σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype σ]

/-- The reflected geometric sum `Σ_{k<T} r^{T−1−k}` is at most `(1 − r)⁻¹`
for `r ∈ [0, 1)`. -/
private lemma sum_range_pow_sub_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (T : ℕ) :
    ∑ k ∈ Finset.range T, r ^ (T - 1 - k) ≤ (1 - r)⁻¹ := by
  rw [Finset.sum_range_reflect (fun j => r ^ j) T, ← tsum_geometric_of_lt_one hr0 hr1]
  exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ fun j _ => pow_nonneg hr0 j

/-- **Terminal bound through output injection** (Euclidean norm, explicit
constant): if `‖(A − LC)ᵏ‖₂ ≤ c_Lλ_Lᵏ` with `λ_L ∈ [0, 1)`, every trajectory
of `x(k+1) = Ax(k) + Bu(k)` satisfies

  `‖x(T)‖ ≤ c_L‖x(0)‖ + c_L√2 max(‖L‖, ‖B‖)/√(1 − λ_L²)
    · (Σ_{k<T} ‖Cx(k)‖² + ‖u(k)‖²)^{1/2}`.

Writing `x⁺ = (A − LC)x + (LCx + Bu)`, variation of constants gives
`x(T) = (A − LC)ᵀx(0) + Σ_{k<T}(A − LC)^{T−1−k}(LCx(k) + Bu(k))`, and
Cauchy–Schwarz bounds the convolution by
`(Σ λ_L^{2(T−1−k)})^{1/2}(Σ (‖Cx(k)‖ + ‖u(k)‖)²)^{1/2}`. -/
theorem norm₂_le_of_injection (A : Matrix ι ι ℝ) (B : Matrix ι σ ℝ) (C : Matrix κ ι ℝ)
    (L : Matrix ι κ ℝ) {cL ρL : ℝ} (hρ0 : 0 ≤ ρL) (hρ1 : ρL < 1)
    (hpow : ∀ k : ℕ, opNorm₂ ((A - L * C) ^ k) ≤ cL * ρL ^ k)
    {x : ℕ → ι → ℝ} {u : ℕ → σ → ℝ} (hx : ∀ k, x (k + 1) = A *ᵥ x k + B *ᵥ u k) (T : ℕ) :
    norm₂ (x T)
      ≤ cL * norm₂ (x 0)
        + cL * Real.sqrt 2 * max (opNorm₂ L) (opNorm₂ B) / Real.sqrt (1 - ρL ^ 2)
          * Real.sqrt (∑ k ∈ Finset.range T, (norm₂ (C *ᵥ x k) ^ 2 + norm₂ (u k) ^ 2)) := by
  set F := A - L * C with hF
  set β := max (opNorm₂ L) (opNorm₂ B) with hβ
  set s : ℕ → ℝ := fun k => norm₂ (C *ᵥ x k) + norm₂ (u k) with hs
  set S := ∑ k ∈ Finset.range T, (norm₂ (C *ᵥ x k) ^ 2 + norm₂ (u k) ^ 2) with hS
  have hcL : 0 ≤ cL := by
    have h0 := (opNorm₂_nonneg (F ^ 0)).trans (hpow 0)
    rwa [pow_zero, mul_one] at h0
  have hβ0 : 0 ≤ β := (opNorm₂_nonneg L).trans (le_max_left _ _)
  have hs0 : ∀ k, 0 ≤ s k := fun k => add_nonneg (norm₂_nonneg _) (norm₂_nonneg _)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => by positivity
  have hρsq0 : 0 ≤ ρL ^ 2 := sq_nonneg ρL
  have hρsq1 : ρL ^ 2 < 1 := by nlinarith
  -- variation of constants on `x⁺ = (A − LC)x + (LCx + Bu)`
  have hrec : ∀ k, x (k + 1) = F *ᵥ x k + (L *ᵥ (C *ᵥ x k) + B *ᵥ u k) := fun k => by
    rw [hx k, hF, sub_mulVec, ← mulVec_mulVec]
    abel
  have hunroll := mulVec_rec_unroll F hrec T
  -- the injected disturbance is at most `β (‖Cx(k)‖ + ‖u(k)‖)`
  have hw : ∀ k, norm₂ (L *ᵥ (C *ᵥ x k) + B *ᵥ u k) ≤ β * s k := fun k => by
    have hL := (norm₂_mulVec_le L (C *ᵥ x k)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _ : opNorm₂ L ≤ β) (norm₂_nonneg _))
    have hB := (norm₂_mulVec_le B (u k)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _ : opNorm₂ B ≤ β) (norm₂_nonneg _))
    calc norm₂ (L *ᵥ (C *ᵥ x k) + B *ᵥ u k)
        ≤ norm₂ (L *ᵥ (C *ᵥ x k)) + norm₂ (B *ᵥ u k) := norm₂_add_le _ _
      _ ≤ β * s k := by rw [hs]; linarith
  -- the free response and the convolution
  have hfree : norm₂ (F ^ T *ᵥ x 0) ≤ cL * norm₂ (x 0) := by
    calc norm₂ (F ^ T *ᵥ x 0) ≤ opNorm₂ (F ^ T) * norm₂ (x 0) := norm₂_mulVec_le _ _
      _ ≤ cL * ρL ^ T * norm₂ (x 0) := mul_le_mul_of_nonneg_right (hpow T) (norm₂_nonneg _)
      _ ≤ cL * norm₂ (x 0) :=
          mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hcL (pow_le_one₀ hρ0 hρ1.le))
            (norm₂_nonneg _)
  set G := ∑ k ∈ Finset.range T, ρL ^ (T - 1 - k) * s k with hG
  have hconv : norm₂ (∑ k ∈ Finset.range T, F ^ (T - 1 - k) *ᵥ (L *ᵥ (C *ᵥ x k) + B *ᵥ u k))
      ≤ cL * β * G := by
    refine (norm₂_sum_le _ _).trans ?_
    rw [hG, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    calc norm₂ (F ^ (T - 1 - k) *ᵥ (L *ᵥ (C *ᵥ x k) + B *ᵥ u k))
        ≤ opNorm₂ (F ^ (T - 1 - k)) * norm₂ (L *ᵥ (C *ᵥ x k) + B *ᵥ u k) :=
          norm₂_mulVec_le _ _
      _ ≤ (cL * ρL ^ (T - 1 - k)) * (β * s k) :=
          mul_le_mul (hpow _) (hw k) (norm₂_nonneg _) (by positivity)
      _ = cL * β * (ρL ^ (T - 1 - k) * s k) := by ring
  -- Cauchy–Schwarz: `G² ≤ (1 − λ_L²)⁻¹ · 2S`
  have hG_sq : G ^ 2 ≤ (1 - ρL ^ 2)⁻¹ * (2 * S) := by
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range T) (fun k => ρL ^ (T - 1 - k)) s
    have hgeo : ∑ k ∈ Finset.range T, (ρL ^ (T - 1 - k)) ^ 2 ≤ (1 - ρL ^ 2)⁻¹ := by
      simp_rw [← pow_mul, mul_comm _ 2, pow_mul]
      exact sum_range_pow_sub_le hρsq0 hρsq1 T
    have hsq : ∑ k ∈ Finset.range T, s k ^ 2 ≤ 2 * S := by
      rw [hS, Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => by
        rw [hs]
        nlinarith [sq_nonneg (norm₂ (C *ᵥ x k) - norm₂ (u k))]
    exact hCS.trans (mul_le_mul hgeo hsq (Finset.sum_nonneg fun k _ => sq_nonneg _)
      (inv_nonneg.mpr (by linarith)))
  have hG_le : G ≤ Real.sqrt 2 / Real.sqrt (1 - ρL ^ 2) * Real.sqrt S := by
    have hG0 : 0 ≤ G := Finset.sum_nonneg fun k _ => mul_nonneg (pow_nonneg hρ0 _) (hs0 k)
    have hroot : Real.sqrt 2 / Real.sqrt (1 - ρL ^ 2) * Real.sqrt S
        = Real.sqrt ((1 - ρL ^ 2)⁻¹ * (2 * S)) := by
      rw [Real.sqrt_mul (inv_nonneg.mpr (by linarith)), Real.sqrt_mul zero_le_two,
        Real.sqrt_inv]
      ring
    rw [hroot]
    exact Real.le_sqrt_of_sq_le hG_sq
  -- assemble
  rw [hunroll]
  calc norm₂ (F ^ T *ᵥ x 0
        + ∑ k ∈ Finset.range T, F ^ (T - 1 - k) *ᵥ (L *ᵥ (C *ᵥ x k) + B *ᵥ u k))
      ≤ cL * norm₂ (x 0) + cL * β * G := (norm₂_add_le _ _).trans (add_le_add hfree hconv)
    _ ≤ cL * norm₂ (x 0) + cL * β * (Real.sqrt 2 / Real.sqrt (1 - ρL ^ 2) * Real.sqrt S) := by
        gcongr
    _ = cL * norm₂ (x 0) + cL * Real.sqrt 2 * β / Real.sqrt (1 - ρL ^ 2) * Real.sqrt S := by
        ring

/-- A non-vacuous instance of the injection bound: `A = 0`, `B = C = L = 0`
(so `A − LC = 0`, with `c_L = 1`, `λ_L = 0`). -/
example (x : ℕ → Fin 1 → ℝ) (u : ℕ → Fin 1 → ℝ)
    (hx : ∀ k, x (k + 1) = (0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ x k
      + (0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ u k) (T : ℕ) :
    norm₂ (x T)
      ≤ 1 * norm₂ (x 0)
        + 1 * Real.sqrt 2 * max (opNorm₂ (0 : Matrix (Fin 1) (Fin 1) ℝ))
            (opNorm₂ (0 : Matrix (Fin 1) (Fin 1) ℝ)) / Real.sqrt (1 - 0 ^ 2)
          * Real.sqrt (∑ k ∈ Finset.range T,
              (norm₂ ((0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ x k) ^ 2 + norm₂ (u k) ^ 2)) :=
  norm₂_le_of_injection 0 0 0 0 le_rfl zero_lt_one (fun k => by
    rcases k with _ | k
    · simp only [pow_zero, mul_one]
      exact opNorm₂_le_of_forall _ zero_le_one fun y => by rw [one_mulVec, one_mul]
    · rw [Matrix.zero_mul, sub_zero, zero_pow (Nat.succ_ne_zero k), zero_pow (Nat.succ_ne_zero k),
        mul_zero]
      exact opNorm₂_le_of_forall _ le_rfl fun y => by simp [norm₂]) hx T

end Euclidean

end LinearSystems
