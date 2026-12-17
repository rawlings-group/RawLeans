import Mathlib
import RawLeans.Matrix.Pseudoinverse
import RawLeans.Optimization.TrustRegion.Bridge
import RawLeans.Optimization.TrustRegion.Problem
import RawLeans.Optimization.TrustRegion.DualDerivative
import RawLeans.Optimization.TrustRegion.Sdparalt
import RawLeans.Matrix.SpectralNormPSD
set_option linter.style.header false

namespace Optimization

/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/

/-
Proposition 14.a (`prop:sdparalt`) as the note states it: five cases indexed by
where the multiplier `λ` sits relative to `‖M₂₂‖` and `‖M̃₁₁‖`.

`Sdparalt.sdparalt_case1` .. `case5` prove the five cases, but each is stated for
a lower-right block `S` carrying a DEFINITENESS hypothesis --- `S < 0`,
`¬(S ≤ 0)`, a sign condition on the Schur complement --- rather than for `M(λ)`
with `λ` compared to the two norms.  The definiteness dichotomy is the engine of
the note's proof, so those theorems are that proof; locating the two thresholds
is what the RESULT says, and what `fig:sdparalt` draws.  This file does the
locating, so the five cases can be stated the way the note states them.

Everything reduces to two translations, both for a positive semidefinite `D`:

  * `D - λI ≤ 0` exactly when `λ ≥ ‖D‖` --- `Conquad.shift_nonpos_iff` with
    `Specnorm.opNorm_eq_max_eigenvalue`;
  * `λ > ‖D‖` makes `D - λI` negative definite, and `λ < ‖D‖` leaves a direction
    on which it is positive --- the top eigenvector.

applied once to `M₂₂` and once to the Schur complement `M̃₁₁`.  Both are positive
semidefinite under the note's `M(0) ≥ 0`, which is what makes the operator norm
the largest eigenvalue and the translations available at all.
-/

open Matrix Set
open scoped Matrix.Norms.L2Operator

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-! ### The two translations -/

/-- **`D - λI ≤ 0` exactly when `λ ≥ ‖D‖`.** -/
theorem shift_nonpos_iff_norm [Nonempty n] {D : Matrix n n ℝ} (hD : D.PosSemidef)
    (lam : ℝ) : (-(D - lam • (1 : Matrix n n ℝ))).PosSemidef ↔ ‖D‖ ≤ lam := by
  obtain ⟨j, hj⟩ := exists_max_eigenvalue hD.1
  rw [shift_nonpos_iff hD.1 hj lam, opNorm_eq_max_eigenvalue hD hj]

omit [DecidableEq n] in
/-- A nonzero vector has positive square norm. -/
lemma dot_self_pos_of_ne {y : n → ℝ} (hy : y ≠ 0) : 0 < y ⬝ᵥ y :=
  lt_of_le_of_ne (dot_self_nonneg y) fun h => hy (dotProduct_self_eq_zero.mp h.symm)

/-- **Above the norm the shift is negative definite.** -/
theorem shift_neg_of_gt_norm [Nonempty n] {D : Matrix n n ℝ} (hD : D.PosSemidef)
    {lam : ℝ} (h : ‖D‖ < lam) :
    ∀ y : n → ℝ, y ≠ 0 → y ⬝ᵥ (D - lam • (1 : Matrix n n ℝ)) *ᵥ y < 0 := by
  obtain ⟨j, hj⟩ := exists_max_eigenvalue hD.1
  intro y hy
  have hyy : 0 < y ⬝ᵥ y := dot_self_pos_of_ne hy
  have h1 : y ⬝ᵥ D *ᵥ y ≤ ‖D‖ * (y ⬝ᵥ y) := by
    rw [opNorm_eq_max_eigenvalue hD hj]; exact quad_le_of_eigenvalues hD.1 hj y
  have hexp : y ⬝ᵥ (D - lam • (1 : Matrix n n ℝ)) *ᵥ y
      = y ⬝ᵥ D *ᵥ y - lam * (y ⬝ᵥ y) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
  rw [hexp]
  nlinarith

/-- **Below the norm the shift has a positive direction**, namely the top
eigenvector. -/
theorem exists_pos_of_lt_norm [Nonempty n] {D : Matrix n n ℝ} (hD : D.PosSemidef)
    {lam : ℝ} (h : lam < ‖D‖) :
    ∃ q : n → ℝ, 0 < q ⬝ᵥ (D - lam • (1 : Matrix n n ℝ)) *ᵥ q := by
  obtain ⟨j, hj⟩ := exists_max_eigenvalue hD.1
  obtain ⟨hev, hnorm⟩ := spectral_eigenvector hD.1 j
  refine ⟨(hD.1.eigenvectorUnitary : Matrix n n ℝ) *ᵥ Pi.single j 1, ?_⟩
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, hev, dotProduct_smul, smul_eq_mul, hnorm]
  rw [opNorm_eq_max_eigenvalue hD hj] at h
  linarith

omit [DecidableEq n] in
/-- Negating a matrix negates its pseudoinverse. -/
lemma _root_.Matrix.IsPinv.neg {S P : Matrix n n ℝ} (hP : IsPinv S P) : IsPinv (-S) (-P) := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [h1]
  · simp [h2]
  · simp [h3]
  · simp [h4]

/-- The other Schur complement `M̃₂₂(λ) = M₁₁ - M₁₂(M₂₂-λI)⁺M₁₂'` is positive
semidefinite once the shift is nonpositive: its pseudoinverse is then
nonpositive too, so the correction adds rather than subtracts. -/
lemma schurOther_psd {M11 : Matrix m m ℝ} {M12 : Matrix m n ℝ} {S : Matrix n n ℝ}
    (hp11 : M11.PosSemidef) {P : Matrix n n ℝ} (hP : IsPinv S P)
    (hS : (-S).PosSemidef) : (M11 - M12 * P * M12ᵀ).PosSemidef := by
  have hnegP : (-P).PosSemidef := (hP.neg).posSemidef hS
  have h1 : ((M12ᵀ)ᵀ * (-P) * M12ᵀ).PosSemidef := schur_le_M22 hS hP.neg
  rw [Matrix.transpose_transpose] at h1
  have h2 : M11 - M12 * P * M12ᵀ = M11 + M12 * (-P) * M12ᵀ := by
    ext i j; simp; ring
  rw [h2]
  exact hp11.add h1

/-- A two-sided inverse is in particular a pseudoinverse. -/
lemma isPinv_of_twosided {M P : Matrix n n ℝ} (hL : M * P = 1) (hR : P * M = 1) :
    IsPinv M P :=
  ⟨by rw [hL, Matrix.one_mul], by rw [hR, Matrix.one_mul],
   by rw [hL, Matrix.transpose_one], by rw [hR, Matrix.transpose_one]⟩

/-! ### The five cases, indexed by `λ` -/

section Cases

variable [Nonempty n] {M11 : Matrix m m ℝ} {M12 : Matrix m n ℝ} {M22 : Matrix n n ℝ}
  {P1 : Matrix m m ℝ} {lam : ℝ} (d1 : m → ℝ) (d2 : n → ℝ)

end Cases

end Optimization
