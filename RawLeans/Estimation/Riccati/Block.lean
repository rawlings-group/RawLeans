/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/
import RawLeans.Estimation.Riccati.Update
import RawLeans.Matrix.Loewner
import RawLeans.Matrix.Block

/-!
# The filter Riccati map on a block upper triangular system

Over a sum index `ι₁ ⊕ ι₂`, let `A = [A₁ A₁₂; 0 A₂]` be block upper
triangular and let the process noise not reach the second block,
`(Q_w)₂₂ = 0` (the structure of a Kalman decomposition). Then:

* the update preserves positive definiteness of the `(2,2)` block
  (`measUpdate_toBlocks₂₂_posDef`); the block alone drives the conclusion,
  with no positive definiteness of the whole covariance;
* the `(2,2)` block of one step is the `A₂`-congruence of the updated block,
  `R(Σ)₂₂ = A₂ U(Σ)₂₂ A₂ᵀ` (`riccatiStep_toBlocks₂₂`), so positivity of the
  block propagates when `A₂` is nonsingular;
* its inverse, the information of the second block, runs backwards through
  `A₂⁻¹`: `(R(Σ)₂₂)⁻¹ = A₂⁻ᵀ (U(Σ)₂₂)⁻¹ A₂⁻¹`, and the update increases it,
  `(U(Σ)₂₂)⁻¹ − (Σ₂₂)⁻¹ ⪰ 0`.
-/

namespace Estimation

open Matrix

variable {ι₁ ι₂ κ : Type*} [Fintype ι₁] [DecidableEq ι₁]
  [Fintype ι₂] [DecidableEq ι₂] [Fintype κ] [DecidableEq κ]

/-! ### Block positivity is preserved by the update -/

omit [DecidableEq ι₁] [DecidableEq ι₂] in
/-- The update preserves a positive definite `(2,2)` block:
`Σ|₂₂ ≻ 0 ⇒ U(Σ)|₂₂ ≻ 0` — the
diagonal sub-block alone drives the conclusion. -/
lemma measUpdate_toBlocks₂₂_posDef {C : Matrix κ (ι₁ ⊕ ι₂) ℝ}
    {R : Matrix κ κ ℝ} {Sg : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ}
    (hR : R.PosDef) (hSg : Sg.PosSemidef)
    (h22 : Sg.toBlocks₂₂.PosDef) :
    (measUpdate C R Sg).toBlocks₂₂.PosDef := by
  have hU := measUpdate_posSemidef (C := C) hR hSg
  have hU22 : (measUpdate C R Sg).toBlocks₂₂.PosSemidef :=
    hU.submatrix Sum.inr
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hU22.1 fun v hv => ?_
  rcases lt_or_eq_of_le (hU22.quadForm_nonneg v) with h | h
  · exact h
  · exfalso
    have hker : measUpdate C R Sg *ᵥ Sum.elim (0 : ι₁ → ℝ) v = 0 :=
      (hU.dotProduct_mulVec_zero_iff _).mp
        (show quadForm _ (Sum.elim 0 v) = 0 by rw [quadForm_sumElim_zero_left]; exact h.symm)
    have hSgker : Sg *ᵥ Sum.elim (0 : ι₁ → ℝ) v = 0 :=
      (measUpdate_mulVec_eq_zero_iff hR hSg).mp hker
    have hq : quadForm Sg.toBlocks₂₂ v = 0 := by
      rw [← quadForm_sumElim_zero_left, quadForm, hSgker, dotProduct_zero]
    exact absurd hq (ne_of_gt (h22.quadForm_pos hv))

/-! ### The `(2,2)` step identity and the information recursion -/

variable {C : Matrix κ (ι₁ ⊕ ι₂) ℝ} {R : Matrix κ κ ℝ}
variable {A₁ : Matrix ι₁ ι₁ ℝ} {A₁₂ : Matrix ι₁ ι₂ ℝ}
variable {A₂ : Matrix ι₂ ι₂ ℝ}
variable {Qw Sg : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ}

omit [DecidableEq ι₁] [DecidableEq ι₂] in
/-- **The `(2,2)`-block identity**:
`R(Σ)|₂₂ = A₂·U(Σ)|₂₂·A₂ᵀ`, valid for every `Σ ⪰ 0`. -/
theorem riccatiStep_toBlocks₂₂ (hQw : Qw.toBlocks₂₂ = 0) :
    (riccatiStep C R (Matrix.fromBlocks A₁ A₁₂ 0 A₂) Qw Sg).toBlocks₂₂
      = A₂ * (measUpdate C R Sg).toBlocks₂₂ * A₂ᵀ := by
  unfold riccatiStep
  rw [Matrix.toBlocks₂₂_add, hQw, add_zero, Matrix.toBlocks₂₂_fromBlocks_zero₂₁_mul_mul_transpose]

omit [DecidableEq ι₁] in
/-- Block positivity propagates along the recursion
`Σ|₂₂ ≻ 0` and `A₂` nonsingular give
`R(Σ)|₂₂ ≻ 0`. -/
theorem riccatiStep_toBlocks₂₂_posDef (hR : R.PosDef) (hSg : Sg.PosSemidef)
    (h22 : Sg.toBlocks₂₂.PosDef) (hQw : Qw.toBlocks₂₂ = 0)
    (hA₂ : IsUnit A₂.det) :
    (riccatiStep C R (Matrix.fromBlocks A₁ A₁₂ 0 A₂) Qw Sg).toBlocks₂₂.PosDef := by
  rw [riccatiStep_toBlocks₂₂ hQw]
  have hU22 := measUpdate_toBlocks₂₂_posDef (C := C) hR hSg h22
  have hherm : (A₂ * (measUpdate C R Sg).toBlocks₂₂ * A₂ᵀ).IsHermitian := by
    have h := hU22.posSemidef.mul_mul_conjTranspose_same A₂
    rw [show A₂ᴴ = A₂ᵀ from
      Matrix.conjTranspose_eq_transpose_of_trivial _] at h
    exact h.1
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun v hv => ?_
  have hAv : A₂ᵀ *ᵥ v ≠ 0 := by
    intro h0
    apply hv
    have h1 := congrArg (fun w => (A₂ᵀ)⁻¹ *ᵥ w) h0
    simp only [Matrix.mulVec_mulVec, Matrix.mulVec_zero] at h1
    rwa [Matrix.nonsing_inv_mul _ (by rwa [Matrix.det_transpose]),
      Matrix.one_mulVec] at h1
  have hq : quadForm (measUpdate C R Sg).toBlocks₂₂ (A₂ᵀ *ᵥ v)
      = quadForm (A₂ * (measUpdate C R Sg).toBlocks₂₂ * A₂ᵀ) v := by
    rw [quadForm_mulVec, Matrix.transpose_transpose]
  change 0 < quadForm (A₂ * (measUpdate C R Sg).toBlocks₂₂ * A₂ᵀ) v
  rw [← hq]
  exact hU22.quadForm_pos hAv

omit [DecidableEq ι₁] in
/-- **The information recursion**: the `(2,2)`-block information
reverses through `A₂⁻¹`:
`(R(Σ)|₂₂)⁻¹ = A₂⁻ᵀ·(U(Σ)|₂₂)⁻¹·A₂⁻¹`. -/
theorem inv_toBlocks₂₂_riccatiStep
    (hQw : Qw.toBlocks₂₂ = 0) :
    ((riccatiStep C R (Matrix.fromBlocks A₁ A₁₂ 0 A₂) Qw Sg).toBlocks₂₂)⁻¹
      = (A₂⁻¹)ᵀ * ((measUpdate C R Sg).toBlocks₂₂)⁻¹ * A₂⁻¹ := by
  rw [riccatiStep_toBlocks₂₂ hQw, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    Matrix.transpose_nonsing_inv, Matrix.mul_assoc]

omit [DecidableEq ι₁] in
/-- **The information increment is PSD** (`Ŵ := (U(Σ)|₂₂)⁻¹ − (Σ|₂₂)⁻¹ ⪰ 0`): the
update contracts the block, so its information grows. -/
theorem posSemidef_inv_toBlocks₂₂_measUpdate_sub (hR : R.PosDef) (hSg : Sg.PosSemidef)
    (h22 : Sg.toBlocks₂₂.PosDef) :
    ((((measUpdate C R Sg).toBlocks₂₂)⁻¹ : Matrix ι₂ ι₂ ℝ)
      - (Sg.toBlocks₂₂)⁻¹).PosSemidef := by
  have hU22 := measUpdate_toBlocks₂₂_posDef (C := C) hR hSg h22
  have hcontr : (Sg.toBlocks₂₂ - (measUpdate C R Sg).toBlocks₂₂).PosSemidef := by
    rw [← Matrix.toBlocks₂₂_sub]
    exact (sub_measUpdate_posSemidef hR hSg).submatrix Sum.inr
  exact PosDef.posSemidef_inv_sub_inv hU22 h22 hcontr

end Estimation
