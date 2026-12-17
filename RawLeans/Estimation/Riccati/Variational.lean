/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/
import RawLeans.Estimation.Riccati.Update
import RawLeans.Matrix.Loewner

/-!
# The decrease of a quadratic form under the measurement update

One measurement update removes exactly the `S⁻¹`-energy of the innovation
direction,

`x'Σx − x'U(Σ)x = (CΣx)' S(Σ)⁻¹ (CΣx)` (`quadForm_sub_measUpdate_eq`),

and Cauchy–Schwarz for the PSD form `S(Σ)⁻¹` bounds that decrease below in
every output direction `b ≠ 0` (`measUpdate_quadForm_le_sub`):

`x'U(Σ)x ≤ x'Σx − (b'CΣx)² / (b'S(Σ)b)`.
-/

namespace Estimation

open Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {C : Matrix κ ι ℝ} {R : Matrix κ κ ℝ} {Sg : Matrix ι ι ℝ}

omit [DecidableEq ι] in
/-- **The exact decrease**: `quadForm Σ x − quadForm U(Σ) x =
quadForm S⁻¹ (CΣx)`. -/
lemma quadForm_sub_measUpdate_eq (hSg : Sg.PosSemidef) (x : ι → ℝ) :
    quadForm Sg x - quadForm (measUpdate C R Sg) x
      = quadForm (innovCov C R Sg)⁻¹ (C *ᵥ (Sg *ᵥ x)) := by
  have h1 : quadForm Sg x - quadForm (measUpdate C R Sg) x
      = quadForm (Sg - measUpdate C R Sg) x := by
    rw [quadForm_sub_left]
  rw [h1, sub_measUpdate_eq]
  have h2 : (Sg * Cᵀ * (innovCov C R Sg)⁻¹ * (C * Sg)) *ᵥ x
      = (Sg * Cᵀ) *ᵥ ((innovCov C R Sg)⁻¹ *ᵥ (C *ᵥ (Sg *ᵥ x))) := by
    simp only [← Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [quadForm, h2, dotProduct_mulVec_eq, Matrix.transpose_mul,
    Matrix.transpose_transpose, (Matrix.isHermitian_iff_isSymm.mp hSg.1).eq]
  rw [show (C * Sg) *ᵥ x = C *ᵥ (Sg *ᵥ x) from
    (Matrix.mulVec_mulVec _ _ _).symm]
  rfl

omit [DecidableEq ι] in
/-- **The innovation-decrease bound**: for every output direction
`b ≠ 0`,
`quadForm U(Σ) x ≤ quadForm Σ x − (b⬝(CΣx))²/(quadForm S b)`. -/
theorem measUpdate_quadForm_le_sub (hR : R.PosDef) (hSg : Sg.PosSemidef)
    (x : ι → ℝ) {b : κ → ℝ} (hb : b ≠ 0) :
    quadForm (measUpdate C R Sg) x
      ≤ quadForm Sg x
        - (b ⬝ᵥ (C *ᵥ (Sg *ᵥ x))) ^ 2
            / quadForm (innovCov C R Sg) b := by
  have hSb : 0 < quadForm (innovCov C R Sg) b :=
    (innovCov_posDef hR hSg).quadForm_pos hb
  have hdec := quadForm_sub_measUpdate_eq (C := C) (R := R) hSg x
  set r := C *ᵥ (Sg *ᵥ x) with hr
  -- Cauchy–Schwarz: (b⬝r)² ≤ (quadForm S b)(quadForm S⁻¹ r)
  have hcs : (b ⬝ᵥ r) ^ 2
      ≤ quadForm (innovCov C R Sg) b * quadForm (innovCov C R Sg)⁻¹ r := by
    have h := PosSemidef.sq_dotProduct_mulVec_le
      ((innovCov_posDef (C := C) hR hSg).inv.posSemidef)
      (innovCov C R Sg *ᵥ b) r
    have h1 : r ⬝ᵥ ((innovCov C R Sg)⁻¹ *ᵥ (innovCov C R Sg *ᵥ b))
        = r ⬝ᵥ b := by
      rw [Matrix.mulVec_mulVec, innovCov_inv_mul hR hSg,
        Matrix.one_mulVec]
    have h2 : quadForm (innovCov C R Sg)⁻¹ (innovCov C R Sg *ᵥ b)
        = quadForm (innovCov C R Sg) b := by
      rw [quadForm_mulVec, innovCov_transpose hR hSg,
        innovCov_mul_inv hR hSg, Matrix.one_mul]
    rw [h1, h2] at h
    calc (b ⬝ᵥ r) ^ 2 = (r ⬝ᵥ b) ^ 2 := by rw [dotProduct_comm]
    _ ≤ quadForm (innovCov C R Sg)⁻¹ r * quadForm (innovCov C R Sg) b := h
    _ = quadForm (innovCov C R Sg) b * quadForm (innovCov C R Sg)⁻¹ r :=
        mul_comm _ _
  have hfloor : (b ⬝ᵥ r) ^ 2 / quadForm (innovCov C R Sg) b
      ≤ quadForm (innovCov C R Sg)⁻¹ r := by
    rw [div_le_iff₀ hSb]
    calc (b ⬝ᵥ r) ^ 2
        ≤ quadForm (innovCov C R Sg) b * quadForm (innovCov C R Sg)⁻¹ r :=
          hcs
    _ = quadForm (innovCov C R Sg)⁻¹ r * quadForm (innovCov C R Sg) b := by
          ring
  linarith [hdec, hfloor]

end Estimation
