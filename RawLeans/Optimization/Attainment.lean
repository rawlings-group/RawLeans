import Mathlib
import RawLeans.Matrix.Pseudoinverse
import RawLeans.Optimization.QuadraticMin
import RawLeans.Matrix.SchurComplementPSD
set_option linter.style.header false

namespace Optimization

/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/

/-
Attainment for a nonnegative quadratic composed with an affine map --- the
content of `prop:exist` in `papers/tvkf/general_S.tex`.

The note's argument: "the objective is the quadratic ... in the finitely many
variables `(e(0), ω(0), ..., ω(T-1))`, and it is a sum of nonnegative terms,
hence bounded below by `0`.  By Prop. 5 a convex quadratic attains its infimum
if and only if the linear term lies in the range of the Hessian, which for a
convex quadratic bounded below always holds."

Both halves are already here: `quadmin_iff` is Prop. 5, and `range_of_bddBelow`
is "which for a convex quadratic bounded below always holds".  What this file
adds is the composition: an objective presented as `q_W(Lt + b)` with `W ≥ 0`
has Hessian `L'WL` and linear term `L'Wb`, is nonnegative and so bounded below,
and therefore attains.  Presenting the objective in that shape is all a caller
has to do.

Nothing here is specific to this paper.
-/

open Matrix

variable {m N : Type*} [Fintype m] [DecidableEq m] [Fintype N] [DecidableEq N]

/-- `vecMul` as a `mulVec` by the transpose, the form the adjoint steps use. -/
lemma vecMul_eq_transpose_mulVec {d : Type*} [Fintype d] [DecidableEq d]
    {m : Type*} [Fintype m] [DecidableEq m] (M : Matrix d m ℝ) (ξ : d → ℝ) :
    Matrix.vecMul ξ M = Mᵀ *ᵥ ξ := by
  rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose]

/-- `q_W(z) = ½z'Wz`. -/
noncomputable def qform (W : Matrix m m ℝ) (z : m → ℝ) : ℝ := (1/2) * (z ⬝ᵥ W *ᵥ z)

lemma qform_nonneg {W : Matrix m m ℝ} (hWp : W.PosSemidef) (z : m → ℝ) :
    0 ≤ qform W z := by
  have := hWp.dotProduct_mulVec_nonneg z
  simp only [star_trivial] at this
  simp only [qform]
  linarith

/-- The composition with an affine map, expanded. -/
lemma qform_affine (W : Matrix m m ℝ) (hW : Wᵀ = W) (L : Matrix m N ℝ)
    (b : m → ℝ) (t : N → ℝ) :
    qform W (L *ᵥ t + b)
      = Vq (Lᵀ * W * L) (Lᵀ *ᵥ (W *ᵥ b)) t + qform W b := by
  have hcross : t ⬝ᵥ (Lᵀ *ᵥ (W *ᵥ b)) = (L *ᵥ t) ⬝ᵥ W *ᵥ b := by
    rw [dotProduct_mulVec_eq, Matrix.transpose_transpose]
  have hquad : t ⬝ᵥ (Lᵀ * W * L) *ᵥ t = (L *ᵥ t) ⬝ᵥ W *ᵥ (L *ᵥ t) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      dotProduct_mulVec_eq, Matrix.transpose_transpose]
  have hsym : b ⬝ᵥ W *ᵥ (L *ᵥ t) = (L *ᵥ t) ⬝ᵥ W *ᵥ b := (isHermitian_of_transpose hW).dotProduct_mulVec_comm b (L *ᵥ t)
  simp only [qform, Vq, Matrix.mulVec_add, dotProduct_add, add_dotProduct]
  rw [hquad, hcross, hsym]
  ring

/-- **`prop:exist`, the attainment.**  A nonnegative quadratic composed with an
affine map attains its infimum.  No condition on `W` beyond `≥ 0`, which is
where the paper's "whatever `S ≥ 0` and `Σ₀ ≥ 0` are" comes from. -/
theorem exists_min_qform_affine {W : Matrix m m ℝ} (hW : Wᵀ = W)
    (hWp : W.PosSemidef) (L : Matrix m N ℝ) (b : m → ℝ) :
    ∃ t₀ : N → ℝ, ∀ t, qform W (L *ᵥ t₀ + b) ≤ qform W (L *ᵥ t + b) := by
  set D : Matrix N N ℝ := Lᵀ * W * L with hD
  set d : N → ℝ := Lᵀ *ᵥ (W *ᵥ b) with hd
  have hDsym : Dᵀ = D := by
    rw [hD, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hW]
    rw [Matrix.mul_assoc]
  have hDp : D.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_of_transpose hDsym) fun t => ?_
    have hq : t ⬝ᵥ D *ᵥ t = (L *ᵥ t) ⬝ᵥ W *ᵥ (L *ᵥ t) := by
      rw [hD, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        dotProduct_mulVec_eq, Matrix.transpose_transpose]
    have := hWp.dotProduct_mulVec_nonneg (L *ᵥ t)
    simp only [star_trivial] at this ⊢
    rw [hq]
    exact this
  -- bounded below, because the objective is nonnegative
  have hbdd : ∀ t : N → ℝ, -qform W b ≤ Vq D d t := by
    intro t
    have h1 := qform_nonneg hWp (L *ᵥ t + b)
    rw [qform_affine W hW L b t] at h1
    linarith
  obtain ⟨z, hz⟩ := range_of_bddBelow hDsym hbdd
  obtain ⟨t₀, ht₀⟩ := (quadmin_iff (D := D) (d := d) hDsym).2 ⟨hDp, z, hz⟩
  refine ⟨t₀, fun t => ?_⟩
  rw [qform_affine W hW L b t₀, qform_affine W hW L b t]
  exact add_le_add (ht₀ t) le_rfl

end Optimization
