import Mathlib
import RawLeans.Matrix.Pseudoinverse
import RawLeans.Optimization.Attainment
import RawLeans.Optimization.QuadraticMin
set_option linter.style.header false

namespace Matrix

open Optimization

/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/

/-
Completing the square in one block of an affine argument.

`lem:corr` and `lem:reduce` of `papers/tvkf/general_S.tex` both say "completing
the square in `δ`", and mean this: a quadratic `q_W` composed with an affine map
`z ↦ Lz + b` splits into a quadratic in `z` centred at the minimiser plus a
remainder in `b` alone, the remainder being the Schur complement.  The
hypothesis is that the Hessian `L'WL` is invertible, which for `lem:reduce` is
`posDef_inpGram`.

Nothing is new here: `qform_affine` already expands the composition, and
`Vq_expand` --- the exact second-order expansion, which needs no calculus --- is
the completion of the square.  What this file adds is the CENTRE and the
REMAINDER as matrices, `affMin` and `schurWeight`, since `lem:reduce` reads the
first as a feedback `F̃` and factors the second as `C̃'C̃`.

Nothing here is specific to this paper.
-/

open Matrix

variable {m N : Type*} [Fintype m] [DecidableEq m] [Fintype N] [DecidableEq N]

/-- The Hessian in the affine variable. -/
def affHess (W : Matrix m m ℝ) (L : Matrix m N ℝ) : Matrix N N ℝ := Lᵀ * W * L

/-- The centre: the minimiser of `z ↦ q_W(Lz + b)`, as a linear function of
`b`.  `lem:reduce` reads it as the feedback `δ = F̃e`. -/
noncomputable def affMin (W : Matrix m m ℝ) (L : Matrix m N ℝ) (b : m → ℝ) : N → ℝ :=
  -((affHess W L)⁻¹ *ᵥ (Lᵀ *ᵥ (W *ᵥ b)))

/-- The remainder: the Schur complement of the Hessian in `W`.  `lem:reduce`
calls it `Θ`. -/
noncomputable def schurWeight (W : Matrix m m ℝ) (L : Matrix m N ℝ) : Matrix m m ℝ :=
  W - W * L * (affHess W L)⁻¹ * Lᵀ * W

lemma affHess_transpose (hW : Wᵀ = W) (L : Matrix m N ℝ) :
    (affHess W L)ᵀ = affHess W L := by
  rw [affHess]
  simp [Matrix.transpose_mul, hW, Matrix.mul_assoc]

/-- `Hz* + c = 0`, the first-order condition, which is where invertibility of
the Hessian is used and the only place it is. -/
lemma affHess_mulVec_affMin {W : Matrix m m ℝ} {L : Matrix m N ℝ}
    (hH : IsUnit (affHess W L).det) (b : m → ℝ) :
    affHess W L *ᵥ affMin W L b + Lᵀ *ᵥ (W *ᵥ b) = 0 := by
  rw [affMin, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hH,
    Matrix.one_mulVec]
  abel

/-- **Completing the square.**  `q_W(Lz + b) = q_H(z - z⁰) + ½b'Θb`, with `z⁰`
the centre and `Θ` the Schur complement.  The second term does not depend on
`z`, which is what "the square is completed" means. -/
theorem qform_affine_square {W : Matrix m m ℝ} (hW : Wᵀ = W) (L : Matrix m N ℝ)
    (hH : IsUnit (affHess W L).det) (b : m → ℝ) (z : N → ℝ) :
    qform W (L *ᵥ z + b)
      = qform (affHess W L) (z - affMin W L b) + (1/2) * (b ⬝ᵥ schurWeight W L *ᵥ b) := by
  have hHdef : affHess W L = Lᵀ * W * L := rfl
  set c : N → ℝ := Lᵀ *ᵥ (W *ᵥ b) with hc
  set z₀ := affMin W L b with hz₀
  have hHsym : (affHess W L)ᵀ = affHess W L := affHess_transpose hW L
  have hfoc : affHess W L *ᵥ z₀ + c = 0 := affHess_mulVec_affMin hH b
  -- the exact expansion about the centre, and its value there
  have hexp : Vq (affHess W L) c z
      = Vq (affHess W L) c z₀ + (1/2) * ((z - z₀) ⬝ᵥ affHess W L *ᵥ (z - z₀)) := by
    rw [Vq_expand (d := c) hHsym z₀ z, hfoc, dotProduct_zero]
    ring
  have hval : Vq (affHess W L) c z₀ = (1/2) * (z₀ ⬝ᵥ c) := quadmin_value hfoc
  -- the remainder, written on `b` alone
  have hschur : b ⬝ᵥ schurWeight W L *ᵥ b
      = b ⬝ᵥ W *ᵥ b - c ⬝ᵥ (affHess W L)⁻¹ *ᵥ c := by
    rw [schurWeight, Matrix.sub_mulVec, dotProduct_sub]
    congr 1
    have hL : (W * L * (affHess W L)⁻¹ * Lᵀ * W) *ᵥ b
        = W *ᵥ (L *ᵥ ((affHess W L)⁻¹ *ᵥ (Lᵀ *ᵥ (W *ᵥ b)))) := by
      simp only [← Matrix.mulVec_mulVec]
    rw [hL, dotProduct_mulVec_eq W b, hW,
      dotProduct_mulVec_eq L (W *ᵥ b), ← hc]
  have hz₀c : z₀ ⬝ᵥ c = -(c ⬝ᵥ (affHess W L)⁻¹ *ᵥ c) := by
    rw [hz₀, affMin, ← hc, neg_dotProduct, dotProduct_comm]
  rw [qform_affine W hW L b z, ← hHdef, hexp, hval, hschur, hz₀c]
  simp only [qform]
  ring

/-- The remainder is symmetric. -/
lemma schurWeight_transpose (hW : Wᵀ = W) (L : Matrix m N ℝ) :
    (schurWeight W L)ᵀ = schurWeight W L := by
  have hinv : ((affHess W L)⁻¹)ᵀ = (affHess W L)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, affHess_transpose hW]
  rw [schurWeight]
  simp [Matrix.transpose_mul, hW, hinv, Matrix.mul_assoc, Matrix.transpose_sub]

/-- **`Θ ≥ 0`.**  At `z = z⁰` the first term of the completed square vanishes,
so `½b'Θb` is the value of a nonnegative quadratic.  This is what lets
`lem:reduce` write `Θ = C̃'C̃`. -/
theorem schurWeight_posSemidef {W : Matrix m m ℝ} (hW : Wᵀ = W) (hWp : W.PosSemidef)
    (L : Matrix m N ℝ) (hH : IsUnit (affHess W L).det) :
    (schurWeight W L).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_of_transpose (schurWeight_transpose hW L)) fun b => ?_
  have h := qform_affine_square hW L hH b (affMin W L b)
  rw [sub_self] at h
  have hzero : qform (affHess W L) (0 : N → ℝ) = 0 := by simp [qform]
  rw [hzero, zero_add] at h
  have hnn : 0 ≤ qform W (L *ᵥ affMin W L b + b) := qform_nonneg hWp _
  simp only [star_trivial]
  linarith [h ▸ hnn]

/-- **The centre is a matrix in `b`.**  Where `b = Me` --- `lem:reduce`'s stage
cost, with `e` the state --- the minimiser is a linear feedback, and reading it
as a matrix is what lets the reduced dynamics be written down.  Same point as
`Λ` in `lem:compress`: a minimiser is a function until the normal equations
make it a matrix. -/
lemma affMin_mulVec {k : Type*} [Fintype k] [DecidableEq k]
    (W : Matrix m m ℝ) (L : Matrix m N ℝ) (M : Matrix m k ℝ) (e : k → ℝ) :
    affMin W L (M *ᵥ e) = (-((affHess W L)⁻¹ * Lᵀ * W * M)) *ᵥ e := by
  rw [affMin, Matrix.neg_mulVec]
  congr 1
  simp only [← Matrix.mulVec_mulVec]

end Matrix
