import Mathlib
import RawLeans.Matrix.Pseudoinverse
set_option linter.style.header false

namespace Matrix

/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/

/-
The Moore-Penrose pseudoinverse, which Mathlib does not have.

Predicate first: `IsPinv A X` says `X` satisfies the four Penrose conditions for
`A`.  The predicate is RawLeans' `Matrix.IsPinv`, with its uniqueness
theorem `Matrix.IsPinv.unique`; this file adds to it.  Uniqueness follows from those alone, with no existence assumption, so
every statement of the note that mentions `A⁺` can be rendered as "for any `X`
with `IsPinv A X`" and proved outright.  Existence is needed only to know the
class is nonempty.
-/

open Matrix

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

namespace IsPinv

variable {A : Matrix m n ℝ} {X Y : Matrix n m ℝ}

/-- Any two pseudoinverses agree on `X * A`. -/
theorem xa_eq (hX : IsPinv A X) (hY : IsPinv A Y) : X * A = Y * A := by
  calc X * A = (X * A)ᵀ := hX.xa_symm.symm
    _ = Aᵀ * Xᵀ := by rw [transpose_mul]
    _ = (A * Y * A)ᵀ * Xᵀ := by rw [hY.left]
    _ = (Y * A)ᵀ * (X * A)ᵀ := by
          simp only [transpose_mul, Matrix.mul_assoc]
    _ = (Y * A) * (X * A) := by rw [hY.xa_symm, hX.xa_symm]
    _ = Y * (A * X * A) := by simp only [Matrix.mul_assoc]
    _ = Y * A := by rw [hX.left]

/-- Any two pseudoinverses agree on `A * X`. -/
theorem ax_eq (hX : IsPinv A X) (hY : IsPinv A Y) : A * X = A * Y := by
  calc A * X = (A * X)ᵀ := hX.ax_symm.symm
    _ = Xᵀ * Aᵀ := by rw [transpose_mul]
    _ = Xᵀ * (A * Y * A)ᵀ := by rw [hY.left]
    _ = (A * X)ᵀ * (A * Y)ᵀ := by
          simp only [transpose_mul, Matrix.mul_assoc]
    _ = (A * X) * (A * Y) := by rw [hX.ax_symm, hY.ax_symm]
    _ = A * (X * A) * Y := by simp only [Matrix.mul_assoc]
    _ = A * (Y * A) * Y := by rw [hX.xa_eq hY]
    _ = A * (Y * A * Y) := by simp only [Matrix.mul_assoc]
    _ = A * Y := by rw [hY.right]

end IsPinv

/-! Existence for arbitrary real matrices, `A⁺ = (AᵀA)⁺Aᵀ`, is in
`RawLeans.Matrix.Pseudoinverse` (`Matrix.pinv`, `Matrix.isPinv_pinv`), with the
lemmas it uses (`IsPinv.transpose`, `IsPinv.symm_of_symm`,
`mulVec_eq_zero_of_gram`, `mul_pinv_gram`). -/

end Matrix
