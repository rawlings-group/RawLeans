import Mathlib
import RawLeans.Matrix.Pseudoinverse
import RawLeans.Matrix.InvSqrt
set_option linter.style.header false

namespace Matrix

/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/

/-
`fact:psdsqrt` of `papers/tvkf/general_S.tex`: the positive semidefinite square
root, and the factorisation `M = RR'`.  The square root itself is Mathlib's
continuous functional calculus `CFC.sqrt`, with RawLeans' calculus for it
in `RawLeans/Matrix/InvSqrt.lean`.

`R² = Π` alone does not determine `R`: for `Π = I` every reflection is a square
root, so the ambiguity is much larger than a sign per eigenvalue.  Taking the
nonnegative root of each eigenvalue is what makes `R` positive semidefinite, and
positive semidefiniteness is what restores uniqueness.  `IsPsdSqrt` is therefore
the predicate, as `IsPinv` is, and this file proves EXISTENCE.

`lem:foldQ` needs less than either: `qPi_image` gives `q_{AΠA'}`, so any factor
`RR' = Π` serves, and that is `exists_psd_factor` below.
-/

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {D : Matrix n n ℝ}

/-- `R` is a positive semidefinite square root of `Π`. -/
def IsPsdSqrt (P R : Matrix n n ℝ) : Prop := R.PosSemidef ∧ R * R = P

/-- **`fact:psdsqrt`, existence.**  Every `Π ≥ 0` has a positive semidefinite
square root. -/
theorem exists_psd_sqrt (_hD : D.IsHermitian) (hp : D.PosSemidef) :
    ∃ R, IsPsdSqrt D R :=
  ⟨_, posSemidef_sqrt D, hp.sqrt_mul_self⟩

/-- **The factorisation `Π = RR'`**, which is all `lem:foldQ` needs and is far
from unique: `RQ` serves for any orthogonal `Q`. -/
theorem exists_psd_factor (hD : D.IsHermitian) (hp : D.PosSemidef) :
    ∃ R : Matrix n n ℝ, R * Rᵀ = D := by
  obtain ⟨R, hR, hRR⟩ := exists_psd_sqrt hD hp
  refine ⟨R, ?_⟩
  rw [show Rᵀ = R by simpa [conjTranspose_eq_transpose_of_trivial] using hR.1.eq]
  exact hRR

end Matrix
