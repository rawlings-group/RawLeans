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
A subspace of a coordinate space, parametrised by a matrix.

Wherever an argument has to minimise or iterate over a SUBSPACE, the theorem it
appeals to is about matrices, so the subspace has to be presented as the range
of one.  `coordMat` is that presentation, and `mem_iff_exists_coordMat` is what
makes it a parametrisation rather than merely an inclusion.

Lives in the library rather than where it was first needed, because both
`Geometric/Restrict.lean` (stability on an invariant subspace) and
`Kalman/Stack.lean` (`prop:exist`, minimising over an affine feasible set) want
it, and `Kalman` cannot import `Geometric`.

Nothing here is specific to any paper.
-/

open Matrix

variable {n d : Type*} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]

/-- The inclusion of `W` read in coordinates, as a matrix. -/
noncomputable def coordMat (W : Submodule ℝ (n → ℝ)) (b : Module.Basis d ℝ ↥W) :
    Matrix n d ℝ :=
  LinearMap.toMatrix' (W.subtype ∘ₗ b.equivFun.symm.toLinearMap)

theorem coordMat_mulVec (W : Submodule ℝ (n → ℝ)) (b : Module.Basis d ℝ ↥W)
    (v : d → ℝ) : coordMat W b *ᵥ v = ((b.equivFun.symm v : ↥W) : n → ℝ) := by
  rw [coordMat, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  rfl

/-- **The parametrisation.**  A point lies in `W` exactly when it is
`coordMat W b` applied to some coordinate vector.  This is what lets a
statement about a subspace be handed to a theorem about matrices. -/
theorem mem_iff_exists_coordMat (W : Submodule ℝ (n → ℝ)) (b : Module.Basis d ℝ ↥W)
    (x : n → ℝ) : x ∈ W ↔ ∃ v : d → ℝ, coordMat W b *ᵥ v = x := by
  constructor
  · intro hx
    refine ⟨b.equivFun ⟨x, hx⟩, ?_⟩
    rw [coordMat_mulVec, LinearEquiv.symm_apply_apply]
  · rintro ⟨v, rfl⟩
    rw [coordMat_mulVec]
    exact (b.equivFun.symm v).2

/-- **The parametrisation has full column rank.**  A basis is independent, so
the matrix presenting it is injective --- which is what a Gram matrix built on
it needs to be positive definite rather than merely semidefinite. -/
theorem coordMat_injective (W : Submodule ℝ (n → ℝ)) (b : Module.Basis d ℝ ↥W)
    {v : d → ℝ} (hv : coordMat W b *ᵥ v = 0) : v = 0 := by
  rw [coordMat_mulVec] at hv
  have h0 : b.equivFun.symm v = 0 := Submodule.coe_eq_zero.1 hv
  have := congrArg b.equivFun h0
  rwa [LinearEquiv.apply_symm_apply, map_zero] at this

end Matrix
