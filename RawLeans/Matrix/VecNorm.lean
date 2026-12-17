import Mathlib
import RawLeans.Matrix.EuclideanNorm
import RawLeans.Matrix.Pseudoinverse
import RawLeans.Matrix.CauchySchwarz
import RawLeans.Optimization.TrustRegion.DualDerivative
set_option linter.style.header false

/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/

/-!
# A bound on the Euclidean norm of `Mv`

The Euclidean norm is RawLeans' `Matrix.norm₂`
(`RawLeans.Matrix.EuclideanNorm`). This file adds one estimate used by
the filter bounds: a squared bound on `Mv` gives a bound on `‖Mv‖`.
-/

open Filter Topology

namespace Matrix

open Optimization

variable {n : Type*} [Fintype n]

/-- A squared bound on `Mv` gives a bound on its Euclidean norm: if
`‖Mv‖² ≤ c²‖v‖²` for every `v` and `c ≥ 0`, then `‖Mv‖ ≤ c‖v‖`. -/
lemma norm₂_mulVec_le_of_sq_bound {m : Type*} [Fintype m] {M : Matrix m n ℝ} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ v : n → ℝ, (M *ᵥ v) ⬝ᵥ (M *ᵥ v) ≤ c ^ 2 * (v ⬝ᵥ v)) (v : n → ℝ) :
    norm₂ (M *ᵥ v) ≤ c * norm₂ v := by
  have h1 : norm₂ (M *ᵥ v) ^ 2 ≤ (c * norm₂ v) ^ 2 := by
    rw [norm₂_sq, mul_pow, norm₂_sq]
    exact h v
  have h2 : 0 ≤ c * norm₂ v := mul_nonneg hc (norm₂_nonneg v)
  nlinarith [norm₂_nonneg (M *ᵥ v), h1, h2]

end Matrix
