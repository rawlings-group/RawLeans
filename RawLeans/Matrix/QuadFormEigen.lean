import Mathlib
import RawLeans.Matrix.Pseudoinverse
import RawLeans.Matrix.EigenBounds
import RawLeans.Optimization.QuadMinSemidef
import RawLeans.Matrix.SpectralNormPSD
set_option linter.style.header false

namespace Matrix

open Optimization

/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/

/-
`fact:quadbound` of `papers/tvkf/lyap_revision.tex`: the quadratic form of a
symmetric matrix is squeezed between its extreme eigenvalues.

Positive semidefiniteness is not needed --- the note assumes it, but the bounds
hold for any symmetric matrix, so the hypothesis here is weaker.  The spectral
machinery is `RawLeans/Matrix/SpectralNormPSD.lean`'s: `dot_self_spectral` already moves `‖x‖²`
into eigencoordinates.
-/

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
variable {A : Matrix n n ℝ}

-- The largest and smallest eigenvalues, the note's `σ̄(P)` and `σ̲(P)`, are
-- RawLeans' `Matrix.eigMax` and `Matrix.eigMin`.

/-- The quadratic form in eigencoordinates: `x'Ax = ∑ᵢ μᵢyᵢ²` with `y = Q'x`. -/
lemma quadForm_spectral (hA : A.IsHermitian) (x : n → ℝ) :
    x ⬝ᵥ A *ᵥ x
      = ∑ i, hA.eigenvalues i * (((hA.eigenvectorUnitary : Matrix n n ℝ)ᵀ *ᵥ x) i) ^ 2 := by
  set U : Matrix n n ℝ := (hA.eigenvectorUnitary : Matrix n n ℝ) with hU
  set μ : n → ℝ := hA.eigenvalues with hmu
  have hUt : star U = Uᵀ := by
    simp [hU, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hsu : star U * U = 1 := Unitary.coe_star_mul_self _
  have hus : U * star U = 1 := Unitary.coe_mul_star_self _
  have hspec : A = U * diagonal μ * star U := by
    conv_lhs => rw [hA.spectral_theorem]
    simp [hU, hmu, Unitary.conjStarAlgAut_apply]
  set y : n → ℝ := Uᵀ *ᵥ x with hy
  have hUy : U *ᵥ y = x := by
    rw [hy, Matrix.mulVec_mulVec, ← hUt, hus, Matrix.one_mulVec]
  have hAx : A *ᵥ x = U *ᵥ (fun i => μ i * y i) := by
    conv_lhs => rw [← hUy]
    rw [hspec, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hsu,
      Matrix.mul_one, ← Matrix.mulVec_mulVec]
    congr 1
    funext i
    exact Matrix.mulVec_diagonal μ y i
  have horth : x ⬝ᵥ (U *ᵥ (fun i => μ i * y i)) = y ⬝ᵥ (fun i => μ i * y i) := by
    conv_lhs => rw [← hUy]
    rw [← dot_transpose' U y (U *ᵥ _), Matrix.mulVec_mulVec, ← hUt, hsu, Matrix.one_mulVec]
  rw [hAx, horth, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sq]; ring

/-- **The converse of `fact:quadbound`'s upper half.**  A uniform bound on the
quadratic form bounds the spectrum: read it at an eigenvector.  Needed to turn
`M ≤ cI` back into `σ̄(M) ≤ c`, which is what an explicit constant in a matrix
norm asks for. -/
theorem eigMax_le_of_quadForm_le (hA : A.IsHermitian) {c : ℝ}
    (h : ∀ x : n → ℝ, x ⬝ᵥ A *ᵥ x ≤ c * (x ⬝ᵥ x)) : eigMax hA ≤ c := by
  classical
  rw [eigMax]
  refine ciSup_le fun i => ?_
  set U : Matrix n n ℝ := (hA.eigenvectorUnitary : Matrix n n ℝ) with hU
  have hUt : star U = Uᵀ := by
    simp [hU, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hsu : Uᵀ * U = 1 := by rw [← hUt]; exact Unitary.coe_star_mul_self _
  set ei : n → ℝ := fun j => if j = i then (1:ℝ) else 0 with hei
  set x : n → ℝ := U *ᵥ ei with hx
  have hUx : Uᵀ *ᵥ x = ei := by
    rw [hx, Matrix.mulVec_mulVec, hsu, Matrix.one_mulVec]
  have hone : ∀ f : n → ℝ, (∑ j, f j * (ei j) ^ 2) = f i := by
    intro f
    simp [hei, ite_pow]
  have hq := quadForm_spectral hA x
  have hd := dot_self_spectral hA x
  rw [← hU, hUx, hone] at hq
  rw [← hU, hUx] at hd
  have hd1 : x ⬝ᵥ x = 1 := by
    rw [hd]
    have h1 := hone (fun _ => (1:ℝ))
    simpa using h1
  have hxb := h x
  rw [hq, hd1] at hxb
  linarith

/-- `σ̲` of a positive definite matrix is positive. -/
lemma eigMin_pos {hA : A.IsHermitian} (hPd : A.PosDef) : 0 < eigMin hA := by
  obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := hA.eigenvalues)
  rw [eigMin, ← hi]
  exact hPd.eigenvalues_pos i

end Matrix
