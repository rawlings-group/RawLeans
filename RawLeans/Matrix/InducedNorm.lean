import Mathlib
import RawLeans.Matrix.Pseudoinverse
import RawLeans.Optimization.QuadraticMin
import RawLeans.Matrix.CauchySchwarz
import RawLeans.Matrix.QuadFormEigen
import RawLeans.Optimization.QuadMinSemidef
import RawLeans.Matrix.VecNorm
set_option linter.style.header false

namespace Matrix

open Optimization

/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/

/-
The induced 2-norm `‖M‖ = √σ̄(M'M)`, and the two spectral facts the note's
explicit constants use.

`eq:Mbound` of `papers/tvkf/lyap_revision.tex` claims not merely that
`sup_T‖M_T‖` is finite but that it is at most `‖A‖(1 + κ‖C‖²σ̄(R⁻¹))`.  Reading
that statement needs a matrix norm; getting it needs three things Mathlib does
not have: `σ̄(M) ≤ c` from `M ≤ cI`, `‖M'‖ = ‖M‖`, and `σ̲(R)⁻¹ ≤ σ̄(R⁻¹)`.
The first is in `RawLeans/Matrix/QuadFormEigen.lean`; the other two are here.
-/

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-! ### A unit eigenvector -/

/-- The columns of the eigenvector unitary are unit eigenvectors.  Mathlib
states the spectral theorem as a factorization; this is the form the two
one-sided spectral bounds below read it at. -/
lemma exists_unit_eigenvector {A : Matrix n n ℝ} (hA : A.IsHermitian) (i : n) :
    ∃ x : n → ℝ, x ⬝ᵥ x = 1 ∧ A *ᵥ x = hA.eigenvalues i • x := by
  classical
  set U : Matrix n n ℝ := (hA.eigenvectorUnitary : Matrix n n ℝ) with hU
  set μ : n → ℝ := hA.eigenvalues with hmu
  have hUt : star U = Uᵀ := by
    simp [hU, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hsu : Uᵀ * U = 1 := by rw [← hUt]; exact Unitary.coe_star_mul_self _
  have hspec : A = U * diagonal μ * star U := by
    conv_lhs => rw [hA.spectral_theorem]
    simp [hU, hmu, Unitary.conjStarAlgAut_apply]
  set ei : n → ℝ := fun j => if j = i then (1:ℝ) else 0 with hei
  refine ⟨U *ᵥ ei, ?_, ?_⟩
  · have h1 : (U *ᵥ ei) ⬝ᵥ (U *ᵥ ei) = ei ⬝ᵥ (Uᵀ *ᵥ (U *ᵥ ei)) :=
      (dot_transpose' U ei (U *ᵥ ei)).symm
    rw [h1, Matrix.mulVec_mulVec, hsu, Matrix.one_mulVec]
    simp [hei, dotProduct, ite_and]
  · have hde : diagonal μ *ᵥ ei = μ i • ei := by
      funext j
      rw [Matrix.mulVec_diagonal]
      by_cases hj : j = i <;> simp [hei, hj]
    calc A *ᵥ (U *ᵥ ei) = (U * diagonal μ * star U) *ᵥ (U *ᵥ ei) := by rw [← hspec]
      _ = U *ᵥ (diagonal μ *ᵥ ((star U * U) *ᵥ ei)) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = U *ᵥ (μ i • ei) := by rw [Unitary.coe_star_mul_self, Matrix.one_mulVec, hde]
      _ = μ i • (U *ᵥ ei) := by rw [Matrix.mulVec_smul]

/-- **`σ̲(R)⁻¹ ≤ σ̄(R⁻¹)`.**  Read the upper spectral bound at the eigenvector of
the *smallest* eigenvalue of `R`, which is the eigenvector of the largest of
`R⁻¹`.  Only this direction is needed, so the spectral mapping theorem is not. -/
theorem inv_eigMin_le_eigMax_inv {R : Matrix n n ℝ} (hR : Rᵀ = R) (hRp : R.PosDef) :
    (eigMin (isHermitian_of_transpose hR))⁻¹
      ≤ eigMax (isHermitian_of_transpose (show (R⁻¹)ᵀ = R⁻¹ by
          rw [Matrix.transpose_nonsing_inv, hR])) := by
  have hher := isHermitian_of_transpose hR
  obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := hher.eigenvalues)
  have hpos : 0 < hher.eigenvalues i := hRp.eigenvalues_pos i
  obtain ⟨x, hx1, hxe⟩ := exists_unit_eigenvector hher i
  have hdet : IsUnit R.det := isUnit_iff_ne_zero.2 hRp.det_pos.ne'
  have hinv : R⁻¹ *ᵥ x = (hher.eigenvalues i)⁻¹ • x := by
    have h1 : R⁻¹ *ᵥ (R *ᵥ x) = x := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    rw [hxe, Matrix.mulVec_smul] at h1
    have h2 := congrArg (fun z => (hher.eigenvalues i)⁻¹ • z) h1
    simpa [smul_smul, inv_mul_cancel₀ hpos.ne'] using h2
  have hq : x ⬝ᵥ R⁻¹ *ᵥ x = (hher.eigenvalues i)⁻¹ := by
    rw [hinv, dotProduct_smul, smul_eq_mul, hx1, mul_one]
  have hub := quadForm_le_eigMax_dotProduct (isHermitian_of_transpose (show (R⁻¹)ᵀ = R⁻¹ by
    rw [Matrix.transpose_nonsing_inv, hR])) x
  rw [quadForm, hq, hx1, mul_one] at hub
  rw [eigMin, ← hi]
  exact hub

/-! ### The induced 2-norm -/

section Mnorm

variable {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k] [Nonempty k]

/-- `M'M` is symmetric. -/
lemma gram_isHermitian (M : Matrix m k ℝ) : (Mᵀ * M).IsHermitian :=
  isHermitian_of_transpose (by rw [Matrix.transpose_mul, Matrix.transpose_transpose])

omit [DecidableEq k] [Nonempty k] in
lemma gram_quadForm (M : Matrix m k ℝ) (y : k → ℝ) :
    y ⬝ᵥ (Mᵀ * M) *ᵥ y = (M *ᵥ y) ⬝ᵥ (M *ᵥ y) := by
  rw [← Matrix.mulVec_mulVec]
  exact dot_transpose' M y (M *ᵥ y)

/-- The induced 2-norm `‖M‖ = √σ̄(M'M)` is RawLeans' `Matrix.opNorm₂`;
`‖My‖ ≤ ‖M‖‖y‖` is `Matrix.norm₂_mulVec_le` and `‖M'‖ = ‖M‖` is
`Matrix.opNorm₂_transpose`.

A uniform bound on `‖My‖²` bounds `‖M‖`. -/
theorem opNorm₂_le_of_sq_bound [DecidableEq m] {M : Matrix m k ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ y : k → ℝ, (M *ᵥ y) ⬝ᵥ (M *ᵥ y) ≤ c ^ 2 * (y ⬝ᵥ y)) : opNorm₂ M ≤ c :=
  opNorm₂_le_of_forall M hc (norm₂_mulVec_le_of_sq_bound hc h)

end Mnorm

/-- For a symmetric positive semidefinite `P`, a bound `P ≤ cI` bounds `‖P‖`.
Cauchy--Schwarz in the `P` form gives `P² ≤ cP`, as in `inv_ge_of_le`. -/
theorem opNorm₂_le_of_quadForm_le {P : Matrix n n ℝ} (hP : Pᵀ = P) (hp : P.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c) (hle : ∀ u : n → ℝ, u ⬝ᵥ P *ᵥ u ≤ c * (u ⬝ᵥ u)) :
    opNorm₂ P ≤ c := by
  refine opNorm₂_le_of_sq_bound hc fun y => ?_
  have h1 := sq_le_smul_of_le hP hp hle y
  have h2 := hle y
  nlinarith [h1, h2, dot_self_nonneg y]

/-- Hence `‖S‖ ≤ σ̄(S)` for symmetric positive semidefinite `S`, which is what
lets an explicit constant be quoted in terms of `σ̄`. -/
theorem opNorm₂_le_eigMax {S : Matrix n n ℝ} (hS : Sᵀ = S) (hp : S.PosSemidef) :
    opNorm₂ S ≤ eigMax (isHermitian_of_transpose hS) := by
  refine opNorm₂_le_of_quadForm_le hS hp ?_ (quadForm_le_eigMax_dotProduct _)
  obtain ⟨i⟩ := ‹Nonempty n›
  exact le_trans (hp.eigenvalues_nonneg i) (eigenvalue_le_eigMax _ i)

end Matrix
