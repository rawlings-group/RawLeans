/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/
import Mathlib.Analysis.Matrix.Spectrum

/-!
# The spectral decomposition of a real symmetric matrix

For a real symmetric matrix `P` with orthonormal eigenvector matrix
`U = hP.eigenvectorUnitary` and eigenvalues `λ = hP.eigenvalues`, Mathlib's
`Matrix.IsHermitian.spectral_theorem` gives `P = U diag(λ) U*`. This file
unfolds it into the forms used across the library:

* `eq_eigenvectorUnitary_mul_diagonal_mul_star`: `P = U diag(λ) U*`, and its
  transpose form (over `ℝ`, `U* = Uᵀ`);
* `conj_diagonal_mul_conj_diagonal`: conjugation by `U` is multiplicative on
  diagonal matrices, `(U diag(a) U*)(U diag(b) U*) = U diag(a b) U*`;
* the spectral coordinates `c = U* x`: `U (U* x) = x`, `U* (U c) = c`, the
  Parseval identity `x ⬝ᵥ x = ∑ cᵢ²`, and the quadratic form
  `x ⬝ᵥ (P x) = ∑ λᵢ cᵢ²`.
-/

namespace Matrix.IsHermitian

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ}
  (hP : P.IsHermitian)

/-- Over `ℝ` the adjoint of the eigenvector matrix is its transpose. -/
lemma star_eigenvectorUnitary_eq_transpose :
    star (hP.eigenvectorUnitary : Matrix ι ι ℝ) = (hP.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]

/-- The eigenvector matrix is unitary: `U* U = 1`. -/
lemma star_eigenvectorUnitary_mul_self :
    star (hP.eigenvectorUnitary : Matrix ι ι ℝ) * (hP.eigenvectorUnitary : Matrix ι ι ℝ) = 1 :=
  Unitary.coe_star_mul_self _

/-- The eigenvector matrix is unitary: `U U* = 1`. -/
lemma eigenvectorUnitary_mul_star_self :
    (hP.eigenvectorUnitary : Matrix ι ι ℝ) * star (hP.eigenvectorUnitary : Matrix ι ι ℝ) = 1 :=
  Unitary.coe_mul_star_self _

/-- The eigenvector matrix is orthogonal: `Uᵀ U = 1`. -/
lemma eigenvectorUnitary_transpose_mul_self :
    (hP.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ * (hP.eigenvectorUnitary : Matrix ι ι ℝ) = 1 := by
  rw [← star_eigenvectorUnitary_eq_transpose, star_eigenvectorUnitary_mul_self]

/-- The eigenvector matrix is orthogonal: `U Uᵀ = 1`. -/
lemma eigenvectorUnitary_mul_transpose_self :
    (hP.eigenvectorUnitary : Matrix ι ι ℝ) * (hP.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ = 1 := by
  rw [← star_eigenvectorUnitary_eq_transpose, eigenvectorUnitary_mul_star_self]

/-- **The spectral decomposition** `P = U diag(λ) U*`. -/
lemma eq_eigenvectorUnitary_mul_diagonal_mul_star :
    P = (hP.eigenvectorUnitary : Matrix ι ι ℝ) * diagonal hP.eigenvalues *
      star (hP.eigenvectorUnitary : Matrix ι ι ℝ) := by
  have hspec := hP.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  simpa using hspec

/-- The spectral decomposition in transpose form, `P = U diag(λ) Uᵀ`. -/
lemma eq_eigenvectorUnitary_mul_diagonal_mul_transpose :
    P = (hP.eigenvectorUnitary : Matrix ι ι ℝ) * diagonal hP.eigenvalues *
      (hP.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
  rw [← star_eigenvectorUnitary_eq_transpose]
  exact hP.eq_eigenvectorUnitary_mul_diagonal_mul_star

/-- `U diag(d) U*` is symmetric for every real `d`. -/
lemma isHermitian_conj_diagonal (d : ι → ℝ) :
    ((hP.eigenvectorUnitary : Matrix ι ι ℝ) * diagonal d *
      star (hP.eigenvectorUnitary : Matrix ι ι ℝ)).IsHermitian := by
  rw [star_eq_conjTranspose]
  exact isHermitian_mul_mul_conjTranspose _ (isHermitian_diagonal d)

/-- Conjugation by the eigenvector matrix is multiplicative on diagonal
matrices: `(U diag(a) U*)(U diag(b) U*) = U diag(a b) U*`. -/
lemma conj_diagonal_mul_conj_diagonal (a b : ι → ℝ) :
    (hP.eigenvectorUnitary : Matrix ι ι ℝ) * diagonal a *
        star (hP.eigenvectorUnitary : Matrix ι ι ℝ) *
      ((hP.eigenvectorUnitary : Matrix ι ι ℝ) * diagonal b *
        star (hP.eigenvectorUnitary : Matrix ι ι ℝ)) =
      (hP.eigenvectorUnitary : Matrix ι ι ℝ) * diagonal (fun i => a i * b i) *
        star (hP.eigenvectorUnitary : Matrix ι ι ℝ) := by
  calc _ = (hP.eigenvectorUnitary : Matrix ι ι ℝ) * diagonal a *
          (star (hP.eigenvectorUnitary : Matrix ι ι ℝ) *
            (hP.eigenvectorUnitary : Matrix ι ι ℝ)) * diagonal b *
          star (hP.eigenvectorUnitary : Matrix ι ι ℝ) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [star_eigenvectorUnitary_mul_self, Matrix.mul_one,
          Matrix.mul_assoc _ (diagonal a), diagonal_mul_diagonal]

/-- Spectral coordinates recover the vector: `U (U* x) = x`. -/
lemma eigenvectorUnitary_mulVec_star_mulVec (x : ι → ℝ) :
    (hP.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ
      (star (hP.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ x) = x := by
  rw [mulVec_mulVec, eigenvectorUnitary_mul_star_self, one_mulVec]

/-- The spectral coordinates of `U c` are `c`: `U* (U c) = c`. -/
lemma star_eigenvectorUnitary_mulVec_mulVec (c : ι → ℝ) :
    star (hP.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ
      ((hP.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ c) = c := by
  rw [mulVec_mulVec, star_eigenvectorUnitary_mul_self, one_mulVec]

/-- **Parseval in spectral coordinates**: `x ⬝ᵥ x = ∑ᵢ (U* x)ᵢ²`. -/
lemma dotProduct_self_eq_sum_sq (x : ι → ℝ) :
    x ⬝ᵥ x = ∑ i, (star (hP.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ x) i ^ 2 := by
  have hsum : ∑ i, (star (hP.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ x) i ^ 2 =
      (star (hP.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ x) ⬝ᵥ
        (star (hP.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ x) := by
    simp only [dotProduct, sq]
  rw [hsum, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,
    star_eigenvectorUnitary_eq_transpose, transpose_transpose,
    eigenvectorUnitary_mul_transpose_self, one_mulVec]

/-- The quadratic form of `U diag(d) U*` in spectral coordinates:
`x ⬝ᵥ (U diag(d) U* x) = ∑ᵢ dᵢ (U* x)ᵢ²`, for any `d`. -/
lemma dotProduct_conj_diagonal_mulVec (d : ι → ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (((hP.eigenvectorUnitary : Matrix ι ι ℝ) * diagonal d *
        star (hP.eigenvectorUnitary : Matrix ι ι ℝ)) *ᵥ x) =
      ∑ i, d i * (star (hP.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ x) i ^ 2 := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
    ← star_eigenvectorUnitary_eq_transpose]
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The quadratic form in spectral coordinates**:
`x ⬝ᵥ (P x) = ∑ᵢ λᵢ (U* x)ᵢ²`. -/
lemma dotProduct_mulVec_eq_sum_eigenvalues (x : ι → ℝ) :
    x ⬝ᵥ (P *ᵥ x) =
      ∑ i, hP.eigenvalues i * (star (hP.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ x) i ^ 2 := by
  conv_lhs => rw [hP.eq_eigenvectorUnitary_mul_diagonal_mul_star]
  exact hP.dotProduct_conj_diagonal_mulVec _ x

/-- `P` acts diagonally in spectral coordinates: `P x = U (diag(λ) (U* x))`. -/
lemma mulVec_eq_eigenvectorUnitary_mulVec (x : ι → ℝ) :
    P *ᵥ x = (hP.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ
      (diagonal hP.eigenvalues *ᵥ (star (hP.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ x)) := by
  conv_lhs => rw [hP.eq_eigenvectorUnitary_mul_diagonal_mul_star]
  rw [mulVec_mulVec, mulVec_mulVec]

end Matrix.IsHermitian
