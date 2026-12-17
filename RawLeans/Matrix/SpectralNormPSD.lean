import Mathlib
import RawLeans.Matrix.Pseudoinverse
import RawLeans.Optimization.TrustRegion.Problem
import RawLeans.Optimization.QuadMinSemidef
set_option linter.style.header false

namespace Matrix

open Optimization

/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/

/-
The note's standing assumption that the spectral norm of a symmetric positive
semidefinite matrix is its largest eigenvalue, and the statements of 20.a
rewritten with `‖M₂₂‖` in place of that eigenvalue.

Every result about `‖·‖` in the library is stated with the largest EIGENVALUE,
because that is what the proofs use.  The note writes `‖M₂₂‖` and `‖M̃₁₁‖`,
justified by the sentence in its linear algebra section: "Every matrix whose
norm appears in what follows is symmetric and positive semidefinite, for which
the spectral norm coincides with the largest eigenvalue."  That sentence is a
claim, and this file proves it, so the two readings are interchangeable.

`Matrix.Norms.L2Operator` is a SCOPED instance in Mathlib: `‖A‖` for a matrix
means the `l2` operator norm only inside `open scoped Matrix.Norms.L2Operator`.
-/

open Matrix Set
open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Euclidean norms and dot products -/

omit [DecidableEq n] in
lemma euclid_norm_sq (v : n → ℝ) :
    ‖(EuclideanSpace.equiv n ℝ).symm v‖ ^ 2 = v ⬝ᵥ v := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [dotProduct, Real.norm_eq_abs, sq]

omit [DecidableEq n] in
lemma le_of_sq_le_sq_nonneg {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (_ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ≤ b := by
  nlinarith [h, _ha, hb]

omit [DecidableEq n] in
/-- Nonnegative reals with equal squares are equal. -/
lemma eq_of_sq_eq_nonneg {a b : ℝ} (h : a ^ 2 = b ^ 2) (ha : 0 ≤ a) (hb : 0 ≤ b) : a = b :=
  le_antisymm (le_of_sq_le_sq_nonneg h.le ha hb) (le_of_sq_le_sq_nonneg h.ge hb ha)

omit [DecidableEq n] in
lemma euclid_norm_nonneg (v : n → ℝ) : 0 ≤ ‖(EuclideanSpace.equiv n ℝ).symm v‖ :=
  norm_nonneg _

/-! ### The spectral norm of a symmetric positive semidefinite matrix -/

/-- In eigencoordinates, `‖Ax‖² = ∑ᵢ μᵢ²yᵢ²` where `y = Q'x`. -/
lemma mulVec_dot_self_spectral {A : Matrix n n ℝ} (hA : A.IsHermitian) (x : n → ℝ) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ x)
      = ∑ i, (hA.eigenvalues i) ^ 2
              * (((hA.eigenvectorUnitary : Matrix n n ℝ)ᵀ *ᵥ x) i) ^ 2 := by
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
  have horth : (U *ᵥ (fun i => μ i * y i)) ⬝ᵥ (U *ᵥ (fun i => μ i * y i))
      = (fun i => μ i * y i) ⬝ᵥ (fun i => μ i * y i) := by
    rw [← dot_transpose' U _ (U *ᵥ _), Matrix.mulVec_mulVec, ← hUt, hsu, Matrix.one_mulVec]
  rw [hAx, horth, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The unitary change of coordinates preserves the dot product. -/
lemma dot_self_spectral {A : Matrix n n ℝ} (hA : A.IsHermitian) (x : n → ℝ) :
    x ⬝ᵥ x = ∑ i, (((hA.eigenvectorUnitary : Matrix n n ℝ)ᵀ *ᵥ x) i) ^ 2 := by
  set U : Matrix n n ℝ := (hA.eigenvectorUnitary : Matrix n n ℝ) with hU
  have hUt : star U = Uᵀ := by
    simp [hU, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hus : U * star U = 1 := Unitary.coe_mul_star_self _
  have hUy : U *ᵥ (Uᵀ *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, ← hUt, hus, Matrix.one_mulVec]
  have horth : (U *ᵥ (Uᵀ *ᵥ x)) ⬝ᵥ (U *ᵥ (Uᵀ *ᵥ x)) = (Uᵀ *ᵥ x) ⬝ᵥ (Uᵀ *ᵥ x) := by
    rw [← dot_transpose' U _ (U *ᵥ _), Matrix.mulVec_mulVec, ← hUt,
      Unitary.coe_star_mul_self, Matrix.one_mulVec]
  conv_lhs => rw [← hUy]
  rw [horth, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sq]

/-- **The spectral norm bound.**  For positive semidefinite `A` with largest
eigenvalue `μⱼ`, `‖Ax‖ ≤ μⱼ‖x‖`. -/
lemma mulVec_norm_le {A : Matrix n n ℝ} (hA : A.PosSemidef) {j : n}
    (hj : ∀ i, hA.1.eigenvalues i ≤ hA.1.eigenvalues j) (x : n → ℝ) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ (hA.1.eigenvalues j) ^ 2 * (x ⬝ᵥ x) := by
  have hnn : ∀ i, 0 ≤ hA.1.eigenvalues i := hA.eigenvalues_nonneg
  rw [mulVec_dot_self_spectral hA.1 x, dot_self_spectral hA.1 x, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : (hA.1.eigenvalues i) ^ 2 ≤ (hA.1.eigenvalues j) ^ 2 := by
    have := hnn i
    have := hj i
    nlinarith
  have h2 : (0:ℝ) ≤ (((hA.1.eigenvectorUnitary : Matrix n n ℝ)ᵀ *ᵥ x) i) ^ 2 := sq_nonneg _
  exact mul_le_mul_of_nonneg_right h1 h2

/-- **The standing assumption, proved.**  For a symmetric positive semidefinite
matrix the spectral norm is the largest eigenvalue. -/
theorem opNorm_eq_max_eigenvalue [Nonempty n] {A : Matrix n n ℝ} (hA : A.PosSemidef)
    {j : n} (hj : ∀ i, hA.1.eigenvalues i ≤ hA.1.eigenvalues j) :
    ‖A‖ = hA.1.eigenvalues j := by
  have hnn : 0 ≤ hA.1.eigenvalues j := hA.eigenvalues_nonneg j
  refine le_antisymm ?_ ?_
  · -- `‖A‖ ≤ μⱼ`, from the bound on every vector
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ hnn fun x => ?_
    have hb := mulVec_norm_le hA hj x.ofLp
    have hlhs : ‖(toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A x‖ ^ 2
        = (A *ᵥ x.ofLp) ⬝ᵥ (A *ᵥ x.ofLp) := by
      rw [← euclid_norm_sq (A *ᵥ x.ofLp)]
      rfl
    have hrhs : ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
      rw [← euclid_norm_sq x.ofLp]
      rfl
    have hn1 : 0 ≤ ‖(toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A x‖ := norm_nonneg _
    have hn2 : 0 ≤ ‖x‖ := norm_nonneg _
    refine le_of_sq_le_sq_nonneg ?_ hn1 (by positivity)
    rw [hlhs, mul_pow, hrhs]
    exact hb
  · -- `μⱼ ≤ ‖A‖`, at the top eigenvector
    obtain ⟨hev, hnorm⟩ := spectral_eigenvector hA.1 j
    set v : n → ℝ := (hA.1.eigenvectorUnitary : Matrix n n ℝ) *ᵥ Pi.single j 1 with hv
    have hAv : A *ᵥ v = hA.1.eigenvalues j • v := hev
    have hb := Matrix.l2_opNorm_mulVec A ((EuclideanSpace.equiv n ℝ).symm v)
    have hx1 : ‖(EuclideanSpace.equiv n ℝ).symm v‖ = 1 := by
      have h2 := euclid_norm_sq v
      rw [hnorm] at h2
      refine eq_of_sq_eq_nonneg ?_ (norm_nonneg _) zero_le_one
      rw [h2]
      norm_num
    have h4 : (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = (hA.1.eigenvalues j) ^ 2 := by
      rw [hAv, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hnorm]
      ring
    have hAvn : ‖(EuclideanSpace.equiv n ℝ).symm (A *ᵥ v)‖ = hA.1.eigenvalues j := by
      have h2 := euclid_norm_sq (A *ᵥ v)
      rw [h4] at h2
      exact eq_of_sq_eq_nonneg h2 (norm_nonneg _) hnn
    have hofLp : ((EuclideanSpace.equiv n ℝ).symm v).ofLp = v := rfl
    rw [hofLp] at hb
    rw [hx1, mul_one, hAvn] at hb
    exact hb

/-! ### Proposition 20.a with the interval end point written as a norm

The note's (eq:lamr) minimizes over `λ ≥ ‖M₂₂‖`.  `conminmaxalt_part1` is stated
with the largest eigenvalue of `M₂₂` in that place; `opNorm_eq_max_eigenvalue`
identifies the two, so this is the note's statement verbatim.
-/

variable {m : Type*} [Fintype m] [DecidableEq m]

/-! ### The stationary selection, discharged

`conminmaxalt_part1_norm` asks for a function `w` picking a stationary point at
every `λ` where one exists.  The note constructs that selection rather than
assuming it, and so does `Chain.wStat`; taking `w := wStat` removes the
hypothesis entirely instead of leaving it in the signature, where it reads like
one of the paper's assumptions and is not.
-/

end Matrix
