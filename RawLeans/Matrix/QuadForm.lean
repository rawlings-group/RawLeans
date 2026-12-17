/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Algebra.Order.Star.Real

/-!
# Real quadratic forms of matrices

The quadratic form `quadForm M x = x ⬝ᵥ (M *ᵥ x)` of a real square matrix over a
finite index type, and its algebra: linearity in the matrix, homogeneity and
expansion in the vector, transport through a matrix, block forms over a sum
index, nonnegativity and positivity for `PosSemidef`/`PosDef` matrices, and
the completion of squares for a positive definite quadratic `½x'Hx + d'x + f`.
The polarization identity `Matrix.apply_eq_polarization` recovers a symmetric
matrix from its quadratic form on the standard basis vectors.
-/

namespace Matrix

variable {ι : Type*} [Fintype ι] {κ : Type*} [Fintype κ]

/-- The quadratic form of a real matrix: `quadForm M x = x ⬝ᵥ (M *ᵥ x)`. -/
def quadForm (M : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  x ⬝ᵥ (M *ᵥ x)

/-- The zero matrix has the zero quadratic form. -/
@[simp]
lemma quadForm_zero_left (x : ι → ℝ) : quadForm (0 : Matrix ι ι ℝ) x = 0 := by
  simp [quadForm]

/-- Every quadratic form vanishes at the zero vector. -/
@[simp]
lemma quadForm_zero_right (M : Matrix ι ι ℝ) : quadForm M 0 = 0 := by
  simp [quadForm]

/-- The quadratic form is additive in the matrix: `x'(M + N)x = x'Mx + x'Nx`. -/
lemma quadForm_add_left (M N : Matrix ι ι ℝ) (x : ι → ℝ) :
    quadForm (M + N) x = quadForm M x + quadForm N x := by
  simp [quadForm, Matrix.add_mulVec, dotProduct_add]

/-- The quadratic form is homogeneous in the matrix: `x'(cM)x = c·x'Mx`. -/
lemma quadForm_smul_left (M : Matrix ι ι ℝ) (c : ℝ) (x : ι → ℝ) :
    quadForm (c • M) x = c * quadForm M x := by
  simp only [quadForm, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- The quadratic form is quadratic in the vector: `(cx)'M(cx) = c²·x'Mx`. -/
lemma quadForm_smul_right (M : Matrix ι ι ℝ) (c : ℝ) (x : ι → ℝ) :
    quadForm M (c • x) = c ^ 2 * quadForm M x := by
  simp only [quadForm, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
    smul_eq_mul]
  ring

/-- The quadratic form is even: `(-x)'M(-x) = x'Mx`. -/
lemma quadForm_neg (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    quadForm M (-x) = quadForm M x := by
  simpa using quadForm_smul_right M (-1) x

/-- Expansion of the quadratic form of a sum (no symmetry required). -/
lemma quadForm_add (M : Matrix ι ι ℝ) (x y : ι → ℝ) :
    quadForm M (x + y)
      = quadForm M x + x ⬝ᵥ (M *ᵥ y) + y ⬝ᵥ (M *ᵥ x) + quadForm M y := by
  simp only [quadForm, Matrix.mulVec_add, dotProduct_add, add_dotProduct]
  ring

/-- The Euclidean `‖u + v‖² ≤ 2‖u‖² + 2‖v‖²`. -/
lemma dotProduct_add_self_le (u v : ι → ℝ) :
    (u + v) ⬝ᵥ (u + v) ≤ 2 * (u ⬝ᵥ u) + 2 * (v ⬝ᵥ v) := by
  have hdiff_nonneg : 0 ≤ (u - v) ⬝ᵥ (u - v) := dotProduct_self_star_nonneg _
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub,
    dotProduct_comm v u] at hdiff_nonneg
  rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm v u]
  linarith

/-- Move a matrix across the dot product. -/
lemma mulVec_dotProduct_eq (A : Matrix ι κ ℝ) (x : κ → ℝ) (y : ι → ℝ) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

/-- Move a matrix across the dot product, transposed version. -/
lemma dotProduct_mulVec_eq (A : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) :
    x ⬝ᵥ (A *ᵥ y) = (Aᵀ *ᵥ x) ⬝ᵥ y := by
  rw [mulVec_dotProduct_eq, transpose_transpose]

/-- Quadratic form of an image vector: `(Ny)'M(Ny) = y'(NᵀMN)y`. -/
lemma quadForm_mulVec (M : Matrix ι ι ℝ) (N : Matrix ι κ ℝ) (y : κ → ℝ) :
    quadForm M (N *ᵥ y) = quadForm (Nᵀ * M * N) y := by
  rw [quadForm, quadForm, mulVec_dotProduct_eq, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec]

/-- Bilinear form of two image vectors:
`(Ny)'M(N'z) = y'(NᵀMN')z`. -/
lemma mulVec_dotProduct_mulVec_mulVec {κ' : Type*} [Fintype κ']
    (M : Matrix ι ι ℝ) (N : Matrix ι κ ℝ) (N' : Matrix ι κ' ℝ)
    (y : κ → ℝ) (z : κ' → ℝ) :
    (N *ᵥ y) ⬝ᵥ (M *ᵥ (N' *ᵥ z)) = y ⬝ᵥ ((Nᵀ * M * N') *ᵥ z) := by
  rw [mulVec_dotProduct_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- Bilinear symmetry for a symmetric matrix. -/
lemma IsHermitian.dotProduct_mulVec_comm {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (x y : ι → ℝ) : x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  rw [dotProduct_mulVec_eq, (Matrix.isHermitian_iff_isSymm.mp hM).eq, dotProduct_comm]

/-- Expansion of the quadratic form of a sum, symmetric version. -/
lemma IsHermitian.quadForm_add {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (x y : ι → ℝ) :
    quadForm M (x + y) = quadForm M x + 2 * (x ⬝ᵥ (M *ᵥ y)) + quadForm M y := by
  rw [Matrix.quadForm_add, IsHermitian.dotProduct_mulVec_comm hM y x]
  ring

/-- A positive semidefinite matrix has a nonnegative quadratic form. -/
lemma PosSemidef.quadForm_nonneg {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) (x : ι → ℝ) : 0 ≤ quadForm M x := by
  simpa [quadForm] using hM.re_dotProduct_nonneg x

/-- A positive definite matrix has a positive quadratic form at every nonzero
vector. -/
lemma PosDef.quadForm_pos {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {x : ι → ℝ} (hx : x ≠ 0) : 0 < quadForm M x := by
  simpa [quadForm] using hM.re_dotProduct_pos hx

/-- A positive definite quadratic form vanishes only at zero. -/
lemma PosDef.eq_zero_of_quadForm_eq_zero {M : Matrix ι ι ℝ}
    (hM : M.PosDef) {x : ι → ℝ} (hx : quadForm M x = 0) : x = 0 := by
  by_contra hne
  exact absurd hx (hM.quadForm_pos hne).ne'

/-- The quadratic form of a finite sum of matrices is the sum of the
quadratic forms. -/
lemma quadForm_sum {α : Type*} (s : Finset α) (M : α → Matrix ι ι ℝ)
    (x : ι → ℝ) :
    quadForm (∑ j ∈ s, M j) x = ∑ j ∈ s, quadForm (M j) x := by
  simp only [quadForm, Matrix.sum_mulVec, dotProduct_sum]

/-- On a sum index, the quadratic form of a vector supported on the second
summand reads the `(2,2)` block. -/
lemma quadForm_sumElim_zero_left {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (M : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ) (v : ι₂ → ℝ) :
    quadForm M (Sum.elim (0 : ι₁ → ℝ) v) = quadForm M.toBlocks₂₂ v := by
  simp [quadForm, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
    Matrix.toBlocks₂₂]

/-- On a sum index, the quadratic form of a vector supported on the first
summand reads the `(1,1)` block. -/
lemma quadForm_sumElim_zero_right {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (M : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ) (v : ι₁ → ℝ) :
    quadForm M (Sum.elim v (0 : ι₂ → ℝ)) = quadForm M.toBlocks₁₁ v := by
  simp [quadForm, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
    Matrix.toBlocks₁₁]

/-- Block expansion of a quadratic form over a sum index. -/
lemma quadForm_sumElim_eq {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix (α ⊕ β) (α ⊕ β) ℝ) (u : α → ℝ) (v : β → ℝ) :
    quadForm M (Sum.elim u v)
      = quadForm M.toBlocks₁₁ u + u ⬝ᵥ (M.toBlocks₁₂ *ᵥ v)
        + v ⬝ᵥ (M.toBlocks₂₁ *ᵥ u) + quadForm M.toBlocks₂₂ v := by
  simp only [quadForm, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
    Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, Matrix.of_apply, mul_add,
    Finset.sum_add_distrib]
  ring

/-! ### Minimum of a strictly convex quadratic -/

section Quadmin

variable [DecidableEq ι]

/-- Completion of squares: for `H > 0` the quadratic `V(x) = ½x'Hx + d'x + f` satisfies
`V(x) = V(x⁰) + ½‖x − x⁰‖²_H` at `x⁰ = −H⁻¹d`. -/
theorem PosDef.quadratic_eq_min_add {H : Matrix ι ι ℝ} (hH : H.PosDef) (d : ι → ℝ)
    (f : ℝ) (x : ι → ℝ) :
    quadForm H x / 2 + d ⬝ᵥ x + f
      = (quadForm H (-(H⁻¹ *ᵥ d)) / 2 + d ⬝ᵥ -(H⁻¹ *ᵥ d) + f)
        + quadForm H (x - -(H⁻¹ *ᵥ d)) / 2 := by
  set x0 : ι → ℝ := -(H⁻¹ *ᵥ d) with hx0def
  have hdet : IsUnit H.det := isUnit_iff_ne_zero.mpr hH.det_pos.ne'
  have hHx0 : H *ᵥ x0 = -d := by
    rw [hx0def, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hexpansion := IsHermitian.quadForm_add hH.1 (x - x0) x0
  have hxsplit : (x - x0) + x0 = x := by module
  rw [hxsplit] at hexpansion
  have hcross : (x - x0) ⬝ᵥ (H *ᵥ x0) = d ⬝ᵥ x0 - d ⬝ᵥ x := by
    rw [hHx0, dotProduct_neg, sub_dotProduct, dotProduct_comm x d,
      dotProduct_comm x0 d]
    ring
  have hq0 : quadForm H x0 = -(d ⬝ᵥ x0) := by
    rw [quadForm, hHx0, dotProduct_neg, dotProduct_comm]
  rw [hcross] at hexpansion
  linarith

/-- **Minimum of a strictly convex quadratic**: for `H > 0` the quadratic
`V(x) = ½x'Hx + d'x + f` attains its minimum at the unique point `x⁰ = −H⁻¹d`. -/
theorem PosDef.quadratic_min_le_and_eq_iff {H : Matrix ι ι ℝ} (hH : H.PosDef) (d : ι → ℝ) (f : ℝ)
    (x : ι → ℝ) :
    (quadForm H (-(H⁻¹ *ᵥ d)) / 2 + d ⬝ᵥ -(H⁻¹ *ᵥ d) + f
        ≤ quadForm H x / 2 + d ⬝ᵥ x + f)
      ∧ (quadForm H x / 2 + d ⬝ᵥ x + f
            = quadForm H (-(H⁻¹ *ᵥ d)) / 2 + d ⬝ᵥ -(H⁻¹ *ᵥ d) + f
          ↔ x = -(H⁻¹ *ᵥ d)) := by
  have hcompletion := PosDef.quadratic_eq_min_add hH d f x
  have hremainder_nonneg : 0 ≤ quadForm H (x - -(H⁻¹ *ᵥ d)) :=
    hH.posSemidef.quadForm_nonneg _
  refine ⟨by linarith, ?_, ?_⟩
  · intro heq
    have hremainder_zero : quadForm H (x - -(H⁻¹ *ᵥ d)) = 0 := by linarith
    by_contra hne
    have hx : x - -(H⁻¹ *ᵥ d) ≠ 0 := sub_ne_zero.mpr hne
    exact absurd hremainder_zero (ne_of_gt (hH.quadForm_pos hx))
  · intro hxmin
    rw [hxmin]

end Quadmin

end Matrix

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Polarization**: the entries of a real symmetric matrix are determined by
its quadratic form, `M i j = (q(eᵢ + eⱼ) − q(eᵢ) − q(eⱼ)) / 2` with
`q(x) = x'Mx` and `eᵢ` the standard basis vectors. -/
theorem apply_eq_polarization {M : Matrix ι ι ℝ} (hM : Mᵀ = M) (i j : ι) :
    M i j = (quadForm M (Pi.single i 1 + Pi.single j 1)
      - quadForm M (Pi.single i 1) - quadForm M (Pi.single j 1)) / 2 := by
  have hentry : ∀ a b : ι, (Pi.single a 1 : ι → ℝ) ⬝ᵥ (M *ᵥ Pi.single b 1) = M a b := by
    intro a b
    simp [dotProduct, mulVec, Pi.single_apply]
  have hsymm : M j i = M i j := by
    rw [← transpose_apply M i j, hM]
  rw [quadForm_add, hentry, hentry, hsymm]
  ring

end Matrix
