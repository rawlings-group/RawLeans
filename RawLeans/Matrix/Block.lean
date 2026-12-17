/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/
import RawLeans.Matrix.QuadFormBounds
import RawLeans.Matrix.SumBlocks
import RawLeans.Matrix.Pseudoinverse
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Blocks and compressions of real matrices

Facts about the `(2,2)` block of a matrix over a sum index `ι₁ ⊕ ι₂`, and
about the compression `Eᵀ M E` of a positive semidefinite `M` by a
rectangular `E`:

* `Matrix.toBlocks₂₂_add`, `Matrix.toBlocks₂₂_sub`: the block is additive;
* `Matrix.toBlocks₂₂_fromBlocks_zero₂₁_mul_mul_transpose`: for a block upper
  triangular `A`, the `(2,2)` block of `A M Aᵀ` is `A₂ M₂₂ A₂ᵀ`;
* `Matrix.PosSemidef.mulVec_sumElim_zero_eq_zero`: a kernel vector of the
  `(2,2)` block of a PSD matrix, extended by zero, is a kernel vector of the
  whole matrix; `Matrix.toBlocks₂₂_mulVec_eq_zero` is the converse, which
  needs no positivity;
* `Matrix.PosSemidef.toBlocks₁₂_transpose_mulVec_eq_zero`: for a PSD block
  matrix `[[A,B],[Bᵀ,C]]`, `ker A ⊆ ker Bᵀ`, and
  `Matrix.PosSemidef.exists_toBlocks₁₁_mul_eq_toBlocks₁₂`: `B = A Z` for some
  `Z` (the range of `B` lies in the range of `A`), with no pseudoinverse;
* `Matrix.PosSemidef.mulVec_eq_zero_of_conj`: a kernel vector `x` of the
  compression `Eᵀ M E` of a PSD `M` gives the kernel vector `E x` of `M`;
* `Matrix.PosSemidef.schur_complement_of_congr`: the Schur complement of a
  positive definite compression `W₂ᵀΣW₂` in the congruence `[W₁ W₂]ᵀΣ[W₁ W₂]`
  of a PSD `Σ` is PSD;
* `Matrix.eq_sum_of_partition`, `Matrix.transpose_mul_conj_mul_of_partition`:
  block expansions with respect to a partition of the identity
  `PPᵀ + MMᵀ = 1` by two rectangular isometries, and
  `Matrix.transpose_mul_mul_apply`: an entry of `AᵀDB` as a bilinear form;
* block-diagonal matrices `diag(P₁, P₂) = fromBlocks P₁ 0 0 P₂`: the kernel is
  the product of the kernels (`Matrix.fromBlocks_zero_mulVec_eq_zero_iff`), the
  quadratic form splits (`Matrix.quadForm_fromBlocks_zero`), and positive
  definite blocks give a positive definite matrix
  (`Matrix.PosDef.fromBlocks_zero`);
* decoupling a PSD block matrix by a congruence: the cross block lies in the
  range of the `(2,2)` block, `M₁₂ M₂₂⁺ M₂₂ = M₁₂`
  (`Matrix.PosSemidef.toBlocks₁₂_mul_symmPinv_mul_toBlocks₂₂`), so with
  `K = M₁₂ M₂₂⁺` the shear `[[I, −K], [0, I]]` turns `M` into
  `diag(M₁₁ − K M₂₁, M₂₂)` (`Matrix.PosSemidef.shear_mul_mul_shear_transpose`),
  with no positive definiteness of `M₂₂`; a block-upper-unipotent congruence
  keeps the `(2,2)` block (`Matrix.toBlocks₂₂_shear_mul_mul_shear_transpose`).
-/

namespace Matrix

section Blocks

variable {ι₁ ι₂ : Type*}

/-- The `(2,2)` block of a sum is the sum of the blocks. -/
@[simp]
lemma toBlocks₂₂_add (M N : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ) :
    (M + N).toBlocks₂₂ = M.toBlocks₂₂ + N.toBlocks₂₂ := rfl

/-- The `(2,2)` block of a difference is the difference of the blocks. -/
@[simp]
lemma toBlocks₂₂_sub (M N : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ) :
    (M - N).toBlocks₂₂ = M.toBlocks₂₂ - N.toBlocks₂₂ := rfl

/-- The `(1,1)` block of a sum is the sum of the blocks. -/
lemma toBlocks₁₁_add (M N : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ) :
    (M + N).toBlocks₁₁ = M.toBlocks₁₁ + N.toBlocks₁₁ := rfl

/-- The `(1,1)` block of a difference is the difference of the blocks. -/
lemma toBlocks₁₁_sub (M N : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ) :
    (M - N).toBlocks₁₁ = M.toBlocks₁₁ - N.toBlocks₁₁ := rfl

/-- The `(1,2)` block of a sum is the sum of the blocks. -/
lemma toBlocks₁₂_add (M N : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ) :
    (M + N).toBlocks₁₂ = M.toBlocks₁₂ + N.toBlocks₁₂ := rfl

/-- The `(1,2)` block of a difference is the difference of the blocks. -/
lemma toBlocks₁₂_sub (M N : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ) :
    (M - N).toBlocks₁₂ = M.toBlocks₁₂ - N.toBlocks₁₂ := rfl

/-- For a real symmetric matrix the `(2,1)` block is the transpose of the
`(1,2)` block. -/
lemma IsHermitian.toBlocks₂₁_eq_transpose {M : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ}
    (hM : M.IsHermitian) : M.toBlocks₂₁ = M.toBlocks₁₂ᵀ := by
  have h := (Matrix.isHermitian_iff_isSymm.mp hM).eq
  ext i j
  have h1 := congrFun (congrFun h (Sum.inr i)) (Sum.inl j)
  simpa [Matrix.toBlocks₂₁, Matrix.toBlocks₁₂, Matrix.transpose_apply] using
    h1.symm

variable [Fintype ι₁] [Fintype ι₂]

/-- The quadratic form of a real symmetric block matrix at a block vector:
`q_M(x, y) = q_{M₁₁}(x) + 2x'M₁₂y + q_{M₂₂}(y)`. -/
lemma IsHermitian.quadForm_sumElim {M : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ}
    (hM : M.IsHermitian) (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    quadForm M (Sum.elim x y)
      = quadForm M.toBlocks₁₁ x + 2 * (x ⬝ᵥ (M.toBlocks₁₂ *ᵥ y))
        + quadForm M.toBlocks₂₂ y := by
  rw [quadForm_sumElim_eq, hM.toBlocks₂₁_eq_transpose, Matrix.mulVec_transpose,
    dotProduct_comm y, ← Matrix.dotProduct_mulVec]
  ring

/-- For a block upper triangular `A = [A₁ A₁₂; 0 A₂]`, the `(2,2)` block of
the congruence `A M Aᵀ` is `A₂ M₂₂ A₂ᵀ`. -/
lemma toBlocks₂₂_fromBlocks_zero₂₁_mul_mul_transpose (A₁ : Matrix ι₁ ι₁ ℝ)
    (A₁₂ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₂ ι₂ ℝ)
    (M : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ) :
    (fromBlocks A₁ A₁₂ 0 A₂ * M * (fromBlocks A₁ A₁₂ 0 A₂)ᵀ).toBlocks₂₂
      = A₂ * M.toBlocks₂₂ * A₂ᵀ := by
  conv_lhs => rw [← fromBlocks_toBlocks M]
  rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply,
    toBlocks_fromBlocks₂₂]
  simp [transpose_zero]

/-- A kernel vector of the `(2,2)` block of a PSD matrix, extended by zero,
is a kernel vector of the whole matrix: its quadratic form vanishes. -/
lemma PosSemidef.mulVec_sumElim_zero_eq_zero
    {M : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ} (hM : M.PosSemidef)
    {v : ι₂ → ℝ} (hv : M.toBlocks₂₂ *ᵥ v = 0) :
    M *ᵥ Sum.elim (0 : ι₁ → ℝ) v = 0 := by
  refine (hM.dotProduct_mulVec_zero_iff _).mp
    (show quadForm M (Sum.elim 0 v) = 0 from ?_)
  rw [quadForm_sumElim_zero_left, quadForm, hv, dotProduct_zero]

/-- The `(2,2)` rows of `M (0, v) = 0` say `M₂₂ v = 0`. -/
lemma toBlocks₂₂_mulVec_eq_zero
    {M : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ} {v : ι₂ → ℝ}
    (h : M *ᵥ Sum.elim (0 : ι₁ → ℝ) v = 0) :
    M.toBlocks₂₂ *ᵥ v = 0 := by
  funext j
  simpa [mulVec, dotProduct, Fintype.sum_sum_type, toBlocks₂₂] using
    congrFun h (Sum.inr j)

end Blocks

section Loading

variable {α β : Type*} [Fintype α] [Fintype β]

omit [Fintype β] in
/-- For a PSD block matrix `[[A,B],[Bᵀ,C]]`, the kernel of `A` is
annihilated by the cross block: `A·x = 0 ⇒ Bᵀ·x = 0`. -/
lemma PosSemidef.toBlocks₁₂_transpose_mulVec_eq_zero [Finite β] {M : Matrix (α ⊕ β) (α ⊕ β) ℝ}
    (hM : M.PosSemidef) {x : α → ℝ} (hx : M.toBlocks₁₁ *ᵥ x = 0) :
    (M.toBlocks₁₂)ᵀ *ᵥ x = 0 := by
  have := Fintype.ofFinite β
  have hB21 : M.toBlocks₂₁ = (M.toBlocks₁₂)ᵀ := by
    ext i j
    have h : M (Sum.inr i) (Sum.inl j) = Mᵀ (Sum.inl j) (Sum.inr i) := rfl
    simp only [Matrix.toBlocks₂₁, Matrix.toBlocks₁₂, Matrix.of_apply,
      Matrix.transpose_apply]
    rw [h, (Matrix.isHermitian_iff_isSymm.mp hM.1).eq]
  have hpsd22 : ∀ v : β → ℝ, 0 ≤ quadForm M.toBlocks₂₂ v := by
    intro v
    have h0 := hM.quadForm_nonneg (Sum.elim (0 : α → ℝ) v)
    rw [quadForm_sumElim_eq] at h0
    simpa using h0
  have hzero : ∀ v : β → ℝ, x ⬝ᵥ (M.toBlocks₁₂ *ᵥ v) = 0 := by
    intro v
    set a := x ⬝ᵥ (M.toBlocks₁₂ *ᵥ v) with ha
    set c := quadForm M.toBlocks₂₂ v with hc
    have hcnn : 0 ≤ c := hpsd22 v
    have key : ∀ t : ℝ, 0 ≤ 2 * t * a + t ^ 2 * c := by
      intro t
      have h0 := hM.quadForm_nonneg (Sum.elim x (t • v))
      rw [quadForm_sumElim_eq] at h0
      have h1 : quadForm M.toBlocks₁₁ x = 0 := by
        rw [quadForm, hx, dotProduct_zero]
      have h2 : x ⬝ᵥ (M.toBlocks₁₂ *ᵥ (t • v)) = t * a := by
        rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, ha]
      have h3 : (t • v) ⬝ᵥ (M.toBlocks₂₁ *ᵥ x) = t * a := by
        rw [hB21, smul_dotProduct, smul_eq_mul, dotProduct_comm,
          mulVec_dotProduct_eq, Matrix.transpose_transpose, ha]
      have h4 : quadForm M.toBlocks₂₂ (t • v) = t ^ 2 * c := by
        rw [quadForm_smul_right, hc]
      rw [h1, h2, h3, h4] at h0
      linarith
    have hc1 : (0:ℝ) < c + 1 := by linarith
    have h5 : a * a * (c + 2) ≤ 0 := by
      have h6 := key (-(a / (c + 1)))
      have h7 : (0:ℝ) < (c + 1) ^ 2 := by positivity
      have h8 : 0 ≤ (2 * (-(a / (c + 1))) * a + (-(a / (c + 1))) ^ 2 * c)
          * (c + 1) ^ 2 := mul_nonneg h6 h7.le
      have h9 : (2 * (-(a / (c + 1))) * a + (-(a / (c + 1))) ^ 2 * c)
          * (c + 1) ^ 2 = -(a * a * (c + 2)) := by
        field_simp
        ring
      rw [h9] at h8
      linarith
    have h6 : a * a ≤ 0 := by
      have h7 : 0 ≤ a * a * c := mul_nonneg (mul_self_nonneg a) hcnn
      nlinarith [h5, h7]
    have h7 : a * a = 0 := le_antisymm h6 (mul_self_nonneg a)
    exact mul_self_eq_zero.mp h7
  have hw := hzero ((M.toBlocks₁₂)ᵀ *ᵥ x)
  rw [dotProduct_mulVec_eq] at hw
  exact dotProduct_self_eq_zero.mp hw

omit [Fintype β] in
/-- For a PSD block matrix `[[A,B],[Bᵀ,C]]` the cross block lies in the
range of the `(1,1)` block: `∃ Z, A·Z = B`. The normal-equation
rank argument: `ker A ⊆ ker Bᵀ` forces `rank [A B] = rank A`, so the
column space of `[A B]` *is* the column space of `A`. -/
theorem PosSemidef.exists_toBlocks₁₁_mul_eq_toBlocks₁₂ [Finite β]
    {M : Matrix (α ⊕ β) (α ⊕ β) ℝ} (hM : M.PosSemidef) :
    ∃ Z : Matrix α β ℝ, M.toBlocks₁₁ * Z = M.toBlocks₁₂ := by
  classical
  have := Fintype.ofFinite β
  set A := M.toBlocks₁₁ with hA
  set B := M.toBlocks₁₂ with hB
  have hAsymm : Aᵀ = A := by
    ext i j
    have h : M (Sum.inl j) (Sum.inl i) = Mᵀ (Sum.inl i) (Sum.inl j) := rfl
    change M (Sum.inl j) (Sum.inl i) = M (Sum.inl i) (Sum.inl j)
    rw [h, (Matrix.isHermitian_iff_isSymm.mp hM.1).eq]
  -- the juxtaposition [A B] has the kernel of A (transposed picture)
  have hker : LinearMap.ker (Matrix.fromRows Aᵀ Bᵀ).mulVecLin
      = LinearMap.ker A.mulVecLin := by
    ext x
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply,
      Matrix.fromRows_mulVec]
    constructor
    · intro h
      have h1 : (Aᵀ *ᵥ x) = 0 := funext fun i => congrFun h (Sum.inl i)
      rwa [hAsymm] at h1
    · intro h
      have h2 : Bᵀ *ᵥ x = 0 := hM.toBlocks₁₂_transpose_mulVec_eq_zero h
      funext i
      cases i with
      | inl i =>
          change (Aᵀ *ᵥ x) i = 0
          rw [hAsymm, h]
          rfl
      | inr j =>
          change (Bᵀ *ᵥ x) j = 0
          rw [h2]
          rfl
  -- equal kernels ⇒ equal range dimensions (rank–nullity)
  have hfr : Module.finrank ℝ
        (LinearMap.range (Matrix.fromRows Aᵀ Bᵀ).mulVecLin)
      = Module.finrank ℝ (LinearMap.range A.mulVecLin) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker
      (Matrix.fromRows Aᵀ Bᵀ).mulVecLin
    have h2 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [hker] at h1
    omega
  -- transpose: rank [A B] = rank A
  have htr : (Matrix.fromRows Aᵀ Bᵀ).rank = (Matrix.fromCols A B).rank := by
    rw [← Matrix.transpose_fromCols]
    exact Matrix.rank_transpose _
  have hfeq : Module.finrank ℝ (LinearMap.range A.mulVecLin)
      = Module.finrank ℝ
          (LinearMap.range (Matrix.fromCols A B).mulVecLin) := by
    have e1 : (Matrix.fromCols A B).rank
        = Module.finrank ℝ
            (LinearMap.range (Matrix.fromCols A B).mulVecLin) := rfl
    have e2 : (Matrix.fromRows Aᵀ Bᵀ).rank
        = Module.finrank ℝ
            (LinearMap.range (Matrix.fromRows Aᵀ Bᵀ).mulVecLin) := rfl
    rw [← e1, ← htr, e2, hfr]
  -- range inclusion + equal dimension ⇒ equal ranges
  have hle : LinearMap.range A.mulVecLin
      ≤ LinearMap.range (Matrix.fromCols A B).mulVecLin := by
    rintro y ⟨x, rfl⟩
    exact ⟨Sum.elim x 0, by
      change Matrix.fromCols A B *ᵥ Sum.elim x 0 = A *ᵥ x
      rw [Matrix.fromCols_mulVec_sumElim, Matrix.mulVec_zero, add_zero]⟩
  have hreq := Submodule.eq_of_le_of_finrank_eq hle hfeq
  -- read off the columns of B
  have hcol : ∀ j : β, ∃ z : α → ℝ, A *ᵥ z = B *ᵥ Pi.single j 1 := by
    intro j
    have hmem : B *ᵥ Pi.single j 1
        ∈ LinearMap.range (Matrix.fromCols A B).mulVecLin :=
      ⟨Sum.elim 0 (Pi.single j 1), by
        change Matrix.fromCols A B *ᵥ Sum.elim 0 (Pi.single j 1)
          = B *ᵥ Pi.single j 1
        rw [Matrix.fromCols_mulVec_sumElim, Matrix.mulVec_zero, zero_add]⟩
    rw [← hreq] at hmem
    obtain ⟨z, hz⟩ := hmem
    exact ⟨z, by simpa using hz⟩
  choose z hz using hcol
  refine ⟨Matrix.of (fun i j => z j i), ?_⟩
  ext i j
  have h1 : (A * Matrix.of (fun i j => z j i)) i j = (A *ᵥ z j) i := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [h1, hz j, Matrix.mulVec_single_one]
  rfl

end Loading

/-- A kernel vector `x` of the compression `Eᵀ M E` of a PSD matrix `M`
gives the kernel vector `E x` of `M`. -/
lemma PosSemidef.mulVec_eq_zero_of_conj {ι ιa : Type*} [Fintype ι] [Fintype ιa]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    {E : Matrix ι ιa ℝ} {x : ιa → ℝ} (hx : (Eᵀ * M * E) *ᵥ x = 0) :
    M *ᵥ (E *ᵥ x) = 0 := by
  refine (hM.dotProduct_mulVec_zero_iff _).mp
    (show quadForm M (E *ᵥ x) = 0 from ?_)
  rw [quadForm_mulVec, quadForm, hx, dotProduct_zero]

/-- The generalized Schur complement of a PSD form through two test
maps is PSD. -/
lemma PosSemidef.schur_complement_of_congr {ι k₁ k₂ : Type*} [Fintype ι]
    [Finite k₁] [Fintype k₂] [DecidableEq k₂]
    {Sg : Matrix ι ι ℝ} (hSg : Sg.PosSemidef)
    (W₁ : Matrix ι k₁ ℝ) (W₂ : Matrix ι k₂ ℝ)
    (hcorner : (W₂ᵀ * Sg * W₂).PosDef) :
    (W₁ᵀ * Sg * W₁ - W₁ᵀ * Sg * W₂ * (W₂ᵀ * Sg * W₂)⁻¹
      * (W₂ᵀ * Sg * W₁)).PosSemidef := by
  have := Fintype.ofFinite k₁
  have hBu : IsUnit (W₂ᵀ * Sg * W₂).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hcorner.isUnit
  have hBsym : (W₂ᵀ * Sg * W₂)ᵀ = W₂ᵀ * Sg * W₂ :=
    (Matrix.isHermitian_iff_isSymm.mp hcorner.posSemidef.1).eq
  have hSgSym : Sgᵀ = Sg := (Matrix.isHermitian_iff_isSymm.mp hSg.1).eq
  have hherm : (W₁ᵀ * Sg * W₁ - W₁ᵀ * Sg * W₂ * (W₂ᵀ * Sg * W₂)⁻¹
      * (W₂ᵀ * Sg * W₁)).IsHermitian := by
    rw [Matrix.IsHermitian,
      Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_sub]
    congr 1
    · simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
        hSgSym]
      simp only [Matrix.mul_assoc]
    · simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_nonsing_inv, hSgSym, hBsym]
      simp only [Matrix.mul_assoc]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun u => ?_
  rw [star_trivial]
  have hq := hSg.quadForm_nonneg (W₁ *ᵥ u
    - W₂ *ᵥ ((W₂ᵀ * Sg * W₂)⁻¹ *ᵥ ((W₂ᵀ * Sg * W₁) *ᵥ u)))
  have hexp : quadForm Sg (W₁ *ᵥ u
      - W₂ *ᵥ ((W₂ᵀ * Sg * W₂)⁻¹ *ᵥ ((W₂ᵀ * Sg * W₁) *ᵥ u)))
      = u ⬝ᵥ ((W₁ᵀ * Sg * W₁ - W₁ᵀ * Sg * W₂ * (W₂ᵀ * Sg * W₂)⁻¹
          * (W₂ᵀ * Sg * W₁)) *ᵥ u) := by
    unfold quadForm
    rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct,
      sub_dotProduct]
    have e11 : (W₁ *ᵥ u) ⬝ᵥ (Sg *ᵥ (W₁ *ᵥ u))
        = u ⬝ᵥ ((W₁ᵀ * Sg * W₁) *ᵥ u) := by
      rw [mulVec_dotProduct_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have e12 : (W₁ *ᵥ u) ⬝ᵥ (Sg *ᵥ (W₂ *ᵥ ((W₂ᵀ * Sg * W₂)⁻¹
          *ᵥ ((W₂ᵀ * Sg * W₁) *ᵥ u))))
        = u ⬝ᵥ ((W₁ᵀ * Sg * W₂ * (W₂ᵀ * Sg * W₂)⁻¹
            * (W₂ᵀ * Sg * W₁)) *ᵥ u) := by
      rw [mulVec_dotProduct_eq, Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec_mulVec]
      simp only [← Matrix.mul_assoc]
    have e21 : (W₂ *ᵥ ((W₂ᵀ * Sg * W₂)⁻¹
          *ᵥ ((W₂ᵀ * Sg * W₁) *ᵥ u)))
          ⬝ᵥ (Sg *ᵥ (W₁ *ᵥ u))
        = ((W₂ᵀ * Sg * W₂)⁻¹ *ᵥ ((W₂ᵀ * Sg * W₁) *ᵥ u))
          ⬝ᵥ ((W₂ᵀ * Sg * W₁) *ᵥ u) := by
      rw [mulVec_dotProduct_eq]
      simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
    have e22 : (W₂ *ᵥ ((W₂ᵀ * Sg * W₂)⁻¹
          *ᵥ ((W₂ᵀ * Sg * W₁) *ᵥ u)))
          ⬝ᵥ (Sg *ᵥ (W₂ *ᵥ ((W₂ᵀ * Sg * W₂)⁻¹
            *ᵥ ((W₂ᵀ * Sg * W₁) *ᵥ u))))
        = ((W₂ᵀ * Sg * W₂)⁻¹ *ᵥ ((W₂ᵀ * Sg * W₁) *ᵥ u))
          ⬝ᵥ ((W₂ᵀ * Sg * W₁) *ᵥ u) := by
      rw [mulVec_dotProduct_eq]
      simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
      rw [show W₂ᵀ * Sg * W₂ * (W₂ᵀ * Sg * W₂)⁻¹ * W₂ᵀ * Sg * W₁
        = W₂ᵀ * Sg * W₁ by
          rw [Matrix.mul_nonsing_inv _ hBu, Matrix.one_mul]]
    rw [e11, e12, e21, e22, Matrix.sub_mulVec, dotProduct_sub]
    ring
  rw [← hexp]
  exact hq

section Reindex

variable {ι ι2 : Type*}

/-- Positive definiteness is invariant under a symmetric reindexing. -/
lemma posDef_submatrix_equiv (e : ι ≃ ι2) {M : Matrix ι ι ℝ} :
    (M.submatrix ⇑e.symm ⇑e.symm).PosDef ↔ M.PosDef := by
  constructor
  · intro h
    have h1 := h.submatrix (e := ⇑e) e.injective
    rwa [Matrix.submatrix_submatrix, Equiv.symm_comp_self,
      Matrix.submatrix_id_id] at h1
  · intro h
    exact h.submatrix e.symm.injective

end Reindex

section IdentityPartitionVars

variable {ι σ μ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype σ] [DecidableEq σ] [Fintype μ] [DecidableEq μ]

omit [DecidableEq ι] in
/-- An entry of `AᵀDB` is the bilinear form of `D` at the `i`-th column of `A`
and the `j`-th column of `B`. -/
lemma transpose_mul_mul_apply (A : Matrix ι σ ℝ) (D : Matrix ι ι ℝ)
    (B : Matrix ι μ ℝ) (i : σ) (j : μ) :
    (Aᵀ * D * B) i j
      = (A *ᵥ (Pi.single i 1 : σ → ℝ))
          ⬝ᵥ (D *ᵥ (B *ᵥ (Pi.single j 1 : μ → ℝ))) := by
  have hA : A *ᵥ (Pi.single i 1 : σ → ℝ) = fun k => A k i := by
    funext k
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hB : B *ᵥ (Pi.single j 1 : μ → ℝ) = fun l => B l j := by
    funext l
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hA, hB]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec,
    dotProduct]
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

section IdentityPartition

variable {P : Matrix ι σ ℝ} {M : Matrix ι μ ℝ}

omit [DecidableEq σ] [DecidableEq μ] in
/-- Compressing a congruence `H D Hᵀ` by `P`, when `PPᵀ + MMᵀ = 1`: the
compression is the congruence of the `P`-compression of `D` by that of `H`,
plus the three cross terms through `M`. -/
lemma transpose_mul_conj_mul_of_partition (hpart : P * Pᵀ + M * Mᵀ = 1)
    (H D : Matrix ι ι ℝ) :
    Pᵀ * (H * D * Hᵀ) * P
      = (Pᵀ * H * P) * (Pᵀ * D * P) * (Pᵀ * H * P)ᵀ
        + ((Pᵀ * H * P) * (Pᵀ * D * M) * (Pᵀ * H * M)ᵀ
          + (Pᵀ * H * M) * (Mᵀ * D * P) * (Pᵀ * H * P)ᵀ
          + (Pᵀ * H * M) * (Mᵀ * D * M) * (Pᵀ * H * M)ᵀ) := by
    have hPt : (Pᵀ * H * P)ᵀ = Pᵀ * Hᵀ * P := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.mul_assoc]
    have hMt : (Pᵀ * H * M)ᵀ = Mᵀ * Hᵀ * P := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [hPt, hMt]
    calc Pᵀ * (H * D * Hᵀ) * P
        = Pᵀ * (H * ((P * Pᵀ + M * Mᵀ) * D * (P * Pᵀ + M * Mᵀ)) * Hᵀ)
            * P := by
          rw [hpart, Matrix.one_mul, Matrix.mul_one]
    _ = (Pᵀ * H * P) * (Pᵀ * D * P) * (Pᵀ * Hᵀ * P)
        + ((Pᵀ * H * P) * (Pᵀ * D * M) * (Mᵀ * Hᵀ * P)
          + (Pᵀ * H * M) * (Mᵀ * D * P) * (Pᵀ * Hᵀ * P)
          + (Pᵀ * H * M) * (Mᵀ * D * M) * (Mᵀ * Hᵀ * P)) := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        abel

omit [DecidableEq σ] [DecidableEq μ] in
/-- A matrix is the sum of its four blocks with respect to a partition of the
identity `PPᵀ + MMᵀ = 1`. -/
lemma eq_sum_of_partition (hpart : P * Pᵀ + M * Mᵀ = 1)
    (D : Matrix ι ι ℝ) :
    D = P * (Pᵀ * D * P) * Pᵀ + P * (Pᵀ * D * M) * Mᵀ
        + M * (Mᵀ * D * P) * Pᵀ + M * (Mᵀ * D * M) * Mᵀ := by
  calc D = (P * Pᵀ + M * Mᵀ) * D * (P * Pᵀ + M * Mᵀ) := by
        rw [hpart, Matrix.one_mul, Matrix.mul_one]
  _ = P * (Pᵀ * D * P) * Pᵀ + P * (Pᵀ * D * M) * Mᵀ
      + M * (Mᵀ * D * P) * Pᵀ + M * (Mᵀ * D * M) * Mᵀ := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      abel

end IdentityPartition

end IdentityPartitionVars

end Matrix

namespace Matrix

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
  {P₁ : Matrix ι₁ ι₁ ℝ} {P₂ : Matrix ι₂ ι₂ ℝ}

/-- The block-diagonal matrix acts blockwise: `diag(P₁, P₂)x = (P₁x₁, P₂x₂)`. -/
lemma fromBlocks_zero_mulVec (x : ι₁ ⊕ ι₂ → ℝ) :
    fromBlocks P₁ 0 0 P₂ *ᵥ x = Sum.elim (P₁ *ᵥ blk₁ x) (P₂ *ᵥ blk₂ x) := by
  rw [← sumElim_blk x, fromBlocks_mulVec]
  simp

/-- **The kernel of a block-diagonal matrix** is the product of the kernels:
`diag(P₁, P₂)x = 0 ↔ P₁x₁ = 0 ∧ P₂x₂ = 0`. -/
theorem fromBlocks_zero_mulVec_eq_zero_iff (x : ι₁ ⊕ ι₂ → ℝ) :
    fromBlocks P₁ 0 0 P₂ *ᵥ x = 0 ↔ P₁ *ᵥ blk₁ x = 0 ∧ P₂ *ᵥ blk₂ x = 0 := by
  rw [fromBlocks_zero_mulVec]
  constructor
  · intro h
    exact ⟨funext fun i => congrFun h (Sum.inl i), funext fun i => congrFun h (Sum.inr i)⟩
  · rintro ⟨h₁, h₂⟩
    rw [h₁, h₂, Sum.elim_zero_zero]

/-- **The quadratic form of a block-diagonal matrix** splits:
`x' diag(P₁, P₂) x = x₁'P₁x₁ + x₂'P₂x₂`. -/
theorem quadForm_fromBlocks_zero (x : ι₁ ⊕ ι₂ → ℝ) :
    quadForm (fromBlocks P₁ 0 0 P₂) x = quadForm P₁ (blk₁ x) + quadForm P₂ (blk₂ x) := by
  rw [← sumElim_blk x, quadForm_sumElim_eq]
  simp

/-- `diag(1, 0)` has kernel `{0} × ℝ`. -/
example (x : Fin 1 ⊕ Fin 1 → ℝ) :
    fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 (0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ x = 0 ↔
      blk₁ x = 0 := by
  rw [fromBlocks_zero_mulVec_eq_zero_iff]
  simp

/-- The quadratic form of `diag(1, 2)` at `(1, 1)` is `3`. -/
example :
    quadForm (fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 (2 • 1 : Matrix (Fin 1) (Fin 1) ℝ))
      (1 : Fin 1 ⊕ Fin 1 → ℝ) = 3 := by
  rw [quadForm_fromBlocks_zero]
  simp [quadForm, dotProduct]
  norm_num

end Matrix

namespace Matrix

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {M : Matrix (α ⊕ β) (α ⊕ β) ℝ}

omit [Fintype α] [DecidableEq α] in
/-- **The cross block of a PSD matrix lies in the range of the `(2,2)`
block**: `M₁₂ M₂₂⁺ M₂₂ = M₁₂`. The `(2,2)` block of `M` is the `(1,1)` block of
`M` with the two blocks swapped, so `M₂₁ = M₂₂ Z` for some `Z`, and
`M₁₂ = M₂₁ᵀ = Zᵀ M₂₂`; then `Zᵀ M₂₂ M₂₂⁺ M₂₂ = Zᵀ M₂₂`. -/
theorem PosSemidef.toBlocks₁₂_mul_symmPinv_mul_toBlocks₂₂ [Finite α] (hM : M.PosSemidef)
    (h₂₂ : M.toBlocks₂₂.IsHermitian) :
    M.toBlocks₁₂ * Matrix.symmPinv h₂₂ * M.toBlocks₂₂ = M.toBlocks₁₂ := by
  -- the swapped matrix `[[M₂₂, M₂₁], [M₁₂, M₁₁]]`
  have hswap := hM.submatrix (Equiv.sumComm β α)
  obtain ⟨Z, hZ⟩ := hswap.exists_toBlocks₁₁_mul_eq_toBlocks₁₂
  have hZ' : M.toBlocks₂₂ * Z = M.toBlocks₂₁ := hZ
  have h₁₂ : M.toBlocks₁₂ = Zᵀ * M.toBlocks₂₂ := by
    rw [← h₂₂.eq, conjTranspose_eq_transpose_of_trivial, ← transpose_mul, hZ',
      hM.1.toBlocks₂₁_eq_transpose, transpose_transpose]
  rw [h₁₂, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc M.toBlocks₂₂,
    self_mul_symmPinv_mul_self]

/-- **The block-triangular congruence decouples a PSD matrix**: with
`K = M₁₂ M₂₂⁺`, `[[I, −K], [0, I]] M [[I, −K], [0, I]]ᵀ = diag(M₁₁ − K M₂₁, M₂₂)`.
The off-diagonal block is `M₁₂ − K M₂₂ = 0`. -/
theorem PosSemidef.shear_mul_mul_shear_transpose (hM : M.PosSemidef)
    (h₂₂ : M.toBlocks₂₂.IsHermitian) :
    fromBlocks 1 (-(M.toBlocks₁₂ * Matrix.symmPinv h₂₂)) 0 1 * M
        * (fromBlocks 1 (-(M.toBlocks₁₂ * Matrix.symmPinv h₂₂)) 0 1)ᵀ
      = fromBlocks (M.toBlocks₁₁ - M.toBlocks₁₂ * Matrix.symmPinv h₂₂ * M.toBlocks₂₁) 0 0
          M.toBlocks₂₂ := by
  set K := M.toBlocks₁₂ * Matrix.symmPinv h₂₂
  have hK : K * M.toBlocks₂₂ = M.toBlocks₁₂ := hM.toBlocks₁₂_mul_symmPinv_mul_toBlocks₂₂ h₂₂
  have h₂₁ : M.toBlocks₂₁ = M.toBlocks₁₂ᵀ := hM.1.toBlocks₂₁_eq_transpose
  have h₂₂t : M.toBlocks₂₂ᵀ = M.toBlocks₂₂ := by
    rw [← conjTranspose_eq_transpose_of_trivial, h₂₂.eq]
  -- `M₂₁ − M₂₂ Kᵀ = (M₁₂ − K M₂₂)ᵀ = 0`
  have h₂₁K : M.toBlocks₂₁ - M.toBlocks₂₂ * Kᵀ = 0 := by
    rw [h₂₁, ← hK, transpose_mul, h₂₂t, sub_self]
  conv_lhs => rw [← fromBlocks_toBlocks M]
  rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.neg_mul, add_zero, zero_add,
    transpose_one, transpose_zero, transpose_neg, Matrix.mul_one, Matrix.mul_zero,
    Matrix.mul_neg, ← sub_eq_add_neg, hK, sub_self]
  rw [h₂₁K]
  congr 1
  simp

/-- **A block-upper-unipotent congruence keeps the `(2,2)` block**:
`([[I, K], [0, I]] M [[I, K], [0, I]]ᵀ)₂₂ = M₂₂`, since the second block row of
`[[I, K], [0, I]]` is `[0, I]`. -/
theorem toBlocks₂₂_shear_mul_mul_shear_transpose (K : Matrix α β ℝ)
    (M : Matrix (α ⊕ β) (α ⊕ β) ℝ) :
    (fromBlocks 1 K 0 1 * M * (fromBlocks 1 K 0 1)ᵀ).toBlocks₂₂ = M.toBlocks₂₂ := by
  conv_lhs => rw [← fromBlocks_toBlocks M]
  rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, toBlocks_fromBlocks₂₂]
  simp

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
/-- **A block-diagonal matrix with positive definite blocks is positive
definite**: `xᵀ diag(A, D) x = x₁ᵀ A x₁ + x₂ᵀ D x₂`, and `x ≠ 0` makes one of
the two parts nonzero. -/
theorem PosDef.fromBlocks_zero [Finite α] [Finite β] {A : Matrix α α ℝ} {D : Matrix β β ℝ}
    (hA : A.PosDef) (hD : D.PosDef) : (fromBlocks A 0 0 D).PosDef := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have hsplit : ∀ x : α ⊕ β → ℝ, x ⬝ᵥ (fromBlocks A 0 0 D *ᵥ x)
      = (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) + (x ∘ Sum.inr) ⬝ᵥ (D *ᵥ (x ∘ Sum.inr)) := by
    intro x
    conv_lhs => rw [← Sum.elim_comp_inl_inr x]
    rw [fromBlocks_mulVec]
    simp [dotProduct, Fintype.sum_sum_type]
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · simp only [IsHermitian, fromBlocks_conjTranspose, conjTranspose_zero, hA.1.eq, hD.1.eq]
  · rw [star_trivial, hsplit]
    have hA0 := hA.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
    have hD0 := hD.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inr)
    simp only [star_trivial] at hA0 hD0
    by_cases hx₁ : x ∘ Sum.inl = 0
    · have hx₂ : x ∘ Sum.inr ≠ 0 := fun hx₂ => hx (by
        rw [← Sum.elim_comp_inl_inr x, hx₁, hx₂, Sum.elim_zero_zero])
      have := hD.dotProduct_mulVec_pos hx₂
      simp only [star_trivial] at this
      linarith
    · have := hA.dotProduct_mulVec_pos hx₁
      simp only [star_trivial] at this
      linarith

end Matrix
