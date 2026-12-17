/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The two blocks of a vector over a sum index

For a vector `e : ι ⊕ κ → α`, `Matrix.blk₁ e = e ∘ Sum.inl` and
`Matrix.blk₂ e = e ∘ Sum.inr` are its two blocks, so that
`Sum.elim (blk₁ e) (blk₂ e) = e`. This file records their algebra (all by
`rfl`) and the comparison of norms and dot products of a vector with those
of its blocks.
-/

namespace Matrix

variable {ι κ α : Type*}

/-! ### The block projections -/

/-- The first block `e ∘ Sum.inl` of a vector over `ι ⊕ κ`. -/
def blk₁ (e : ι ⊕ κ → α) : ι → α := e ∘ Sum.inl

/-- The second block `e ∘ Sum.inr` of a vector over `ι ⊕ κ`. -/
def blk₂ (e : ι ⊕ κ → α) : κ → α := e ∘ Sum.inr

/-- The entries of the first block are the `Sum.inl` entries of the vector. -/
@[simp] lemma blk₁_apply (e : ι ⊕ κ → α) (i : ι) : blk₁ e i = e (Sum.inl i) := rfl

/-- The entries of the second block are the `Sum.inr` entries of the vector. -/
@[simp] lemma blk₂_apply (e : ι ⊕ κ → α) (i : κ) : blk₂ e i = e (Sum.inr i) := rfl

/-- The first block of `Sum.elim x y` is `x`. -/
@[simp] lemma blk₁_sumElim (x : ι → α) (y : κ → α) : blk₁ (Sum.elim x y) = x := rfl

/-- The second block of `Sum.elim x y` is `y`. -/
@[simp] lemma blk₂_sumElim (x : ι → α) (y : κ → α) : blk₂ (Sum.elim x y) = y := rfl

/-- A vector over `ι ⊕ κ` is reassembled from its two blocks. -/
lemma sumElim_blk (e : ι ⊕ κ → α) : Sum.elim (blk₁ e) (blk₂ e) = e := by
  funext i
  cases i <;> rfl

/-! ### Algebra of the blocks -/

/-- The first block of the zero vector is zero. -/
@[simp] lemma blk₁_zero [Zero α] : blk₁ (0 : ι ⊕ κ → α) = 0 := rfl

/-- The second block of the zero vector is zero. -/
@[simp] lemma blk₂_zero [Zero α] : blk₂ (0 : ι ⊕ κ → α) = 0 := rfl

/-- Taking the first block is additive. -/
@[simp] lemma blk₁_add [Add α] (e f : ι ⊕ κ → α) : blk₁ (e + f) = blk₁ e + blk₁ f := rfl

/-- Taking the second block is additive. -/
@[simp] lemma blk₂_add [Add α] (e f : ι ⊕ κ → α) : blk₂ (e + f) = blk₂ e + blk₂ f := rfl

/-- Taking the first block commutes with subtraction. -/
@[simp] lemma blk₁_sub [Sub α] (e f : ι ⊕ κ → α) : blk₁ (e - f) = blk₁ e - blk₁ f := rfl

/-- Taking the second block commutes with subtraction. -/
@[simp] lemma blk₂_sub [Sub α] (e f : ι ⊕ κ → α) : blk₂ (e - f) = blk₂ e - blk₂ f := rfl

/-- Taking the first block commutes with negation. -/
@[simp] lemma blk₁_neg [Neg α] (e : ι ⊕ κ → α) : blk₁ (-e) = -blk₁ e := rfl

/-- Taking the second block commutes with negation. -/
@[simp] lemma blk₂_neg [Neg α] (e : ι ⊕ κ → α) : blk₂ (-e) = -blk₂ e := rfl

/-- Taking the first block commutes with scalar multiplication. -/
@[simp] lemma blk₁_smul {R : Type*} [SMul R α] (c : R) (e : ι ⊕ κ → α) :
    blk₁ (c • e) = c • blk₁ e := rfl

/-- Taking the second block commutes with scalar multiplication. -/
@[simp] lemma blk₂_smul {R : Type*} [SMul R α] (c : R) (e : ι ⊕ κ → α) :
    blk₂ (c • e) = c • blk₂ e := rfl

/-! ### Norms and dot products of the blocks -/

section Norm

variable [Fintype ι] [Fintype κ] [SeminormedAddCommGroup α]

/-- The sup norm of the first block is at most the sup norm of the vector. -/
lemma norm_blk₁_le (a : ι ⊕ κ → α) : ‖blk₁ a‖ ≤ ‖a‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg a)).mpr fun i => norm_le_pi_norm a (Sum.inl i)

/-- The sup norm of the second block is at most the sup norm of the vector. -/
lemma norm_blk₂_le (a : ι ⊕ κ → α) : ‖blk₂ a‖ ≤ ‖a‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg a)).mpr fun i => norm_le_pi_norm a (Sum.inr i)

/-- The squared sup norm of a vector is at most the sum of the squared sup
norms of its blocks. -/
lemma sq_norm_le_blk (v : ι ⊕ κ → α) : ‖v‖ ^ 2 ≤ ‖blk₁ v‖ ^ 2 + ‖blk₂ v‖ ^ 2 := by
  have hmax : ‖v‖ ≤ max ‖blk₁ v‖ ‖blk₂ v‖ := by
    refine (pi_norm_le_iff_of_nonneg (le_max_iff.mpr (Or.inl (norm_nonneg _)))).mpr
      fun i => ?_
    cases i with
    | inl i => exact (norm_le_pi_norm (blk₁ v) i).trans (le_max_left _ _)
    | inr i => exact (norm_le_pi_norm (blk₂ v) i).trans (le_max_right _ _)
  have hsq : ‖v‖ ^ 2 ≤ max ‖blk₁ v‖ ‖blk₂ v‖ ^ 2 := by
    have h0 : (0 : ℝ) ≤ ‖v‖ := norm_nonneg v
    gcongr
  rcases max_cases ‖blk₁ v‖ ‖blk₂ v‖ with ⟨heq, -⟩ | ⟨heq, -⟩ <;>
    rw [heq] at hsq <;> nlinarith [sq_nonneg ‖blk₁ v‖, sq_nonneg ‖blk₂ v‖]

end Norm

/-- The squared Euclidean length of the second block is at most that of the
whole vector. -/
lemma blk₂_dotProduct_self_le [Fintype ι] [Fintype κ] (a : ι ⊕ κ → ℝ) :
    blk₂ a ⬝ᵥ blk₂ a ≤ a ⬝ᵥ a := by
  simp only [dotProduct, Fintype.sum_sum_type, blk₂, Function.comp]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => mul_self_nonneg _)

end Matrix
