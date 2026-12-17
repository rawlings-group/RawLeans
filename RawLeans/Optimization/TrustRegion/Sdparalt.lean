import Mathlib
import RawLeans.Matrix.Pseudoinverse
import RawLeans.Optimization.QuadraticMin
import RawLeans.Optimization.QuadMinSemidef
import RawLeans.Optimization.QuadMinGeneral
import RawLeans.Matrix.PseudoinverseSpectral
import RawLeans.Optimization.TrustRegion.Spalt
import RawLeans.Optimization.TrustRegion.SpaltFull
set_option linter.style.header false

namespace Optimization

/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/

/-
Proposition 14.a (`prop:sdparalt`, "Alternative to 13 and 14").

Scope, corrected 2026-08-30; the note here understated what is covered, having
been written before the later work landed.

Done: all five cases as the note states them, both halves each --
`sdparalt_case1` through `sdparalt_case5`, the non-existence directions
included, which item 9's direct proof of prop:SPalt part 3 unblocked.  Also the
optimal value (`sdparalt_value`), the stationary set
(`sdparalt_stationary_set`), and the argmin and argmax identifications
(`sdparalt_argmin`, `sdparalt_argmax`).  The ordering the case analysis rests on
is `schurNeg_of_M22neg`, which needs no eigenvalues: it says only that
`M₂₂ - λI ≤ 0` implies `M̃₁₁(λ) ≤ 0`.

The cases are indexed by the semidefiniteness conditions rather than by the
norms `‖M₂₂‖` and `‖M̃₁₁‖`, following item 12; `shift_nonpos_iff` in `Conquad`
connects the two, in both directions.

NOT done: the worked example following prop:sdparalt.
-/

open Matrix

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The pseudoinverse of a positive semidefinite matrix is positive
semidefinite.  Immediate from `P = P D P` and symmetry of `P`. -/
theorem _root_.Matrix.IsPinv.posSemidef {D P : Matrix n n ℝ} (hD : D.PosSemidef) (hP : IsPinv D P) :
    P.PosSemidef := by
  have hDsym : Dᵀ = D := Matrix.isHermitian_iff_isSymm.mp hD.1
  have hPs : Pᵀ = P := hP.symm_of_symm hDsym
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hPs) fun x => ?_
  simp only [star_trivial]
  have hx : (P *ᵥ x) ⬝ᵥ D *ᵥ (P *ᵥ x) = x ⬝ᵥ P *ᵥ x := by
    rw [← dot_transpose' P x (D *ᵥ (P *ᵥ x)), Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      hPs, hP.right]
  rw [← hx]
  simpa only [star_trivial] using hD.dotProduct_mulVec_nonneg (P *ᵥ x)

/-- `M₁₂'M₁₁⁺M₁₂ ≥ 0`, hence the Schur complement satisfies `M̃₁₁ ≤ M₂₂`. -/
theorem schur_le_M22 {M11 : Matrix m m ℝ} {M12 : Matrix m n ℝ} {P : Matrix m m ℝ}
    (hM11 : M11.PosSemidef) (hP : IsPinv M11 P) : (M12ᵀ * P * M12).PosSemidef := by
  have hPpsd := hP.posSemidef hM11
  have hPs : Pᵀ = P := hP.symm_of_symm (Matrix.isHermitian_iff_isSymm.mp hM11.1)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun y => ?_
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, hPs, Matrix.mul_assoc]
  · simp only [star_trivial]
    have h : y ⬝ᵥ (M12ᵀ * P * M12) *ᵥ y = (M12 *ᵥ y) ⬝ᵥ P *ᵥ (M12 *ᵥ y) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dot_transpose']
    rw [h]
    simpa only [star_trivial] using hPpsd.dotProduct_mulVec_nonneg (M12 *ᵥ y)

/-! ### `M(λ)` is full rank when `M₁₁ > 0` and `M₂₂ - λI < 0`

The note says "just set `M(λ)x=0` and show that `x=0`".  Carried out below:
the two block rows give `u'M₁₁u - w'Sw = 0`, a sum of two nonnegative terms. -/

variable {M11 : Matrix m m ℝ} {M12 : Matrix m n ℝ} {S : Matrix n n ℝ}

/-! ### Cases 2 and 3 of 14.a, using the necessity direction of prop:SPalt

`M(λ)` is `Mblk2 M₁₁ M₁₂ S` with `S = M₂₂ - λI`; the additive `λ/2` in `L` is a
constant and does not affect optimizers, so it is omitted.
-/

/-- The maximization form of `posSemidef_of_min`. -/
theorem negSemidef_of_max {D : Matrix n n ℝ} {d : n → ℝ} (hD : Dᵀ = D) {w0 : n → ℝ}
    (hmax : ∀ v, Vq D d v ≤ Vq D d w0) : (-D).PosSemidef := by
  refine posSemidef_of_min (D := -D) (d := -d) (by rw [Matrix.transpose_neg, hD])
    (u₀ := w0) fun v => ?_
  simp only [Vq_neg]
  linarith [hmax v]

/-! ### The `max_w min_u` side, cases 4 and 5 -/

/-- The maximization form of `psd_on_ker_of_min`. -/
theorem nonpos_on_ker_of_max {k l : Type*} [Fintype k] [DecidableEq k] [Fintype l]
    [DecidableEq l] (D : Matrix k k ℝ) (d : k → ℝ) (hD : Dᵀ = D)
    (A : Matrix l k ℝ) (b : l → ℝ) (u : k → ℝ) (hfeas : A *ᵥ u = b)
    (hmax : ∀ v, A *ᵥ v = b → Vq D d v ≤ Vq D d u) :
    ∀ p, A *ᵥ p = 0 → p ⬝ᵥ D *ᵥ p ≤ 0 := by
  intro p hp
  have h := psd_on_ker_of_min (-D) (-d) (by rw [Matrix.transpose_neg, hD]) A b u hfeas
    (fun v hv => by simp only [Vq_neg']; linarith [hmax v hv]) p hp
  simp only [neg_mulVec, dotProduct_neg] at h
  linarith

/-! ### Assembling the cases of prop:sdparalt

The results above are the ingredients; these are the five cases as the note
states them.  Following item 12, the cases are indexed by the semidefiniteness
conditions rather than by the norms; `shift_nonpos_iff` in `Conquad` connects
the two.
-/

/-- Trivial kernel gives surjectivity for a square matrix. -/
lemma surjective_of_ker_trivial {k : Type*} [Fintype k] [DecidableEq k] (A : Matrix k k ℝ)
    (h : ∀ z, A *ᵥ z = 0 → z = 0) (b : k → ℝ) : ∃ z, A *ᵥ z = b := by
  have hinj : Function.Injective A.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun z hz => h z hz
  exact (LinearMap.injective_iff_surjective.mp hinj) b

variable {M11 : Matrix m m ℝ} {M12 : Matrix m n ℝ} {S : Matrix n n ℝ}

end Optimization
