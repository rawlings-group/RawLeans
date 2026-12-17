/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import RawLeans.Matrix.EuclideanNorm

/-!
# Matrix square roots, the inverse square root `M^{-1/2}`, and the spectral norm

For `S ⪰ 0` the square root `S^{1/2}` is Mathlib's continuous-functional-calculus
square root `CFC.sqrt S` (under `open scoped MatrixOrder`): the unique PSD
matrix with `S^{1/2}S^{1/2} = S`. For `M ≻ 0` the inverse square root is
`M^{-1/2} = CFC.sqrt M⁻¹`. This file gives their calculus:

* `Matrix.transpose_sqrt`, `Matrix.posSemidef_sqrt`,
  `Matrix.PosSemidef.sqrt_mul_self`: `S^{1/2}` is symmetric, PSD, and squares
  back to `S`; `Matrix.PosSemidef.quadForm_eq_norm₂_sqrt_mulVec_sq`:
  `x'Sx = ‖S^{1/2}x‖₂²`, hence `ker S^{1/2} = ker S`
  (`Matrix.PosSemidef.sqrt_mulVec_eq_zero_iff`);
* `Matrix.PosSemidef.opNorm₂_eq_eigMax`: `‖S‖₂ = λ̄(S)` for `S ⪰ 0`, and the
  monotonicity `Matrix.PosSemidef.opNorm₂_le_of_sub` (`0 ⪯ A ⪯ B` gives
  `‖A‖₂ ≤ ‖B‖₂`);
* `Matrix.PosDef.opNorm₂_inv`: `‖M⁻¹‖₂ = 1/λ̲(M)`, and with it
  `Matrix.PosDef.norm₂_sq_le_opNorm₂_inv_mul_quadForm`: `‖x‖₂² ≤ ‖M⁻¹‖₂ x'Mx`;
* `Matrix.PosDef.opNorm₂_mul_sqrt_inv_sq`, `‖X M^{-1/2}‖₂² = ‖X M⁻¹ X'‖₂`, and
  `Matrix.PosDef.opNorm₂_sqrt_inv_sq`, `‖M^{-1/2}‖₂² = 1/λ̲(M)`;
* the congruence bound `Matrix.PosDef.opNorm₂_mul_sqrt_inv_sq_le`: if
  `M ⪰ α B'B` with `α > 0`, then `‖B M^{-1/2}‖₂² ≤ 1/α`;
* `Matrix.PosDef.norm₂_sqrt_inv_mulVec_sq`: `‖M^{-1/2}x‖₂² = x'M⁻¹x`.
-/

namespace Matrix

open scoped MatrixOrder

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ### The square root of a PSD matrix -/

section Sqrt

variable {S : Matrix ι ι ℝ}

open scoped Classical in
/-- The square root of a PSD matrix squares back to it: `S^{1/2} S^{1/2} = S`. -/
lemma PosSemidef.sqrt_mul_self (hS : S.PosSemidef) : CFC.sqrt S * CFC.sqrt S = S :=
  CFC.sqrt_mul_sqrt_self S hS.nonneg

open scoped Classical in
/-- The square root of a matrix is PSD. -/
lemma posSemidef_sqrt (S : Matrix ι ι ℝ) : (CFC.sqrt S).PosSemidef :=
  nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)

open scoped Classical in
/-- The square root of a matrix is symmetric: `(S^{1/2})' = S^{1/2}`. -/
lemma transpose_sqrt (S : Matrix ι ι ℝ) : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
  simpa [conjTranspose_eq_transpose_of_trivial] using (posSemidef_sqrt S).1.eq

open scoped Classical in
/-- `x'Sx = ‖S^{1/2}x‖₂²` for `S ⪰ 0`. -/
lemma PosSemidef.quadForm_eq_norm₂_sqrt_mulVec_sq (hS : S.PosSemidef) (x : ι → ℝ) :
    quadForm S x = norm₂ (CFC.sqrt S *ᵥ x) ^ 2 := by
  rw [norm₂_sq, mulVec_dotProduct_eq, transpose_sqrt, mulVec_mulVec, hS.sqrt_mul_self, quadForm]

open scoped Classical in
/-- **`ker S^{1/2} = ker S`** for `S ⪰ 0`: `S = S^{1/2}S^{1/2}` gives one
inclusion, and `‖S^{1/2}v‖₂² = v'Sv` the other. -/
lemma PosSemidef.sqrt_mulVec_eq_zero_iff (hS : S.PosSemidef) {v : ι → ℝ} :
    CFC.sqrt S *ᵥ v = 0 ↔ S *ᵥ v = 0 := by
  constructor
  · intro h
    rw [← hS.sqrt_mul_self, ← mulVec_mulVec, h, mulVec_zero]
  · intro h
    have hnorm : norm₂ (CFC.sqrt S *ᵥ v) ^ 2 = 0 := by
      rw [← hS.quadForm_eq_norm₂_sqrt_mulVec_sq, quadForm, h, dotProduct_zero]
    exact norm₂_eq_zero_iff.mp (pow_eq_zero_iff two_ne_zero |>.mp hnorm)

end Sqrt

variable [DecidableEq ι] [DecidableEq κ]

/-! ### The spectral norm of a PSD matrix -/

section PSDNorm

/-- An `eigMax` congruence: equal symmetric matrices have equal `λ̄`. -/
private lemma eigMax_congr {P Q : Matrix ι ι ℝ} (hPQ : P = Q) (hP : P.IsHermitian)
    (hQ : Q.IsHermitian) : eigMax hP = eigMax hQ := by
  subst hPQ
  rfl

/-- **The spectral norm of a PSD matrix is its largest eigenvalue**: `‖S‖₂ = λ̄(S)`.
With `y = S^{1/2}x`, `‖Sx‖₂² = y'Sy ≤ λ̄ y'y = λ̄ x'Sx ≤ λ̄²‖x‖₂²`; the other
direction is `λ̄(S) ≤ ‖S‖₂` for every symmetric `S`. -/
theorem PosSemidef.opNorm₂_eq_eigMax {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    opNorm₂ S = eigMax hS.1 := by
  refine le_antisymm (opNorm₂_le_of_forall S hS.eigMax_nonneg fun x => ?_)
    hS.1.eigMax_le_opNorm₂
  set y := CFC.sqrt S *ᵥ x with hy
  have hSx : S *ᵥ x = CFC.sqrt S *ᵥ y := by rw [hy, mulVec_mulVec, hS.sqrt_mul_self]
  have hlam := hS.eigMax_nonneg
  -- `‖Sx‖₂² = y'Sy ≤ λ̄ ‖y‖₂² = λ̄ x'Sx ≤ λ̄² ‖x‖₂²`
  have hsq : norm₂ (S *ᵥ x) ^ 2 ≤ (eigMax hS.1 * norm₂ x) ^ 2 := by
    calc norm₂ (S *ᵥ x) ^ 2 = quadForm S y := by
          rw [hSx, hS.quadForm_eq_norm₂_sqrt_mulVec_sq]
      _ ≤ eigMax hS.1 * (y ⬝ᵥ y) := quadForm_le_eigMax_dotProduct hS.1 y
      _ = eigMax hS.1 * quadForm S x := by
          rw [← norm₂_sq, hy, hS.quadForm_eq_norm₂_sqrt_mulVec_sq]
      _ ≤ eigMax hS.1 * (eigMax hS.1 * (x ⬝ᵥ x)) :=
          mul_le_mul_of_nonneg_left (quadForm_le_eigMax_dotProduct hS.1 x) hlam
      _ = (eigMax hS.1 * norm₂ x) ^ 2 := by rw [mul_pow, norm₂_sq]; ring
  exact (pow_le_pow_iff_left₀ (norm₂_nonneg _) (mul_nonneg hlam (norm₂_nonneg x))
    two_ne_zero).mp hsq

/-- **Monotonicity of the spectral norm on PSD matrices**: `0 ⪯ A ⪯ B` gives
`‖A‖₂ ≤ ‖B‖₂`. At a unit vector attaining `λ̄(A)`, `‖A‖₂ = x'Ax ≤ x'Bx ≤ ‖B‖₂`. -/
theorem PosSemidef.opNorm₂_le_of_sub {A B : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (hBA : (B - A).PosSemidef) : opNorm₂ A ≤ opNorm₂ B := by
  rw [hA.opNorm₂_eq_eigMax]
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [eigMax, Real.iSup_of_isEmpty]
    exact opNorm₂_nonneg B
  obtain ⟨x, hx1, hxmax⟩ := exists_unit_quadForm_eq_eigMax hA.1
  have hx_norm : norm₂ x = 1 := by rw [norm₂, hx1, Real.sqrt_one]
  have hgap : quadForm A x ≤ quadForm B x := by
    have h := hBA.quadForm_nonneg x
    rw [quadForm, sub_mulVec, dotProduct_sub] at h
    rw [quadForm, quadForm]
    linarith
  calc eigMax hA.1 = quadForm A x := hxmax.symm
    _ ≤ quadForm B x := hgap
    _ ≤ opNorm₂ B * norm₂ x ^ 2 := quadForm_le_opNorm₂_mul_sq B x
    _ = opNorm₂ B := by rw [hx_norm, one_pow, mul_one]

/-- **`‖M⁻¹‖₂ = 1/λ̲(M)`** for `M ≻ 0`: `‖M⁻¹‖₂ = λ̄(M⁻¹)` and
`λ̲(M) = λ̲((M⁻¹)⁻¹) = 1/λ̄(M⁻¹)`. On the empty index both sides are `0`. -/
theorem PosDef.opNorm₂_inv {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    opNorm₂ M⁻¹ = (eigMin hM.1)⁻¹ := by
  rw [hM.inv.posSemidef.opNorm₂_eq_eigMax]
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [eigMax, eigMin, Real.iSup_of_isEmpty, Real.iInf_of_isEmpty]
  have hinv := eigMin_inv hM.inv
  have hMM : M⁻¹⁻¹ = M := nonsing_inv_nonsing_inv M (isUnit_iff_ne_zero.mpr hM.det_pos.ne')
  have hcongr : eigMin hM.inv.inv.1 = eigMin hM.1 := by
    have : ∀ (P Q : Matrix ι ι ℝ) (hPQ : P = Q) (hP : P.IsHermitian) (hQ : Q.IsHermitian),
        eigMin hP = eigMin hQ := fun P Q hPQ _ _ => by subst hPQ; rfl
    exact this _ _ hMM _ _
  rw [hcongr] at hinv
  rw [hinv, inv_inv]

/-- **The lower Rayleigh bound in the spectral norm**: for `M ≻ 0`,
`‖x‖₂² ≤ ‖M⁻¹‖₂ · x'Mx`, since `λ̲(M)‖x‖₂² ≤ x'Mx` and `‖M⁻¹‖₂ = 1/λ̲(M)`
(`PosDef.opNorm₂_inv`). -/
theorem PosDef.norm₂_sq_le_opNorm₂_inv_mul_quadForm {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (x : ι → ℝ) : norm₂ x ^ 2 ≤ opNorm₂ M⁻¹ * quadForm M x := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [Subsingleton.elim x 0, norm₂_zero, quadForm_zero_right]
    simp
  -- `λ̲(M) > 0`, attained at a unit vector
  obtain ⟨v, hv_unit, hv_min⟩ := exists_unit_quadForm_eq_eigMin hM.1
  have hv_ne : v ≠ 0 := fun hv => by simp [hv] at hv_unit
  have hmin_pos : 0 < eigMin hM.1 := hv_min ▸ hM.quadForm_pos hv_ne
  rw [hM.opNorm₂_inv, norm₂_sq, inv_mul_eq_div, le_div_iff₀ hmin_pos, mul_comm]
  exact eigMin_dotProduct_le_quadForm hM.1 x

end PSDNorm

/-! ### The inverse square root -/

section InvSqrt

variable {M : Matrix ι ι ℝ}

/-- `M^{-1/2} M^{-1/2} = M⁻¹` for `M ≻ 0`. -/
lemma PosDef.sqrt_inv_mul_self (hM : M.PosDef) : CFC.sqrt M⁻¹ * CFC.sqrt M⁻¹ = M⁻¹ :=
  hM.inv.posSemidef.sqrt_mul_self

/-- `M^{-1/2} M M^{-1/2} = I` for `M ≻ 0`: `M^{-1/2}` is invertible with
`(M^{-1/2})⁻¹(M^{-1/2})⁻¹ = (M⁻¹)⁻¹ = M`. -/
lemma PosDef.sqrt_inv_mul_mul_sqrt_inv (hM : M.PosDef) :
    CFC.sqrt M⁻¹ * M * CFC.sqrt M⁻¹ = 1 := by
  set R := CFC.sqrt M⁻¹
  have hRR : R * R = M⁻¹ := hM.sqrt_inv_mul_self
  have hMdet : IsUnit M.det := isUnit_iff_ne_zero.mpr hM.det_pos.ne'
  have hRdet : IsUnit R.det := by
    have h := hM.inv.det_pos
    rw [← hRR, det_mul] at h
    exact isUnit_iff_ne_zero.mpr fun h0 => by rw [h0, zero_mul] at h; exact lt_irrefl 0 h
  -- `M = (RR)⁻¹ = R⁻¹R⁻¹`
  have hM_eq : M = R⁻¹ * R⁻¹ := by
    rw [← mul_inv_rev, hRR, nonsing_inv_nonsing_inv M hMdet]
  rw [hM_eq, ← Matrix.mul_assoc, mul_nonsing_inv R hRdet, Matrix.one_mul,
    nonsing_inv_mul R hRdet]

/-- **`‖M^{-1/2}x‖₂² = x'M⁻¹x`** for `M ≻ 0`. -/
lemma PosDef.norm₂_sqrt_inv_mulVec_sq (hM : M.PosDef) (x : ι → ℝ) :
    norm₂ (CFC.sqrt M⁻¹ *ᵥ x) ^ 2 = x ⬝ᵥ (M⁻¹ *ᵥ x) :=
  (hM.inv.posSemidef.quadForm_eq_norm₂_sqrt_mulVec_sq x).symm

/-- **`‖X M^{-1/2}‖₂² = ‖X M⁻¹ X'‖₂`** for `M ≻ 0`: both are `λ̄(X M⁻¹ X')`,
since `(X M^{-1/2})(X M^{-1/2})' = X M⁻¹ X'` and `X M⁻¹ X' ⪰ 0`. -/
theorem PosDef.opNorm₂_mul_sqrt_inv_sq (hM : M.PosDef) (X : Matrix κ ι ℝ) :
    opNorm₂ (X * CFC.sqrt M⁻¹) ^ 2 = opNorm₂ (X * M⁻¹ * Xᵀ) := by
  have hgram : X * CFC.sqrt M⁻¹ * (X * CFC.sqrt M⁻¹)ᵀ = X * M⁻¹ * Xᵀ := by
    rw [transpose_mul, transpose_sqrt, Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt M⁻¹),
      hM.sqrt_inv_mul_self, ← Matrix.mul_assoc]
  have hpsd : (X * M⁻¹ * Xᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      hM.inv.posSemidef.mul_mul_conjTranspose_same X
  rw [opNorm₂_sq, hpsd.opNorm₂_eq_eigMax]
  exact eigMax_congr hgram _ _

/-- **`‖M^{-1/2}‖₂² = 1/λ̲(M)`** for `M ≻ 0`. -/
theorem PosDef.opNorm₂_sqrt_inv_sq (hM : M.PosDef) :
    opNorm₂ (CFC.sqrt M⁻¹) ^ 2 = (eigMin hM.1)⁻¹ := by
  have h := hM.opNorm₂_mul_sqrt_inv_sq (1 : Matrix ι ι ℝ)
  rw [Matrix.one_mul, Matrix.one_mul, transpose_one, Matrix.mul_one] at h
  rw [h, hM.opNorm₂_inv]

/-- **The congruence bound**: if `M ⪰ α B'B` with `α > 0` and `M ≻ 0`, then
`‖B M^{-1/2}‖₂² ≤ 1/α`. Congruence by `M^{-1/2}` turns `M ⪰ α B'B` into
`I ⪰ α (B M^{-1/2})'(B M^{-1/2})`: for every `x`, with `y = M^{-1/2}x`,
`α‖By‖₂² ≤ y'My = ‖x‖₂²`. -/
theorem PosDef.opNorm₂_mul_sqrt_inv_sq_le (hM : M.PosDef) (B : Matrix κ ι ℝ) {α : ℝ}
    (hα : 0 < α) (hMB : (M - α • (Bᵀ * B)).PosSemidef) :
    opNorm₂ (B * CFC.sqrt M⁻¹) ^ 2 ≤ α⁻¹ := by
  have hbound : opNorm₂ (B * CFC.sqrt M⁻¹) ≤ Real.sqrt α⁻¹ := by
    refine opNorm₂_le_of_forall _ (Real.sqrt_nonneg _) fun x => ?_
    set y := CFC.sqrt M⁻¹ *ᵥ x with hy
    -- `y'My = x'(M^{-1/2} M M^{-1/2})x = ‖x‖₂²`
    have hyMy : quadForm M y = x ⬝ᵥ x := by
      rw [hy, quadForm_mulVec, transpose_sqrt, hM.sqrt_inv_mul_mul_sqrt_inv, quadForm,
        one_mulVec]
    -- `α‖By‖₂² ≤ y'My`
    have hαBy : α * norm₂ (B *ᵥ y) ^ 2 ≤ quadForm M y := by
      have h := hMB.quadForm_nonneg y
      rw [quadForm, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul,
        ← mulVec_mulVec, dotProduct_mulVec_eq Bᵀ, transpose_transpose, ← norm₂_sq] at h
      rw [quadForm]
      linarith
    have hsq : norm₂ ((B * CFC.sqrt M⁻¹) *ᵥ x) ^ 2 ≤ (Real.sqrt α⁻¹ * norm₂ x) ^ 2 := by
      rw [← mulVec_mulVec, ← hy, mul_pow, Real.sq_sqrt (inv_nonneg.mpr hα.le), norm₂_sq x,
        ← hyMy]
      rw [inv_mul_eq_div, le_div_iff₀ hα]
      linarith
    exact (pow_le_pow_iff_left₀ (norm₂_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (norm₂_nonneg x)) two_ne_zero).mp hsq
  calc opNorm₂ (B * CFC.sqrt M⁻¹) ^ 2 ≤ Real.sqrt α⁻¹ ^ 2 :=
        pow_le_pow_left₀ (opNorm₂_nonneg _) hbound 2
    _ = α⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hα.le)

end InvSqrt

/-- A non-vacuous instance of the identities: `I ≻ 0` on `Fin 2`, so
`‖I^{-1/2}‖₂² = 1/λ̲(I)`. -/
example :
    opNorm₂ (CFC.sqrt (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹) ^ 2
      = (eigMin (PosDef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef).1)⁻¹ :=
  PosDef.one.opNorm₂_sqrt_inv_sq

end Matrix
