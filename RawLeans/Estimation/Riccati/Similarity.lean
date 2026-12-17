/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/
import RawLeans.Estimation.Riccati.Strong
import RawLeans.Matrix.Topology
import RawLeans.Matrix.Spectral.Splitting

/-!
# The filter Riccati map under a change of state coordinates

A change of state coordinates `x̃ = T x`, with a left inverse `T⁺`
(`T⁺ T = 1`), sends the data `(A, C, Q_w)` of the filter Riccati map to
`(T A T⁺, C T⁺, T Q_w Tᵀ)` and a covariance `Σ` to `T Σ Tᵀ`. The map is
covariant:

* `riccatiStep_conj`: `R̃(T Σ Tᵀ) = T R(Σ) Tᵀ`;
* `errMap_conj`: `F̃(T Σ Tᵀ) = T F(Σ) T⁺`;
* `riccatiIter_conj` and `errProd_conj`: the same along the iterates from
  a congruent seed;
* `tendsto_riccatiIter_conj_iff`: with a two-sided inverse, the iterates
  converge in one set of coordinates exactly when they converge in the
  other;
* similar matrices have the same complex spectrum
  (`Matrix.spectrum_complexify_conj`), so the error maps keep their spectra;
* `isStrongRiccatiSolution_conj_iff`: strong solutions correspond.

Only the left inverse is needed for the one-step identities: the innovation
covariance `C T⁺ (T Σ Tᵀ) T⁺ᵀ Cᵀ + R = CΣCᵀ + R` is unchanged. The index
types of the two coordinate systems may differ, as they do for a
block-structured frame such as `Fin n₁ ⊕ Fin n₂`.
-/

namespace Matrix

/-- A congruence `X ↦ T X Tᵀ` with a left inverse is undone by `T⁺`. -/
lemma conj_conj_of_mul_eq_one {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι']
    {T : Matrix ι' ι ℝ} {Tinv : Matrix ι ι' ℝ} (hT : Tinv * T = 1) (X : Matrix ι ι ℝ) :
    Tinv * (T * X * Tᵀ) * Tinvᵀ = X := by
  have hTt : Tᵀ * Tinvᵀ = 1 := by rw [← transpose_mul, hT, transpose_one]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Tinv T, hT, Matrix.one_mul, hTt, Matrix.mul_one]


/-- A congruence with a left-invertible `T` moves a kernel with `T⁻ᵀ`:
`(T Σ Tᵀ) v = 0 ↔ Σ (Tᵀ v) = 0`. -/
lemma conj_mulVec_eq_zero_iff {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι']
    {T : Matrix ι' ι ℝ} {Tinv : Matrix ι ι' ℝ} (hT : Tinv * T = 1) (Sg : Matrix ι ι ℝ)
    (v : ι' → ℝ) :
    (T * Sg * Tᵀ) *ᵥ v = 0 ↔ Sg *ᵥ (Tᵀ *ᵥ v) = 0 := by
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  constructor
  · intro h
    have h' := congrArg (Tinv *ᵥ ·) h
    simp only [mulVec_zero] at h'
    rwa [mulVec_mulVec, hT, one_mulVec] at h'
  · intro h
    rw [h, mulVec_zero]

/-- **A kernel condition is coordinate-free** when the subspace moves with
`T⁺ᵀ`, as the kernel of a congruence does: for a two-sided inverse `T⁺` and
`v ∈ 𝒳' ↔ Tᵀ v ∈ 𝒳`, `ker (T Σ Tᵀ) ∩ 𝒳' = {0}` exactly when `ker Σ ∩ 𝒳 = {0}`. -/
theorem kerDisjoint_conj_iff {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι']
    [DecidableEq ι'] {T : Matrix ι' ι ℝ} {Tinv : Matrix ι ι' ℝ} (hT : Tinv * T = 1)
    (hT' : T * Tinv = 1) (Sg : Matrix ι ι ℝ) {X : Submodule ℝ (ι → ℝ)}
    {X' : Submodule ℝ (ι' → ℝ)} (hX : ∀ v, v ∈ X' ↔ Tᵀ *ᵥ v ∈ X) :
    (∀ v, (T * Sg * Tᵀ) *ᵥ v = 0 → v ∈ X' → v = 0) ↔ ∀ w, Sg *ᵥ w = 0 → w ∈ X → w = 0 := by
  have hTt : Tinvᵀ * Tᵀ = 1 := by rw [← transpose_mul, hT', transpose_one]
  have hTt' : Tᵀ * Tinvᵀ = 1 := by rw [← transpose_mul, hT, transpose_one]
  constructor
  · intro h w hw hwX
    -- `w = Tᵀ (T⁺ᵀ w)`
    have hw_eq : w = Tᵀ *ᵥ (Tinvᵀ *ᵥ w) := by rw [mulVec_mulVec, hTt', one_mulVec]
    rw [hw_eq] at hw hwX ⊢
    rw [h _ ((conj_mulVec_eq_zero_iff hT _ _).mpr hw) ((hX _).mpr hwX), mulVec_zero]
  · intro h v hv hvX
    have hzero := h _ ((conj_mulVec_eq_zero_iff hT _ _).mp hv) ((hX v).mp hvX)
    rw [← one_mulVec v, ← hTt, ← mulVec_mulVec, hzero, mulVec_zero]

end Matrix

namespace Estimation

open Matrix Filter Topology

variable {ι ι' κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  [Fintype κ] [DecidableEq κ]

variable {C : Matrix κ ι ℝ} {R : Matrix κ κ ℝ} {T : Matrix ι' ι ℝ} {Tinv : Matrix ι ι' ℝ}

omit [DecidableEq ι'] [Fintype κ] [DecidableEq κ] in
/-- The innovation covariance is unchanged by a change of coordinates:
`(C T⁺)(T Σ Tᵀ)(C T⁺)ᵀ + R = CΣCᵀ + R`. -/
lemma innovCov_conj (hT : Tinv * T = 1) (Sg : Matrix ι ι ℝ) :
    innovCov (C * Tinv) R (T * Sg * Tᵀ) = innovCov C R Sg := by
  have hTt : Tᵀ * Tinvᵀ = 1 := by rw [← transpose_mul, hT, transpose_one]
  unfold innovCov
  rw [transpose_mul, Matrix.mul_assoc C Tinv, ← Matrix.mul_assoc Tinv, ← Matrix.mul_assoc Tinv,
    hT, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc Sg, ← Matrix.mul_assoc Tᵀ, hTt,
    Matrix.one_mul, ← Matrix.mul_assoc]

omit [DecidableEq ι'] in
/-- The Kalman gain transforms as a state vector: `K̃ = T K`. -/
lemma kalmanGain_conj (hT : Tinv * T = 1) (Sg : Matrix ι ι ℝ) :
    kalmanGain (C * Tinv) R (T * Sg * Tᵀ) = T * kalmanGain C R Sg := by
  have hTt : Tᵀ * Tinvᵀ = 1 := by rw [← transpose_mul, hT, transpose_one]
  unfold kalmanGain
  rw [innovCov_conj hT, transpose_mul, ← Matrix.mul_assoc (T * Sg * Tᵀ), Matrix.mul_assoc _ Tᵀ,
    hTt, Matrix.mul_one, Matrix.mul_assoc T, Matrix.mul_assoc T]

omit [DecidableEq ι'] in
/-- The measurement update is covariant: `Ũ(T Σ Tᵀ) = T U(Σ) Tᵀ`. -/
lemma measUpdate_conj (hT : Tinv * T = 1) (Sg : Matrix ι ι ℝ) :
    measUpdate (C * Tinv) R (T * Sg * Tᵀ) = T * measUpdate C R Sg * Tᵀ := by
  have hTt : Tᵀ * Tinvᵀ = 1 := by rw [← transpose_mul, hT, transpose_one]
  have hCT : C * Tinv * (T * Sg * Tᵀ) = C * Sg * Tᵀ := by
    rw [Matrix.mul_assoc C Tinv, ← Matrix.mul_assoc Tinv, ← Matrix.mul_assoc Tinv, hT,
      Matrix.one_mul, ← Matrix.mul_assoc]
  unfold measUpdate
  rw [innovCov_conj hT, hCT, transpose_mul]
  -- `T Σ Tᵀ T⁺ᵀ Cᵀ = T Σ Cᵀ`
  have hleft : T * Sg * Tᵀ * (Tinvᵀ * Cᵀ) = T * (Sg * Cᵀ) := by
    rw [Matrix.mul_assoc (T * Sg), ← Matrix.mul_assoc Tᵀ, hTt, Matrix.one_mul,
      Matrix.mul_assoc]
  rw [hleft]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

omit [DecidableEq ι'] in
/-- **Similarity covariance of the filter Riccati map**:
`R_{T A T⁺, C T⁺, T Q_w Tᵀ}(T Σ Tᵀ) = T R_{A, C, Q_w}(Σ) Tᵀ`. -/
theorem riccatiStep_conj (hT : Tinv * T = 1) (A Qw Sg : Matrix ι ι ℝ) :
    riccatiStep (C * Tinv) R (T * A * Tinv) (T * Qw * Tᵀ) (T * Sg * Tᵀ)
      = T * riccatiStep C R A Qw Sg * Tᵀ := by
  unfold riccatiStep
  rw [measUpdate_conj hT, transpose_mul, transpose_mul]
  -- `T A T⁺ (T U Tᵀ) T⁺ᵀ Aᵀ Tᵀ = T (A U Aᵀ) Tᵀ`
  have hconj : T * A * Tinv * (T * measUpdate C R Sg * Tᵀ) * (Tinvᵀ * (Aᵀ * Tᵀ))
      = T * (A * measUpdate C R Sg * Aᵀ) * Tᵀ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Tinv T, hT, Matrix.one_mul, ← Matrix.mul_assoc Tᵀ Tinvᵀ]
    rw [show Tᵀ * Tinvᵀ = 1 by rw [← transpose_mul, hT, transpose_one], Matrix.one_mul]
  rw [hconj, Matrix.mul_add, Matrix.add_mul]

/-- **The error map conjugates**: `F̃(T Σ Tᵀ) = T F(Σ) T⁺`, where
`F(Σ) = A(I − K(Σ)C)`. -/
theorem errMap_conj (hT : Tinv * T = 1) (A Sg : Matrix ι ι ℝ) :
    errMap (C * Tinv) R (T * A * Tinv) (T * Sg * Tᵀ) = T * errMap C R A Sg * Tinv := by
  have hcancel : ∀ X : Matrix ι ι' ℝ, Tinv * (T * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hT, Matrix.one_mul]
  unfold errMap
  rw [kalmanGain_conj hT]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc, hcancel]

omit [DecidableEq ι'] in
/-- The iterates from a congruent seed are congruent:
`Σ̃_k = T Σ_k Tᵀ` when `Σ̃₀ = T Σ₀ Tᵀ`. -/
theorem riccatiIter_conj (hT : Tinv * T = 1) (A Qw L : Matrix ι ι ℝ) (k : ℕ) :
    riccatiIter (C * Tinv) R (T * A * Tinv) (T * Qw * Tᵀ) (T * L * Tᵀ) k
      = T * riccatiIter C R A Qw L k * Tᵀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [riccatiIter_succ, riccatiIter_succ, ih, riccatiStep_conj hT]

/-- The error-map transition products conjugate: `Φ̃_k = T Φ_k T⁺`. The empty
product needs the right inverse as well, `T T⁺ = 1`. -/
theorem errProd_conj (hT : Tinv * T = 1) (hT' : T * Tinv = 1) (A Qw L : Matrix ι ι ℝ)
    (k : ℕ) :
    errProd (C * Tinv) R (T * A * Tinv) (T * Qw * Tᵀ) (T * L * Tᵀ) k
      = T * errProd C R A Qw L k * Tinv := by
  induction k with
  | zero => rw [errProd_zero, errProd_zero, Matrix.mul_one, hT']
  | succ k ih =>
    have hcancel : ∀ X : Matrix ι ι' ℝ, Tinv * (T * X) = X := fun X => by
      rw [← Matrix.mul_assoc, hT, Matrix.one_mul]
    rw [errProd_succ, errProd_succ, ih, riccatiIter_conj hT, errMap_conj hT]
    simp only [Matrix.mul_assoc, hcancel]

omit [DecidableEq ι'] in
/-- **Convergence is coordinate-free**: with a two-sided inverse, the iterates
in the new coordinates converge to `T Σ∞ Tᵀ` exactly when the original
iterates converge to `Σ∞`. -/
theorem tendsto_riccatiIter_conj_iff (hT : Tinv * T = 1) (A Qw L Sinf : Matrix ι ι ℝ) :
    Tendsto (riccatiIter (C * Tinv) R (T * A * Tinv) (T * Qw * Tᵀ) (T * L * Tᵀ)) atTop
        (𝓝 (T * Sinf * Tᵀ))
      ↔ Tendsto (riccatiIter C R A Qw L) atTop (𝓝 Sinf) := by
  simp_rw [funext (riccatiIter_conj (C := C) (R := R) hT A Qw L)]
  constructor
  · intro h
    have hback := ((tendsto_const_nhds (x := Tinv)).matrix_mul h).matrix_mul
      (tendsto_const_nhds (x := Tinvᵀ))
    change Tendsto (fun k => Tinv * (T * riccatiIter C R A Qw L k * Tᵀ) * Tinvᵀ) atTop
      (𝓝 (Tinv * (T * Sinf * Tᵀ) * Tinvᵀ)) at hback
    simp only [conj_conj_of_mul_eq_one hT] at hback
    exact hback
  · intro h
    exact ((tendsto_const_nhds (x := T)).matrix_mul h).matrix_mul
      (tendsto_const_nhds (x := Tᵀ))

/-- **Strong solutions correspond** under a change of coordinates with a
two-sided inverse: `T Σ Tᵀ` is a strong solution for the transformed data
exactly when `Σ` is one for the original data. -/
theorem isStrongRiccatiSolution_conj_iff (hT : Tinv * T = 1) (hT' : T * Tinv = 1)
    (A Qw Sg : Matrix ι ι ℝ) :
    IsStrongRiccatiSolution (C * Tinv) R (T * A * Tinv) (T * Qw * Tᵀ) (T * Sg * Tᵀ)
      ↔ IsStrongRiccatiSolution C R A Qw Sg := by
  have hTt : Tᵀ * Tinvᵀ = 1 := by rw [← transpose_mul, hT, transpose_one]
  have hpsd : (T * Sg * Tᵀ).PosSemidef ↔ Sg.PosSemidef := by
    constructor
    · intro h
      have h' := h.mul_mul_conjTranspose_same Tinv
      rwa [conjTranspose_eq_transpose_of_trivial, conj_conj_of_mul_eq_one hT] at h'
    · intro h
      have h' := h.mul_mul_conjTranspose_same T
      rwa [conjTranspose_eq_transpose_of_trivial] at h'
  have hfix : riccatiStep (C * Tinv) R (T * A * Tinv) (T * Qw * Tᵀ) (T * Sg * Tᵀ)
        = T * Sg * Tᵀ ↔ riccatiStep C R A Qw Sg = Sg := by
    rw [riccatiStep_conj hT]
    constructor
    · intro h
      have h' := congrArg (fun X => Tinv * X * Tinvᵀ) h
      simpa only [conj_conj_of_mul_eq_one hT] using h'
    · intro h
      rw [h]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨hpsd.mp h1, hfix.mp h2, ?_⟩
    rwa [errMap_conj hT, spectrum_complexify_conj hT hT'] at h3
  · rintro ⟨h1, h2, h3⟩
    refine ⟨hpsd.mpr h1, hfix.mpr h2, ?_⟩
    rwa [errMap_conj hT, spectrum_complexify_conj hT hT']

end Estimation
