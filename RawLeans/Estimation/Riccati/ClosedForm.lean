/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/
import RawLeans.Estimation.Riccati.Update
import RawLeans.LinearSystems.Stability.Lyapunov
import RawLeans.LinearSystems.Stability.TimeVarying
import RawLeans.Matrix.Norm
import RawLeans.Matrix.PushThrough
import RawLeans.LinearSystems.Stability.Stein
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The closed form of the filter Riccati difference equation

Let `Σ∞` be a PSD fixed point of the Riccati step, `F∞ = F(Σ∞)` its error
map, `Ω = CᵀS(Σ∞)⁻¹C` the innovation weight and
`𝒢_T = ∑_{k<T} (F∞ᵀ)^k Ω F∞^k` the forward gramian. For every PSD seed `Σ₀`
and every horizon `T`, with `D = Σ₀ − Σ∞`, the matrix `I + 𝒢_T D` is
invertible and

`Σ_T = Σ∞ + F∞^T D (I + 𝒢_T D)⁻¹ (F∞ᵀ)^T` (`riccatiIter_eq_closedForm`).

The proof is a joint induction: invertibility of `I + 𝒢_T D` follows from the
Weinstein–Aronszajn identity against the innovation determinants, and the
step from the gap identity `riccatiStep_add_sub_of_fixed` and the homographic
slide `Matrix.homographic_slide`. No Schur stability, no inverse of `A` and no
pencil theory is needed; the fixed point need not be stabilizing.

Also here:

* the error-map products along the run factor as
  `Φ_T (I + D𝒢_T) = F∞^T` (`errProd_mul_one_add_eq_pow`);
* the identities `Σ∞ − Q_w = F∞Σ∞Aᵀ` and `F∞(I + Σ∞CᵀR⁻¹C) = A`, and the
  block triangularization of the symplectic pencil they give
  (`pencil_block_M`, `pencil_block_L`);
* when `F∞` is Schur stable, the gramian converges to the solution of the
  Stein equation `𝒢 = F∞ᵀ𝒢F∞ + Ω` (`innovGramian_tendsto`), and the
  iterates converge to `Σ∞` at the rate of `F∞` squared whenever the slide
  `(I + 𝒢_T D)⁻¹` stays bounded (`riccatiIter_sub_norm_le_of_isSchurStable`);
* with `F∞` Schur, the gramians converge to every solution `𝒢∞` of the Stein
  equation (`innovGramian_tendsto_of_stein`), so a nonsingular limiting
  denominator `I + 𝒢∞D` gives `‖Σ_T − Σ∞‖ ≤ c (γ²)ᵀ`
  (`riccatiIter_sub_norm_le_of_isUnit`), and a bounded factor
  `(I + D𝒢_T)⁻¹` bounds the running product (`norm_errProd_le_of_bounded`);
* the gramian telescopes through an intertwining: if `F∞P = PE` with `E`
  Schur and `X = F∞ᵀXE + ΩP`, then `𝒢∞P = X`
  (`innovGramian_mul_eq_of_intertwine`);
* the columns of `[𝒢∞; Σ∞𝒢∞ − I]` span a second deflating subspace of the
  filter pencil, on which it acts through `F∞`
  (`gramian_add_mul_sub_one_eq`, `mul_mul_sub_one_eq`), complementary to the
  graph of `Σ∞` (`exists_frame_split`).
-/

namespace Estimation

open Matrix LinearSystems Filter Topology

open scoped Matrix.Norms.Operator

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {C : Matrix κ ι ℝ} {R : Matrix κ κ ℝ} {A Qw Sinf : Matrix ι ι ℝ}

/-! ### The innovation weight and the forward gramian -/

variable (C R Sinf) in
/-- The innovation weight `Ω = CᵀS(Σ∞)⁻¹C`. -/
noncomputable def innovWeight : Matrix ι ι ℝ :=
  Cᵀ * (innovCov C R Sinf)⁻¹ * C

variable (C R A Sinf) in
/-- The forward gramian `𝒢_T = ∑_{k<T} (F∞ᵀ)^k Ω F∞^k` of the error map
`F∞ = F(Σ∞)` against the innovation weight. -/
noncomputable def innovGramian (T : ℕ) : Matrix ι ι ℝ :=
  ∑ k ∈ Finset.range T,
    ((errMap C R A Sinf)ᵀ) ^ k * innovWeight C R Sinf
      * (errMap C R A Sinf) ^ k

omit [DecidableEq ι] in
/-- The innovation weight is PSD. -/
lemma innovWeight_posSemidef (hR : R.PosDef) (hSinf : Sinf.PosSemidef) :
    (innovWeight C R Sinf).PosSemidef := by
  have h := (innovCov_posDef (C := C) hR
    hSinf).inv.posSemidef.conjTranspose_mul_mul_same C
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h

omit [DecidableEq ι] in
/-- The innovation weight is symmetric. -/
lemma innovWeight_transpose (hR : R.PosDef) (hSinf : Sinf.PosSemidef) :
    (innovWeight C R Sinf)ᵀ = innovWeight C R Sinf := by
  unfold innovWeight
  rw [Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_nonsing_inv,
    innovCov_transpose hR hSinf]
  simp only [Matrix.mul_assoc]

/-- The empty gramian vanishes. -/
@[simp]
lemma innovGramian_zero : innovGramian C R A Sinf 0 = 0 := by
  unfold innovGramian
  simp

/-- The gramian gains one stepped weight per step. -/
lemma innovGramian_succ (T : ℕ) :
    innovGramian C R A Sinf (T + 1)
      = innovGramian C R A Sinf T
        + ((errMap C R A Sinf)ᵀ) ^ T
          * innovWeight C R Sinf
          * (errMap C R A Sinf) ^ T := by
  unfold innovGramian
  rw [Finset.sum_range_succ]

/-- The stepped weight in observation form:
`(F∞ᵀ)^T·Ω·F∞^T = Γ_TᵀS∞⁻¹Γ_T`, `Γ_T := C·F∞^T`. -/
lemma transpose_pow_mul_innovWeight_mul_pow (T : ℕ) :
    ((errMap C R A Sinf)ᵀ) ^ T * innovWeight C R Sinf
      * (errMap C R A Sinf) ^ T
      = (C * (errMap C R A Sinf) ^ T)ᵀ
        * (innovCov C R Sinf)⁻¹
        * (C * (errMap C R A Sinf) ^ T) := by
  unfold innovWeight
  rw [Matrix.transpose_mul, ← Matrix.transpose_pow]
  simp only [Matrix.mul_assoc]

/-- **The closed form of the Riccati iterates**: for every PSD seed and every
finite horizon, the denominator `N_T = I + 𝒢_T·D` is nonsingular and

`Σ_T = Σ∞ + F∞^T · D · N_T⁻¹ · (F∞ᵀ)^T`, `D := Σ₀ − Σ∞`.

The joint induction: nonsingularity by the Weinstein–Aronszajn
identity against the ratio of innovation determinants; the step by
the gap identity and the homographic slide. No Schur stability, no inverse
of `A`, no pencil. -/
theorem riccatiIter_eq_closedForm (hR : R.PosDef) (hQw : Qw.PosSemidef) (hSinf : Sinf.PosSemidef)
    (hfix : riccatiStep C R A Qw Sinf = Sinf)
    {L₀ : Matrix ι ι ℝ}
    (hL₀ : L₀.PosSemidef) :
    ∀ T, IsUnit (1 + innovGramian C R A Sinf T * (L₀ - Sinf)).det
      ∧ riccatiIter C R A Qw L₀ T
        = Sinf + (errMap C R A Sinf) ^ T * (L₀ - Sinf)
            * (1 + innovGramian C R A Sinf T * (L₀ - Sinf))⁻¹
            * ((errMap C R A Sinf)ᵀ) ^ T := by
  have hSinfPD : (innovCov C R Sinf).PosDef :=
    innovCov_posDef hR hSinf
  have hSinfU : IsUnit (innovCov C R Sinf).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hSinfPD.isUnit
  have hDdef : L₀ - Sinf = L₀ - Sinf := rfl
  generalize hD : L₀ - Sinf = D
  intro T
  induction T with
  | zero =>
    constructor
    · simp
    · show riccatiIter C R A Qw L₀ 0 = _
      simp [← hD]
  | succ T ih =>
    obtain ⟨hunit, heq⟩ := ih
    have hSigpsd : (riccatiIter C R A Qw L₀ T).PosSemidef :=
      riccatiIter_posSemidef hR hQw hL₀ T
    have hGpsd : (Sinf + (errMap C R A Sinf) ^ T * D
        * (1 + innovGramian C R A Sinf T * D)⁻¹
        * ((errMap C R A Sinf)ᵀ) ^ T).PosSemidef := by
      rw [← heq]
      exact hSigpsd
    have hSVPD : (innovCov C R (riccatiIter C R A Qw L₀ T)).PosDef :=
      innovCov_posDef hR hSigpsd
    have hSVU : IsUnit (innovCov C R (riccatiIter C R A Qw L₀ T)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hSVPD.isUnit
    -- the transpose bridge
    have hΓ : ((errMap C R A Sinf)ᵀ) ^ T * Cᵀ
        = (C * (errMap C R A Sinf) ^ T)ᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_pow]
    -- the innovation split
    have hST : innovCov C R (riccatiIter C R A Qw L₀ T)
        = innovCov C R Sinf
          + (C * (errMap C R A Sinf) ^ T)
            * (D * (1 + innovGramian C R A Sinf T * D)⁻¹)
            * (C * (errMap C R A Sinf) ^ T)ᵀ := by
      conv_lhs => rw [heq]
      unfold innovCov
      rw [← hΓ]
      rw [Matrix.mul_add, Matrix.add_mul]
      simp only [Matrix.mul_assoc]
      abel
    -- Weinstein–Aronszajn: the slide factor is nonsingular
    have hYunit : IsUnit (1
        + (C * (errMap C R A Sinf) ^ T)ᵀ
          * (innovCov C R Sinf)⁻¹
          * (C * (errMap C R A Sinf) ^ T)
          * (D * (1 + innovGramian C R A Sinf T * D)⁻¹)).det := by
      have h1 : (1
          + (C * (errMap C R A Sinf) ^ T)ᵀ
            * (innovCov C R Sinf)⁻¹
            * (C * (errMap C R A Sinf) ^ T)
            * (D * (1 + innovGramian C R A Sinf T * D)⁻¹)).det
          = (1 + (innovCov C R Sinf)⁻¹
              * (C * (errMap C R A Sinf) ^ T)
              * (D * (1 + innovGramian C R A Sinf T * D)⁻¹)
              * (C
                * (errMap C R A Sinf) ^ T)ᵀ).det := by
        have h2 := Matrix.det_one_add_mul_comm
          ((C * (errMap C R A Sinf) ^ T)ᵀ)
          ((innovCov C R Sinf)⁻¹
            * (C * (errMap C R A Sinf) ^ T)
            * (D * (1 + innovGramian C R A Sinf T * D)⁻¹))
        simp only [Matrix.mul_assoc] at h2 ⊢
        exact h2
      rw [h1]
      have h3 : (1 : Matrix κ κ ℝ)
          + (innovCov C R Sinf)⁻¹
            * (C * (errMap C R A Sinf) ^ T)
            * (D * (1 + innovGramian C R A Sinf T * D)⁻¹)
            * (C * (errMap C R A Sinf) ^ T)ᵀ
          = (innovCov C R Sinf)⁻¹
            * innovCov C R (riccatiIter C R A Qw L₀ T) := by
        rw [hST, Matrix.mul_add,
          Matrix.nonsing_inv_mul _ hSinfU]
        simp only [Matrix.mul_assoc]
      rw [h3, Matrix.det_mul]
      exact (hSinfPD.inv.isUnit.map (Matrix.detMonoidHom)).mul
        ((Matrix.isUnit_iff_isUnit_det _).mp hSVPD.isUnit)
    -- the next denominator factors
    have hNsucc : 1 + innovGramian C R A Sinf (T + 1) * D
        = (1 + (C * (errMap C R A Sinf) ^ T)ᵀ
            * (innovCov C R Sinf)⁻¹
            * (C * (errMap C R A Sinf) ^ T)
            * (D * (1 + innovGramian C R A Sinf T * D)⁻¹))
          * (1 + innovGramian C R A Sinf T * D) := by
      rw [innovGramian_succ, transpose_pow_mul_innovWeight_mul_pow, Matrix.add_mul,
        Matrix.add_mul, Matrix.one_mul]
      have h4 : (C * (errMap C R A Sinf) ^ T)ᵀ
          * (innovCov C R Sinf)⁻¹
          * (C * (errMap C R A Sinf) ^ T)
          * (D * (1 + innovGramian C R A Sinf T * D)⁻¹)
          * (1 + innovGramian C R A Sinf T * D)
          = (C * (errMap C R A Sinf) ^ T)ᵀ
            * (innovCov C R Sinf)⁻¹
            * (C * (errMap C R A Sinf) ^ T)
            * D := by
        simp only [Matrix.mul_assoc]
        rw [Matrix.nonsing_inv_mul _ hunit, Matrix.mul_one]
      rw [h4]
      abel
    have hNunit : IsUnit (1 + innovGramian C R A Sinf (T + 1) * D).det := by
      rw [hNsucc, Matrix.det_mul]
      exact hYunit.mul hunit
    refine ⟨hNunit, ?_⟩
    -- one Riccati step through the gap identity
    have hgap := riccatiStep_add_sub_of_fixed (C := C) (A := A) (Qw := Qw)
      hR hSinf hGpsd hfix
    have hstep : riccatiIter C R A Qw L₀ (T + 1)
        = riccatiStep C R A Qw (riccatiIter C R A Qw L₀ T) := rfl
    rw [hstep]
    conv_lhs => rw [heq]
    rw [← sub_eq_iff_eq_add']
    rw [hgap]
    -- rewrite the running innovation
    have hSVrw : innovCov C R
        (Sinf + (errMap C R A Sinf) ^ T * D
          * (1 + innovGramian C R A Sinf T * D)⁻¹
          * ((errMap C R A Sinf)ᵀ) ^ T)
        = innovCov C R Sinf
          + (C * (errMap C R A Sinf) ^ T)
            * (D * (1 + innovGramian C R A Sinf T * D)⁻¹)
            * (C * (errMap C R A Sinf) ^ T)ᵀ := by
      rw [← heq]
      exact hST
    rw [hSVrw]
    -- factor `F^T ⋯ (Fᵀ)^T` out of the bracket
    have hbracket : (errMap C R A Sinf) ^ T * D
          * (1 + innovGramian C R A Sinf T * D)⁻¹
          * ((errMap C R A Sinf)ᵀ) ^ T
        - (errMap C R A Sinf) ^ T * D
            * (1 + innovGramian C R A Sinf T * D)⁻¹
            * ((errMap C R A Sinf)ᵀ) ^ T
          * Cᵀ
          * (innovCov C R Sinf
            + (C * (errMap C R A Sinf) ^ T)
              * (D * (1 + innovGramian C R A Sinf T * D)⁻¹)
              * (C
                * (errMap C R A Sinf) ^ T)ᵀ)⁻¹
          * (C
            * ((errMap C R A Sinf) ^ T * D
              * (1 + innovGramian C R A Sinf T * D)⁻¹
              * ((errMap C R A Sinf)ᵀ) ^ T))
        = (errMap C R A Sinf) ^ T
          * (D * (1 + innovGramian C R A Sinf T * D)⁻¹
            - D * (1 + innovGramian C R A Sinf T * D)⁻¹
              * (C * (errMap C R A Sinf) ^ T)ᵀ
              * (innovCov C R Sinf
                + (C * (errMap C R A Sinf) ^ T)
                  * (D * (1 + innovGramian C R A Sinf T * D)⁻¹)
                  * (C
                    * (errMap C R A Sinf) ^ T)ᵀ)⁻¹
              * (C * (errMap C R A Sinf) ^ T
                * (D * (1 + innovGramian C R A Sinf T * D)⁻¹)))
          * ((errMap C R A Sinf)ᵀ) ^ T := by
      rw [← hΓ]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [hbracket]
    -- the slide collapses onto the next denominator
    have hslide := Matrix.homographic_slide
      (C * (errMap C R A Sinf) ^ T)
      (innovCov C R Sinf) D
      (1 + innovGramian C R A Sinf T * D) hSinfU
      (by rw [← hST]; exact hSVU) hYunit
    rw [hslide, ← hNsucc]
    -- reassemble the flanks
    rw [pow_succ (errMap C R A Sinf) T,
      pow_succ ((errMap C R A Sinf)ᵀ) T]
    have hcomm : (errMap C R A Sinf) ^ T
        * errMap C R A Sinf
        = errMap C R A Sinf
          * (errMap C R A Sinf) ^ T := by
      rw [← pow_succ, pow_succ']
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((errMap C R A Sinf) ^ T)
      (errMap C R A Sinf)]
    rw [hcomm]
    simp only [Matrix.mul_assoc]

/-! ### Identities at a fixed point -/

/-- At a fixed point, `Σ∞ − Q_w = F∞·Σ∞·Aᵀ`. -/
lemma sub_eq_errMap_mul_mul_transpose_of_fixed (hfix : riccatiStep C R A Qw Sinf = Sinf) :
    Sinf - Qw
      = errMap C R A Sinf * Sinf * Aᵀ := by
  have hupd : measUpdate C R Sinf
      = (1 - kalmanGain C R Sinf * C) * Sinf := by
    unfold measUpdate kalmanGain
    rw [Matrix.sub_mul, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  conv_lhs => rw [← hfix]
  change A * measUpdate C R Sinf * Aᵀ + Qw - Qw = _
  rw [add_sub_cancel_right, hupd]
  unfold errMap
  simp only [Matrix.mul_assoc]

/-- The gain absorbs the innovation shear:
`K∞·C·(I + Σ∞H_C) = Σ∞·H_C`, `H_C := CᵀR⁻¹C`. -/
lemma kalmanGain_mul_mul_one_add (hR : R.PosDef) (hSpsd : Sinf.PosSemidef) :
    kalmanGain C R Sinf * C
        * (1 + Sinf * (Cᵀ * R⁻¹ * C))
      = Sinf * (Cᵀ * R⁻¹ * C) := by
  have hRdet : IsUnit R.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hR.isUnit
  have hCS : C * (1 + Sinf * (Cᵀ * R⁻¹ * C))
      = innovCov C R Sinf * (R⁻¹ * C) := by
    unfold innovCov
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul,
      ← Matrix.mul_assoc R R⁻¹ C,
      Matrix.mul_nonsing_inv _ hRdet, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
    abel
  calc kalmanGain C R Sinf * C
      * (1 + Sinf * (Cᵀ * R⁻¹ * C))
      = kalmanGain C R Sinf
        * (C * (1 + Sinf * (Cᵀ * R⁻¹ * C))) := by
        rw [Matrix.mul_assoc]
  _ = kalmanGain C R Sinf * innovCov C R Sinf
        * (R⁻¹ * C) := by
      rw [hCS, Matrix.mul_assoc]
  _ = Sinf * Cᵀ * (R⁻¹ * C) := by
      rw [kalmanGain_mul_innovCov hR hSpsd]
  _ = Sinf * (Cᵀ * R⁻¹ * C) := by
      simp only [Matrix.mul_assoc]

/-- `A = F∞·(I + Σ∞H_C)`, `H_C := CᵀR⁻¹C`: the shear inverts the gain. -/
lemma errMap_mul_one_add (hR : R.PosDef) (hSpsd : Sinf.PosSemidef) :
    errMap C R A Sinf
        * (1 + Sinf * (Cᵀ * R⁻¹ * C))
      = A := by
  have hkey : (1 - kalmanGain C R Sinf * C)
      * (1 + Sinf * (Cᵀ * R⁻¹ * C)) = 1 := by
    rw [Matrix.sub_mul, Matrix.one_mul, kalmanGain_mul_mul_one_add hR hSpsd,
      add_sub_cancel_right]
  unfold errMap
  rw [Matrix.mul_assoc, hkey, Matrix.mul_one]

/-- The innovation-form identity `Ω = (I − K∞C)ᵀ·H_C`. -/
lemma innovWeight_eq_one_sub_kalmanGain_mul (hR : R.PosDef) (hSpsd : Sinf.PosSemidef) :
    innovWeight C R Sinf
      = (1 - kalmanGain C R Sinf * C)ᵀ
        * (Cᵀ * R⁻¹ * C) := by
  have hRdet : IsUnit R.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hR.isUnit
  have hSt : (innovCov C R Sinf).PosDef :=
    innovCov_posDef hR hSpsd
  have hStdet : IsUnit (innovCov C R Sinf).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hSt.isUnit
  have hKt : (kalmanGain C R Sinf * C)ᵀ
      = Cᵀ * ((innovCov C R Sinf)⁻¹
        * (C * Sinf)) := by
    unfold kalmanGain
    rw [Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_nonsing_inv, innovCov_transpose hR hSpsd,
      (Matrix.isHermitian_iff_isSymm.mp hSpsd.1).eq]
  rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul,
    Matrix.one_mul, hKt]
  -- `Cᵀ·S⁻¹·(CΣ)·CᵀR⁻¹C = Cᵀ·(R⁻¹ − S⁻¹)·C`
  have hmid : (innovCov C R Sinf)⁻¹ * (C * Sinf)
      * (Cᵀ * R⁻¹)
      = R⁻¹ - (innovCov C R Sinf)⁻¹ := by
    have h1 : C * Sinf * Cᵀ
        = innovCov C R Sinf - R := by
      unfold innovCov
      abel
    calc (innovCov C R Sinf)⁻¹ * (C * Sinf)
        * (Cᵀ * R⁻¹)
        = (innovCov C R Sinf)⁻¹
          * (C * Sinf * Cᵀ) * R⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = (innovCov C R Sinf)⁻¹
          * (innovCov C R Sinf - R) * R⁻¹ := by rw [h1]
    _ = R⁻¹ - (innovCov C R Sinf)⁻¹ := by
        rw [Matrix.mul_sub, Matrix.sub_mul,
          Matrix.nonsing_inv_mul _ hStdet, Matrix.one_mul,
          Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hRdet,
          Matrix.mul_one]
  unfold innovWeight
  have h2 : Cᵀ * ((innovCov C R Sinf)⁻¹
        * (C * Sinf)) * (Cᵀ * R⁻¹ * C)
      = Cᵀ * (R⁻¹ - (innovCov C R Sinf)⁻¹)
        * C := by
    rw [← hmid]
    simp only [Matrix.mul_assoc]
  rw [h2, Matrix.mul_sub, Matrix.sub_mul]
  simp only [Matrix.mul_assoc]
  abel

/-- The shear form `(I + H_CΣ∞)·Ω = H_C`, so `Ω = (I + H_CΣ∞)⁻¹H_C`. -/
lemma one_add_mul_innovWeight (hR : R.PosDef) (hSpsd : Sinf.PosSemidef) :
    (1 + Cᵀ * R⁻¹ * C * Sinf) * innovWeight C R Sinf
      = Cᵀ * R⁻¹ * C := by
  have hRdet : IsUnit R.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hR.isUnit
  have hSt : (innovCov C R Sinf).PosDef :=
    innovCov_posDef hR hSpsd
  have hStdet : IsUnit (innovCov C R Sinf).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hSt.isUnit
  have h1 : C * Sinf * Cᵀ
      = innovCov C R Sinf - R := by
    unfold innovCov
    abel
  unfold innovWeight
  rw [Matrix.add_mul, Matrix.one_mul]
  have h2 : Cᵀ * R⁻¹ * C * Sinf
      * (Cᵀ * (innovCov C R Sinf)⁻¹ * C)
      = Cᵀ * (R⁻¹
        * ((innovCov C R Sinf - R)
          * ((innovCov C R Sinf)⁻¹ * C))) := by
    rw [← h1]
    simp only [Matrix.mul_assoc]
  have h3 : R⁻¹ * ((innovCov C R Sinf - R)
      * ((innovCov C R Sinf)⁻¹ * C))
      = R⁻¹ * C
        - (innovCov C R Sinf)⁻¹ * C := by
    rw [Matrix.sub_mul, Matrix.mul_sub,
      ← Matrix.mul_assoc (innovCov C R Sinf) _ C,
      Matrix.mul_nonsing_inv _ hStdet, Matrix.one_mul,
      ← Matrix.mul_assoc R (innovCov C R Sinf)⁻¹ C,
      ← Matrix.mul_assoc R⁻¹
        (R * (innovCov C R Sinf)⁻¹) C,
      ← Matrix.mul_assoc R⁻¹ R (innovCov C R Sinf)⁻¹,
      Matrix.nonsing_inv_mul _ hRdet, Matrix.one_mul]
  calc Cᵀ * (innovCov C R Sinf)⁻¹ * C
        + Cᵀ * R⁻¹ * C * Sinf
          * (Cᵀ * (innovCov C R Sinf)⁻¹ * C)
      = Cᵀ * (innovCov C R Sinf)⁻¹ * C
        + Cᵀ * (R⁻¹ * C
          - (innovCov C R Sinf)⁻¹ * C) := by
        rw [h2, h3]
  _ = Cᵀ * R⁻¹ * C := by
      rw [Matrix.mul_sub]
      simp only [Matrix.mul_assoc]
      abel

/-! ### The block triangularization of the symplectic pencil -/

/-- The `𝓜`-side of the block triangularization of the symplectic pencil:
`P·𝓜·T_Σ = diag(Aᵀ, I)`, its corner killed by
`sub_eq_errMap_mul_mul_transpose_of_fixed`. -/
lemma pencil_block_M (hfix : riccatiStep C R A Qw Sinf = Sinf) :
    Matrix.fromBlocks 1 0
        (-(errMap C R A Sinf * Sinf)) 1
      * Matrix.fromBlocks Aᵀ 0 (-Qw) 1
      * Matrix.fromBlocks 1 0 Sinf 1
      = Matrix.fromBlocks Aᵀ 0 0
        (1 : Matrix ι ι ℝ) := by
  have hid2 := sub_eq_errMap_mul_mul_transpose_of_fixed hfix
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp only [Matrix.mul_zero, Matrix.mul_one,
      Matrix.one_mul, zero_add, Matrix.neg_mul]
    rw [← hid2]
    abel
  · simp

/-- The `𝓛`-side of the block triangularization of the symplectic pencil:
`P·𝓛·T_Σ` is upper triangular with `F∞` in the corner, its corner killed
by `errMap_mul_one_add`. -/
lemma pencil_block_L (hR : R.PosDef) (hSinf : Sinf.PosSemidef) :
    Matrix.fromBlocks 1 0
        (-(errMap C R A Sinf * Sinf)) 1
      * Matrix.fromBlocks 1 (Cᵀ * R⁻¹ * C) 0 A
      * Matrix.fromBlocks 1 0 Sinf 1
      = Matrix.fromBlocks
          (1 + Cᵀ * R⁻¹ * C * Sinf)
          (Cᵀ * R⁻¹ * C) 0
          (errMap C R A Sinf) := by
  have hid1 := errMap_mul_one_add (C := C) (A := A) hR hSinf
  have hAS : A * Sinf
      = errMap C R A Sinf * Sinf
        + errMap C R A Sinf
          * (Sinf * (Cᵀ * R⁻¹ * C) * Sinf) := by
    conv_lhs => rw [← hid1]
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul]
    simp only [Matrix.mul_assoc]
  have hA : A
      = errMap C R A Sinf
        + errMap C R A Sinf
          * (Sinf * (Cᵀ * R⁻¹ * C)) := by
    conv_lhs => rw [← hid1]
    rw [Matrix.mul_add, Matrix.mul_one]
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp only [Matrix.mul_zero, Matrix.mul_one,
      Matrix.one_mul, add_zero, Matrix.neg_mul,
      Matrix.add_mul]
    generalize hF : errMap C R A Sinf = FF at hAS ⊢
    rw [hAS]
    simp only [Matrix.mul_assoc]
    abel
  · simp only [Matrix.mul_zero, Matrix.mul_one,
      Matrix.one_mul, add_zero, zero_add, Matrix.neg_mul]
    generalize hF : errMap C R A Sinf = FF at hA ⊢
    rw [hA]
    simp only [Matrix.mul_assoc]
    abel

/-! ### The gramian limit and the rate of attraction -/

/-- The forward gramian is PSD at every horizon. -/
lemma innovGramian_posSemidef (hR : R.PosDef) (hSpsd : Sinf.PosSemidef) (T : ℕ) :
    (innovGramian C R A Sinf T).PosSemidef := by
  induction T with
  | zero => simpa using Matrix.PosSemidef.zero
  | succ T ih =>
    rw [innovGramian_succ]
    refine ih.add ?_
    have h := (innovWeight_posSemidef (C := C) hR
      hSpsd).conjTranspose_mul_mul_same
      ((errMap C R A Sinf) ^ T)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_pow] at h

/-- **The gramian limit**: when the error map `F∞` is Schur stable, the
forward gramian increases to the finite Stein
solution `𝒢∞ = F∞ᵀ𝒢∞F∞ + Ω`, the weighted Lyapunov sum
`𝒢∞ = ∑ₖ (F∞ᵏ)ᵀ Ω F∞ᵏ` of which `𝒢_T` is the partial sum. -/
theorem innovGramian_tendsto (hR : R.PosDef) (hSpsd : Sinf.PosSemidef)
    (hFs : IsSchurStable (errMap C R A Sinf)) :
    ∃ Ginf : Matrix ι ι ℝ,
      Ginf = (errMap C R A Sinf)ᵀ * Ginf
          * errMap C R A Sinf + innovWeight C R Sinf
        ∧ Ginf.PosSemidef
        ∧ Tendsto (innovGramian C R A Sinf) atTop (𝓝 Ginf) := by
  refine ⟨lyapunovSum (errMap C R A Sinf) (innovWeight C R Sinf),
    sub_eq_iff_eq_add'.mp (lyapunovSum_sub_transpose_mul_mul hFs _),
    posSemidef_lyapunovSum hFs (innovWeight_posSemidef hR hSpsd), ?_⟩
  -- the gramian is the partial sum of the Lyapunov series
  have hpartial := (summable_lyapunovTerm hFs (innovWeight C R Sinf)).hasSum.tendsto_sum_nat
  simp only [lyapunovSum, Matrix.transpose_pow] at hpartial ⊢
  exact hpartial

/-- **The rate of attraction**: when `F∞` is Schur stable and the homographic
slide `(I + 𝒢_T D)⁻¹` is uniformly bounded, the iterates converge to `Σ∞`
at the squared Schur rate of `F∞`. -/
theorem riccatiIter_sub_norm_le_of_isSchurStable (hR : R.PosDef) (hQw : Qw.PosSemidef)
    (hSinf : Sinf.PosSemidef)
    (hfix : riccatiStep C R A Qw Sinf = Sinf)
    {L₀ : Matrix ι ι ℝ}
    (hL₀ : L₀.PosSemidef) {b' : ℝ}
    (hb' : ∀ T, ‖(1 + innovGramian C R A Sinf T * (L₀ - Sinf))⁻¹‖ ≤ b')
    (hFs : IsSchurStable (errMap C R A Sinf)) :
    ∃ c₀ γ : ℝ, 0 ≤ c₀ ∧ 0 < γ ∧ γ < 1 ∧
      ∀ T, ‖riccatiIter C R A Qw L₀ T - Sinf‖ ≤ c₀ * (γ * γ) ^ T := by
  obtain ⟨c, γ, hc, hγ0, hγ1, hp⟩ := hFs.exists_norm_pow_le
  set K : ℝ := (Fintype.card ι : ℝ) with hK
  have hK0 : (0:ℝ) ≤ K := Nat.cast_nonneg _
  have hb'0 : 0 ≤ b' := le_trans (norm_nonneg _) (hb' 0)
  refine ⟨c * ‖L₀ - Sinf‖ * b' * (K * c), γ, by positivity,
    hγ0, hγ1, fun T => ?_⟩
  have heq := (riccatiIter_eq_closedForm hR hQw hSinf hfix hL₀ T).2
  have hsub : riccatiIter C R A Qw L₀ T - Sinf
      = (errMap C R A Sinf) ^ T * (L₀ - Sinf)
        * (1 + innovGramian C R A Sinf T * (L₀ - Sinf))⁻¹
        * ((errMap C R A Sinf)ᵀ) ^ T := by
    rw [heq]
    abel
  rw [hsub]
  have hTp : ‖((errMap C R A Sinf)ᵀ) ^ T‖
      ≤ K * (c * γ ^ T) := by
    rw [← Matrix.transpose_pow]
    refine le_trans (linfty_opNorm_transpose_le _) ?_
    exact mul_le_mul_of_nonneg_left (hp T) hK0
  calc ‖(errMap C R A Sinf) ^ T * (L₀ - Sinf)
      * (1 + innovGramian C R A Sinf T * (L₀ - Sinf))⁻¹
      * ((errMap C R A Sinf)ᵀ) ^ T‖
      ≤ ‖(errMap C R A Sinf) ^ T * (L₀ - Sinf)
          * (1 + innovGramian C R A Sinf T * (L₀ - Sinf))⁻¹‖
        * ‖((errMap C R A Sinf)ᵀ) ^ T‖ :=
        Matrix.linfty_opNorm_mul _ _
  _ ≤ (c * γ ^ T * ‖L₀ - Sinf‖ * b') * (K * (c * γ ^ T)) := by
      refine mul_le_mul ?_ hTp (norm_nonneg _) (by positivity)
      calc ‖(errMap C R A Sinf) ^ T * (L₀ - Sinf)
          * (1 + innovGramian C R A Sinf T * (L₀ - Sinf))⁻¹‖
          ≤ ‖(errMap C R A Sinf) ^ T‖
            * ‖L₀ - Sinf‖
            * ‖(1 + innovGramian C R A Sinf T * (L₀ - Sinf))⁻¹‖ :=
            Matrix.linfty_opNorm_mul_mul_le _ _ _
      _ ≤ c * γ ^ T * ‖L₀ - Sinf‖ * b' := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right (hp T)
            (norm_nonneg _)) (hb' T) (norm_nonneg _) ?_
          positivity
  _ = c * ‖L₀ - Sinf‖ * b' * (K * c) * (γ * γ) ^ T := by
      rw [mul_pow]
      ring


/-! ### The running error-map product -/

/-- **The running error-map product**
factors through the fixed loop against the transposed slide,
`Φ_T·(I + D·𝒢_T) = F∞^T` — the geometric product bound by closed
form. -/
theorem errProd_mul_one_add_eq_pow (hR : R.PosDef) (hQw : Qw.PosSemidef) (hSinf : Sinf.PosSemidef)
    (hfix : riccatiStep C R A Qw Sinf = Sinf)
    {L₀ : Matrix ι ι ℝ}
    (hL₀ : L₀.PosSemidef) :
    ∀ T, IsUnit (1 + (L₀ - Sinf) * innovGramian C R A Sinf T).det
      ∧ errProd C R A Qw L₀ T
          * (1 + (L₀ - Sinf) * innovGramian C R A Sinf T)
        = (errMap C R A Sinf) ^ T := by
  have hSinfPD : (innovCov C R Sinf).PosDef :=
    innovCov_posDef hR hSinf
  have hSinfU : IsUnit (innovCov C R Sinf).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hSinfPD.isUnit
  have hform := riccatiIter_eq_closedForm hR hQw hSinf hfix hL₀
  generalize hD : L₀ - Sinf = D at hform
  intro T
  induction T with
  | zero =>
    refine ⟨by simp, ?_⟩
    change 1 * (1 + D * innovGramian C R A Sinf 0) = _
    simp
  | succ T ih =>
    obtain ⟨hunit', hΦ⟩ := ih
    obtain ⟨hunit, heq⟩ := hform T
    obtain ⟨hunitS, _⟩ := hform (T + 1)
    -- the primed slide at `T+1`
    have hunitS' : IsUnit (1 + D * innovGramian C R A Sinf (T + 1)).det := by
      have h1 := Matrix.det_one_add_mul_comm D
        (innovGramian C R A Sinf (T + 1))
      rw [h1]
      exact hunitS
    refine ⟨hunitS', ?_⟩
    -- data from the formula's induction, replayed
    have hSigpsd : (riccatiIter C R A Qw L₀ T).PosSemidef :=
      riccatiIter_posSemidef hR hQw hL₀ T
    have hGpsd : (Sinf + (errMap C R A Sinf) ^ T * D
        * (1 + innovGramian C R A Sinf T * D)⁻¹
        * ((errMap C R A Sinf)ᵀ) ^ T).PosSemidef := by
      rw [← heq]
      exact hSigpsd
    have hSVPD : (innovCov C R (riccatiIter C R A Qw L₀ T)).PosDef :=
      innovCov_posDef hR hSigpsd
    have hSVU : IsUnit (innovCov C R (riccatiIter C R A Qw L₀ T)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hSVPD.isUnit
    have hΓ : ((errMap C R A Sinf)ᵀ) ^ T * Cᵀ
        = (C * (errMap C R A Sinf) ^ T)ᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_pow]
    have hST : innovCov C R (riccatiIter C R A Qw L₀ T)
        = innovCov C R Sinf
          + (C * (errMap C R A Sinf) ^ T)
            * (D * (1 + innovGramian C R A Sinf T * D)⁻¹)
            * (C * (errMap C R A Sinf) ^ T)ᵀ := by
      conv_lhs => rw [heq]
      unfold innovCov
      rw [← hΓ]
      rw [Matrix.mul_add, Matrix.add_mul]
      simp only [Matrix.mul_assoc]
      abel
    have hYunit : IsUnit (1
        + (C * (errMap C R A Sinf) ^ T)ᵀ
          * (innovCov C R Sinf)⁻¹
          * (C * (errMap C R A Sinf) ^ T)
          * (D * (1 + innovGramian C R A Sinf T * D)⁻¹)).det := by
      have h1 : (1
          + (C * (errMap C R A Sinf) ^ T)ᵀ
            * (innovCov C R Sinf)⁻¹
            * (C * (errMap C R A Sinf) ^ T)
            * (D * (1 + innovGramian C R A Sinf T * D)⁻¹)).det
          = (1 + (innovCov C R Sinf)⁻¹
              * (C * (errMap C R A Sinf) ^ T)
              * (D * (1 + innovGramian C R A Sinf T * D)⁻¹)
              * (C
                * (errMap C R A Sinf) ^ T)ᵀ).det := by
        have h2 := Matrix.det_one_add_mul_comm
          ((C * (errMap C R A Sinf) ^ T)ᵀ)
          ((innovCov C R Sinf)⁻¹
            * (C * (errMap C R A Sinf) ^ T)
            * (D * (1 + innovGramian C R A Sinf T * D)⁻¹))
        simp only [Matrix.mul_assoc] at h2 ⊢
        exact h2
      rw [h1]
      have h3 : (1 : Matrix κ κ ℝ)
          + (innovCov C R Sinf)⁻¹
            * (C * (errMap C R A Sinf) ^ T)
            * (D * (1 + innovGramian C R A Sinf T * D)⁻¹)
            * (C * (errMap C R A Sinf) ^ T)ᵀ
          = (innovCov C R Sinf)⁻¹
            * innovCov C R (riccatiIter C R A Qw L₀ T) := by
        rw [hST, Matrix.mul_add,
          Matrix.nonsing_inv_mul _ hSinfU]
        simp only [Matrix.mul_assoc]
      rw [h3, Matrix.det_mul]
      exact (hSinfPD.inv.isUnit.map (Matrix.detMonoidHom)).mul
        ((Matrix.isUnit_iff_isUnit_det _).mp hSVPD.isUnit)
    have hNsucc : 1 + innovGramian C R A Sinf (T + 1) * D
        = (1 + (C * (errMap C R A Sinf) ^ T)ᵀ
            * (innovCov C R Sinf)⁻¹
            * (C * (errMap C R A Sinf) ^ T)
            * (D * (1 + innovGramian C R A Sinf T * D)⁻¹))
          * (1 + innovGramian C R A Sinf T * D) := by
      rw [innovGramian_succ, transpose_pow_mul_innovWeight_mul_pow, Matrix.add_mul,
        Matrix.add_mul, Matrix.one_mul]
      have h4 : (C * (errMap C R A Sinf) ^ T)ᵀ
          * (innovCov C R Sinf)⁻¹
          * (C * (errMap C R A Sinf) ^ T)
          * (D * (1 + innovGramian C R A Sinf T * D)⁻¹)
          * (1 + innovGramian C R A Sinf T * D)
          = (C * (errMap C R A Sinf) ^ T)ᵀ
            * (innovCov C R Sinf)⁻¹
            * (C * (errMap C R A Sinf) ^ T)
            * D := by
        simp only [Matrix.mul_assoc]
        rw [Matrix.nonsing_inv_mul _ hunit, Matrix.mul_one]
      rw [h4]
      abel
    -- the loop factorization at the running covariance
    have herrdef : ∀ X : Matrix ι ι ℝ,
        errMap C R A X
          = A * (1 - kalmanGain C R X * C) :=
      fun _ => rfl
    have hFfac : errMap C R A (riccatiIter C R A Qw L₀ T)
        = errMap C R A Sinf
          * (1 - (errMap C R A Sinf) ^ T * D
              * (1 + innovGramian C R A Sinf T * D)⁻¹
              * ((errMap C R A Sinf)ᵀ) ^ T
              * Cᵀ
              * (innovCov C R (riccatiIter C R A Qw L₀ T))⁻¹
              * C) := by
      have h5 := one_sub_kalmanGain_add_mul (C := C) (R := R) hR
        hSinf (V := (errMap C R A Sinf) ^ T
          * D * (1 + innovGramian C R A Sinf T * D)⁻¹
          * ((errMap C R A Sinf)ᵀ) ^ T) hGpsd
      calc errMap C R A (riccatiIter C R A Qw L₀ T)
          = A * (1 - kalmanGain C R
              (Sinf + (errMap C R A Sinf) ^ T * D
                * (1 + innovGramian C R A Sinf T * D)⁻¹
                * ((errMap C R A Sinf)ᵀ) ^ T)
              * C) := by
            rw [heq]
            exact herrdef _
      _ = A * ((1 - kalmanGain C R Sinf * C)
            * (1 - (errMap C R A Sinf) ^ T * D
                * (1 + innovGramian C R A Sinf T * D)⁻¹
                * ((errMap C R A Sinf)ᵀ) ^ T
                * Cᵀ
                * (innovCov C R (Sinf
                  + (errMap C R A Sinf) ^ T * D
                    * (1 + innovGramian C R A Sinf T * D)⁻¹
                    * ((errMap C R A Sinf)ᵀ) ^ T))⁻¹
                * C)) := by
          rw [h5]
      _ = _ := by
          rw [← heq, ← Matrix.mul_assoc, ← herrdef Sinf]
    -- key: the factored loop advances the slide
    have hkey1 : errMap C R A (riccatiIter C R A Qw L₀ T)
        * ((errMap C R A Sinf) ^ T
          * (D * (1 + innovGramian C R A Sinf T * D)⁻¹))
        = (errMap C R A Sinf) ^ (T + 1)
          * (D * (1 + innovGramian C R A Sinf (T + 1) * D)⁻¹) := by
      rw [hFfac]
      have hslide := Matrix.homographic_slide
        (C * (errMap C R A Sinf) ^ T)
        (innovCov C R Sinf) D
        (1 + innovGramian C R A Sinf T * D) hSinfU
        (by rw [← hST]; exact hSVU) hYunit
      have hB3 : ((errMap C R A Sinf) ^ T * D
          * (1 + innovGramian C R A Sinf T * D)⁻¹
          * ((errMap C R A Sinf)ᵀ) ^ T
          * Cᵀ
          * (innovCov C R (riccatiIter C R A Qw L₀ T))⁻¹
          * C)
          * ((errMap C R A Sinf) ^ T
            * (D * (1 + innovGramian C R A Sinf T * D)⁻¹))
          = (errMap C R A Sinf) ^ T
            * (D * (1 + innovGramian C R A Sinf T * D)⁻¹
              * (C * (errMap C R A Sinf) ^ T)ᵀ
              * (innovCov C R Sinf
                + C * (errMap C R A Sinf) ^ T
                  * (D * (1 + innovGramian C R A Sinf T * D)⁻¹)
                  * (C
                    * (errMap C R A Sinf) ^ T)ᵀ)⁻¹
              * (C * (errMap C R A Sinf) ^ T
                * (D * (1 + innovGramian C R A Sinf T * D)⁻¹))) := by
        rw [← hST, ← hΓ]
        simp only [Matrix.mul_assoc]
      have h6 : (1 - (errMap C R A Sinf) ^ T * D
          * (1 + innovGramian C R A Sinf T * D)⁻¹
          * ((errMap C R A Sinf)ᵀ) ^ T
          * Cᵀ
          * (innovCov C R (riccatiIter C R A Qw L₀ T))⁻¹
          * C)
          * ((errMap C R A Sinf) ^ T
            * (D * (1 + innovGramian C R A Sinf T * D)⁻¹))
          = (errMap C R A Sinf) ^ T
            * (D * ((1 + (C
                * (errMap C R A Sinf) ^ T)ᵀ
              * (innovCov C R Sinf)⁻¹
              * (C * (errMap C R A Sinf) ^ T)
              * (D * (1 + innovGramian C R A Sinf T * D)⁻¹))
              * (1 + innovGramian C R A Sinf T * D))⁻¹) := by
        rw [Matrix.sub_mul, Matrix.one_mul, hB3, ← Matrix.mul_sub,
          ← hslide]
      rw [Matrix.mul_assoc, h6, ← hNsucc, ← Matrix.mul_assoc,
        ← pow_succ']
    -- the (b)-step
    have hNsucc' : 1 + D * innovGramian C R A Sinf (T + 1)
        = 1 + D * innovGramian C R A Sinf T
          + D * (((errMap C R A Sinf)ᵀ) ^ T
            * innovWeight C R Sinf
            * (errMap C R A Sinf) ^ T) := by
      rw [innovGramian_succ, Matrix.mul_add]
      abel
    have hswap : (1 + D * innovGramian C R A Sinf T)⁻¹ * D
        = D * (1 + innovGramian C R A Sinf T * D)⁻¹ :=
      Matrix.one_add_mul_inv_mul_comm hunit hunit'
    have hΦD : errProd C R A Qw L₀ T * D
        = (errMap C R A Sinf) ^ T
          * (D * (1 + innovGramian C R A Sinf T * D)⁻¹) := by
      have h7 : errProd C R A Qw L₀ T
          = (errMap C R A Sinf) ^ T
            * (1 + D * innovGramian C R A Sinf T)⁻¹ := by
        have h8 := congrArg
          (fun M => M * (1 + D * innovGramian C R A Sinf T)⁻¹) hΦ
        rw [Matrix.mul_assoc,
          Matrix.mul_nonsing_inv _ hunit', Matrix.mul_one] at h8
        exact h8
      rw [h7, Matrix.mul_assoc, hswap]
    have hkey2 : errMap C R A (riccatiIter C R A Qw L₀ T)
        * (errMap C R A Sinf) ^ T
        = (errMap C R A Sinf) ^ (T + 1)
          * (1 - D * (1 + innovGramian C R A Sinf (T + 1) * D)⁻¹
            * (((errMap C R A Sinf)ᵀ) ^ T
              * innovWeight C R Sinf
              * (errMap C R A Sinf) ^ T)) := by
      rw [hFfac]
      have hpush := Matrix.transpose_mul_add_mul_mul_transpose_inv
        (C * (errMap C R A Sinf) ^ T)
        (innovCov C R Sinf) (D * (1 + innovGramian C R A Sinf T * D)⁻¹)
        hSinfU (by rw [← hST]; exact hSVU) hYunit
      have h10 : (1 + innovGramian C R A Sinf (T + 1) * D)⁻¹
          = (1 + innovGramian C R A Sinf T * D)⁻¹
            * (1 + (C
                * (errMap C R A Sinf) ^ T)ᵀ
              * (innovCov C R Sinf)⁻¹
              * (C * (errMap C R A Sinf) ^ T)
              * (D * (1 + innovGramian C R A Sinf T * D)⁻¹))⁻¹ := by
        rw [hNsucc, Matrix.mul_inv_rev]
      have hB4 : ((errMap C R A Sinf) ^ T * D
          * (1 + innovGramian C R A Sinf T * D)⁻¹
          * ((errMap C R A Sinf)ᵀ) ^ T
          * Cᵀ
          * (innovCov C R (riccatiIter C R A Qw L₀ T))⁻¹
          * C)
          * (errMap C R A Sinf) ^ T
          = (errMap C R A Sinf) ^ T
            * (D * (1 + innovGramian C R A Sinf T * D)⁻¹
              * ((C * (errMap C R A Sinf) ^ T)ᵀ
                * (innovCov C R Sinf
                  + C * (errMap C R A Sinf) ^ T
                    * (D * (1 + innovGramian C R A Sinf T * D)⁻¹)
                    * (C
                      * (errMap C R A Sinf) ^ T)ᵀ)⁻¹)
              * (C
                * (errMap C R A Sinf) ^ T)) := by
        rw [← hST, ← hΓ]
        simp only [Matrix.mul_assoc]
      have hT2 : D * (1 + innovGramian C R A Sinf T * D)⁻¹
          * ((C * (errMap C R A Sinf) ^ T)ᵀ
            * (innovCov C R Sinf
              + C * (errMap C R A Sinf) ^ T
                * (D * (1 + innovGramian C R A Sinf T * D)⁻¹)
                * (C
                  * (errMap C R A Sinf) ^ T)ᵀ)⁻¹)
          * (C * (errMap C R A Sinf) ^ T)
          = D * (1 + innovGramian C R A Sinf (T + 1) * D)⁻¹
            * (((errMap C R A Sinf)ᵀ) ^ T
              * innovWeight C R Sinf
              * (errMap C R A Sinf) ^ T) := by
        rw [hpush, h10, transpose_pow_mul_innovWeight_mul_pow]
        simp only [Matrix.mul_assoc]
      have h9 : (1 - (errMap C R A Sinf) ^ T * D
          * (1 + innovGramian C R A Sinf T * D)⁻¹
          * ((errMap C R A Sinf)ᵀ) ^ T
          * Cᵀ
          * (innovCov C R (riccatiIter C R A Qw L₀ T))⁻¹
          * C)
          * (errMap C R A Sinf) ^ T
          = (errMap C R A Sinf) ^ T
            * (1 - D * (1 + innovGramian C R A Sinf (T + 1) * D)⁻¹
              * (((errMap C R A Sinf)ᵀ) ^ T
                * innovWeight C R Sinf
                * (errMap C R A Sinf) ^ T)) := by
        rw [Matrix.sub_mul, Matrix.one_mul, hB4, Matrix.mul_sub,
          Matrix.mul_one]
        congr 1
        rw [← hT2]
      rw [Matrix.mul_assoc, h9, ← Matrix.mul_assoc, ← pow_succ']
    -- assemble
    change errMap C R A (riccatiIter C R A Qw L₀ T)
        * errProd C R A Qw L₀ T
        * (1 + D * innovGramian C R A Sinf (T + 1)) = _
    rw [hNsucc', Matrix.mul_add]
    have h11 : errMap C R A (riccatiIter C R A Qw L₀ T)
        * errProd C R A Qw L₀ T
        * (1 + D * innovGramian C R A Sinf T)
        = errMap C R A (riccatiIter C R A Qw L₀ T)
          * (errMap C R A Sinf) ^ T := by
      rw [Matrix.mul_assoc, hΦ]
    have h12 : errMap C R A (riccatiIter C R A Qw L₀ T)
        * errProd C R A Qw L₀ T
        * (D * (((errMap C R A Sinf)ᵀ) ^ T
          * innovWeight C R Sinf
          * (errMap C R A Sinf) ^ T))
        = (errMap C R A Sinf) ^ (T + 1)
          * (D * (1 + innovGramian C R A Sinf (T + 1) * D)⁻¹)
          * (((errMap C R A Sinf)ᵀ) ^ T
            * innovWeight C R Sinf
            * (errMap C R A Sinf) ^ T) := by
      rw [← Matrix.mul_assoc _ D _, Matrix.mul_assoc
        (errMap C R A (riccatiIter C R A Qw L₀ T))
        (errProd C R A Qw L₀ T) D, hΦD,
        ← Matrix.mul_assoc, hkey1]
      simp only [Matrix.mul_assoc]
    rw [h11, h12, hkey2]
    rw [Matrix.mul_sub, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
    abel

/-- The running error-map product in closed form:
`Φ_T = F∞^T·(I + D𝒢_T)⁻¹`. -/
theorem errProd_eq_closedForm (hR : R.PosDef) (hQw : Qw.PosSemidef) (hSinf : Sinf.PosSemidef)
    (hfix : riccatiStep C R A Qw Sinf = Sinf)
    {L₀ : Matrix ι ι ℝ}
    (hL₀ : L₀.PosSemidef) (T : ℕ) :
    errProd C R A Qw L₀ T
      = (errMap C R A Sinf) ^ T
        * (1 + (L₀ - Sinf) * innovGramian C R A Sinf T)⁻¹ := by
  obtain ⟨hunit, hΦ⟩ := errProd_mul_one_add_eq_pow hR hQw hSinf hfix hL₀ T
  have h := congrArg
    (fun M => M * (1 + (L₀ - Sinf) * innovGramian C R A Sinf T)⁻¹) hΦ
  rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hunit,
    Matrix.mul_one] at h
  exact h

end Estimation

/-! ### The limiting slide and the doubled Schur rate -/

namespace Estimation

open Matrix LinearSystems Filter Topology

open scoped Matrix.Norms.Operator

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {C : Matrix κ ι ℝ} {R : Matrix κ κ ℝ} {A Qw Sinf Ginf : Matrix ι ι ℝ}

/-- **The forward gramians converge to the Stein solution**: with `F∞` Schur,
`𝒢_T → 𝒢∞` for the solution `𝒢∞` of `𝒢∞ = F∞ᵀ𝒢∞F∞ + Ω` (the limit
`innovGramian_tendsto` solves the same Stein equation, whose solution is
unique). -/
theorem innovGramian_tendsto_of_stein (hR : R.PosDef) (hSpsd : Sinf.PosSemidef)
    (hFs : IsSchurStable (errMap C R A Sinf))
    (hG : Ginf = (errMap C R A Sinf)ᵀ * Ginf * errMap C R A Sinf + innovWeight C R Sinf) :
    Tendsto (innovGramian C R A Sinf) atTop (𝓝 Ginf) := by
  obtain ⟨G', hG', -, hlim⟩ := innovGramian_tendsto (C := C) (A := A) hR hSpsd hFs
  rwa [sylvester_unique hFs.transpose hFs hG hG']

/-- **A nonsingular limiting denominator gives the doubled Schur rate**: if
`F∞` is Schur and `M∞ = I + 𝒢∞(Σ₀ − Σ∞)` is nonsingular, the slides
`(I + 𝒢_T(Σ₀ − Σ∞))⁻¹` are uniformly bounded and
`‖Σ_T − Σ∞‖ ≤ c (γ²)ᵀ` for some `γ < 1`. -/
theorem riccatiIter_sub_norm_le_of_isUnit (hR : R.PosDef) (hQw : Qw.PosSemidef)
    (hSpsd : Sinf.PosSemidef) (hfix : riccatiStep C R A Qw Sinf = Sinf)
    (hFs : IsSchurStable (errMap C R A Sinf))
    (hG : Ginf = (errMap C R A Sinf)ᵀ * Ginf * errMap C R A Sinf + innovWeight C R Sinf)
    {L₀ : Matrix ι ι ℝ} (hL₀ : L₀.PosSemidef) (hM : IsUnit (1 + Ginf * (L₀ - Sinf)).det) :
    ∃ c γ : ℝ, 0 ≤ c ∧ 0 < γ ∧ γ < 1 ∧
      ∀ T, ‖riccatiIter C R A Qw L₀ T - Sinf‖ ≤ c * (γ * γ) ^ T := by
  have hslide : Tendsto (fun T => 1 + innovGramian C R A Sinf T * (L₀ - Sinf)) atTop
      (𝓝 (1 + Ginf * (L₀ - Sinf))) :=
    tendsto_const_nhds.add
      ((innovGramian_tendsto_of_stein hR hSpsd hFs hG).mul_const _)
  obtain ⟨b, hb⟩ := exists_norm_inv_le_of_tendsto hslide hM
  exact riccatiIter_sub_norm_le_of_isSchurStable hR hQw hSpsd hfix hL₀ hb hFs

/-- **The running product is geometrically bounded against a bounded
factor**: if `F∞` is Schur and `‖(I + (Σ₀ − Σ∞)𝒢_T)⁻¹‖ ≤ b` for all `T`, then
`‖Φ_T‖ ≤ c γᵀ` for some `γ < 1`, from `Φ_T = F∞ᵀ (I + (Σ₀ − Σ∞)𝒢_T)⁻¹`. -/
theorem norm_errProd_le_of_bounded (hR : R.PosDef) (hQw : Qw.PosSemidef)
    (hSpsd : Sinf.PosSemidef) (hfix : riccatiStep C R A Qw Sinf = Sinf)
    (hFs : IsSchurStable (errMap C R A Sinf))
    {L₀ : Matrix ι ι ℝ} (hL₀ : L₀.PosSemidef) {b : ℝ}
    (hb : ∀ T, ‖(1 + (L₀ - Sinf) * innovGramian C R A Sinf T)⁻¹‖ ≤ b) :
    ∃ c γ : ℝ, 0 ≤ c ∧ 0 < γ ∧ γ < 1 ∧
      ∀ T, ‖errProd C R A Qw L₀ T‖ ≤ c * γ ^ T := by
  obtain ⟨c, γ, hc, hγ0, hγ1, hpow⟩ := hFs.exists_norm_pow_le
  have hb0 : 0 ≤ b := le_trans (norm_nonneg _) (hb 0)
  refine ⟨c * b, γ, by positivity, hγ0, hγ1, fun T => ?_⟩
  rw [errProd_eq_closedForm hR hQw hSpsd hfix hL₀ T]
  calc ‖(errMap C R A Sinf) ^ T * (1 + (L₀ - Sinf) * innovGramian C R A Sinf T)⁻¹‖
      ≤ ‖(errMap C R A Sinf) ^ T‖
          * ‖(1 + (L₀ - Sinf) * innovGramian C R A Sinf T)⁻¹‖ :=
        Matrix.linfty_opNorm_mul _ _
    _ ≤ c * γ ^ T * b := mul_le_mul (hpow T) (hb T) (norm_nonneg _) (by positivity)
    _ = c * b * γ ^ T := by ring

end Estimation

/-! ### The gramian telescope through an intertwining -/

namespace Estimation

open Matrix LinearSystems Filter Topology

variable {ι κ κ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype κ'] [DecidableEq κ']

variable {C : Matrix κ ι ℝ} {R : Matrix κ κ ℝ} {A Sinf Ginf : Matrix ι ι ℝ}

/-- **The gramian telescopes through an intertwining**: let `F∞` be the Schur
error map at a PSD `Σ∞` and `𝒢∞` the solution of `𝒢∞ = F∞ᵀ𝒢∞F∞ + Ω`, the limit
of the forward gramians `∑_{k<T} (F∞ᵀ)ᵏ Ω F∞ᵏ`. If `F∞P = PE` with `E` Schur
and `X = F∞ᵀXE + ΩP`, then `𝒢∞P = X`:
`∑_{k<T} (F∞ᵀ)ᵏ Ω F∞ᵏ P = ∑_{k<T} [(F∞ᵀ)ᵏ X Eᵏ − (F∞ᵀ)ᵏ⁺¹ X Eᵏ⁺¹] = X − (F∞ᵀ)ᵀ X Eᵀ`,
and the last term dies. -/
theorem innovGramian_mul_eq_of_intertwine (hR : R.PosDef) (hSpsd : Sinf.PosSemidef)
    (hFs : IsSchurStable (errMap C R A Sinf))
    (hG : Ginf = (errMap C R A Sinf)ᵀ * Ginf * errMap C R A Sinf + innovWeight C R Sinf)
    {P X : Matrix ι κ' ℝ} {E : Matrix κ' κ' ℝ} (hE : IsSchurStable E)
    (hint : errMap C R A Sinf * P = P * E)
    (hsylv : X = (errMap C R A Sinf)ᵀ * X * E + innovWeight C R Sinf * P) :
    Ginf * P = X := by
  set F := errMap C R A Sinf with hFdef
  set Ω := innovWeight C R Sinf with hΩdef
  -- the intertwining for every power
  have hpow : ∀ k : ℕ, F ^ k * P = P * E ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Matrix.mul_assoc, hint, ← Matrix.mul_assoc, ih, Matrix.mul_assoc,
        ← pow_succ]
  -- each term of the gramian, pushed through `P`, is a difference
  have hterm : ∀ k : ℕ, Fᵀ ^ k * Ω * F ^ k * P
      = Fᵀ ^ k * X * E ^ k - Fᵀ ^ (k + 1) * X * E ^ (k + 1) := by
    intro k
    have hΩP : Ω * P = X - Fᵀ * X * E := by
      rw [eq_sub_iff_add_eq']
      exact hsylv.symm
    calc Fᵀ ^ k * Ω * F ^ k * P = Fᵀ ^ k * (Ω * P) * E ^ k := by
          rw [Matrix.mul_assoc, hpow k]
          simp only [Matrix.mul_assoc]
    _ = Fᵀ ^ k * X * E ^ k - Fᵀ ^ (k + 1) * X * E ^ (k + 1) := by
          rw [hΩP, Matrix.mul_sub, Matrix.sub_mul, pow_succ, pow_succ']
          simp only [Matrix.mul_assoc]
  -- so the partial sums telescope
  have hpartial : ∀ T : ℕ, innovGramian C R A Sinf T * P = X - Fᵀ ^ T * X * E ^ T := by
    intro T
    unfold innovGramian
    rw [Matrix.sum_mul]
    simp only [← hFdef, ← hΩdef, hterm]
    rw [Finset.sum_range_sub']
    simp
  -- and pass to the limit on both sides
  have hlim : Tendsto (fun T => innovGramian C R A Sinf T * P) atTop (𝓝 (Ginf * P)) :=
    (innovGramian_tendsto_of_stein hR hSpsd hFs hG).matrix_mul tendsto_const_nhds
  have hlim' : Tendsto (fun T => innovGramian C R A Sinf T * P) atTop (𝓝 X) := by
    simp only [hpartial]
    simpa using tendsto_const_nhds.sub (tendsto_pow_mul_mul_pow hFs.transpose hE X)
  exact tendsto_nhds_unique hlim hlim'

end Estimation

/-! ### An explicit basis of the second deflating subspace -/

namespace Estimation

open Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {C : Matrix κ ι ℝ} {R : Matrix κ κ ℝ} {A Qw Sinf Ginf : Matrix ι ι ℝ}

/-- The transposed shear form of the loop: `Aᵀ = (I + H_CΣ∞)F∞ᵀ`, with
`H_C = CᵀR⁻¹C`. -/
lemma transpose_eq_one_add_mul_errMap_transpose (hR : R.PosDef)
    (hSpsd : Sinf.PosSemidef) :
    Aᵀ = (1 + Cᵀ * R⁻¹ * C * Sinf) * (errMap C R A Sinf)ᵀ := by
  have hRinv : (R⁻¹)ᵀ = R⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, (Matrix.isHermitian_iff_isSymm.mp hR.1).eq]
  have hSt : Sinfᵀ = Sinf := (Matrix.isHermitian_iff_isSymm.mp hSpsd.1).eq
  have h := congrArg Matrix.transpose (errMap_mul_one_add (C := C) (A := A) hR hSpsd)
  rw [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_one,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hRinv, hSt] at h
  rw [← h]
  simp only [Matrix.mul_assoc]

/-- **Row (i) of the deflating relation** for the basis
`[X₋; Y₋] = [𝒢∞; Σ∞𝒢∞ − I]`, `E₋ = F∞`:
`𝒢∞ + H_C(Σ∞𝒢∞ − I) = Aᵀ𝒢∞F∞`. By `Aᵀ = (I + H_CΣ∞)F∞ᵀ`, the Stein equation
`F∞ᵀ𝒢∞F∞ = 𝒢∞ − Ω` and `(I + H_CΣ∞)Ω = H_C`. -/
theorem gramian_add_mul_sub_one_eq (hR : R.PosDef) (hSpsd : Sinf.PosSemidef)
    (hG : Ginf = (errMap C R A Sinf)ᵀ * Ginf * errMap C R A Sinf
      + innovWeight C R Sinf) :
    Ginf + Cᵀ * R⁻¹ * C * (Sinf * Ginf - 1)
      = Aᵀ * Ginf * errMap C R A Sinf := by
  have hStein : (errMap C R A Sinf)ᵀ * Ginf * errMap C R A Sinf
      = Ginf - innovWeight C R Sinf := by
    rw [eq_sub_iff_add_eq, ← hG]
  calc Ginf + Cᵀ * R⁻¹ * C * (Sinf * Ginf - 1)
      = (1 + Cᵀ * R⁻¹ * C * Sinf) * Ginf
          - (1 + Cᵀ * R⁻¹ * C * Sinf) * innovWeight C R Sinf := by
        rw [one_add_mul_innovWeight hR hSpsd, Matrix.mul_sub, Matrix.add_mul,
          Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc (Cᵀ * R⁻¹ * C)]
        abel
    _ = (1 + Cᵀ * R⁻¹ * C * Sinf)
          * ((errMap C R A Sinf)ᵀ * Ginf * errMap C R A Sinf) := by
        rw [hStein, Matrix.mul_sub]
    _ = Aᵀ * Ginf * errMap C R A Sinf := by
        rw [transpose_eq_one_add_mul_errMap_transpose (C := C) (A := A) hR hSpsd]
        simp only [Matrix.mul_assoc]

/-- **Row (ii) of the deflating relation** for the basis
`[X₋; Y₋] = [𝒢∞; Σ∞𝒢∞ − I]`, `E₋ = F∞`, at a fixed point `Σ∞`:
`A(Σ∞𝒢∞ − I) = (Σ∞𝒢∞ − I)F∞ − Q_w𝒢∞F∞`. By `Σ∞ − Q_w = F∞Σ∞Aᵀ`, row (i)
and `A = F∞(I + Σ∞H_C)`. -/
theorem mul_mul_sub_one_eq (hR : R.PosDef) (hSpsd : Sinf.PosSemidef)
    (hfix : riccatiStep C R A Qw Sinf = Sinf)
    (hG : Ginf = (errMap C R A Sinf)ᵀ * Ginf * errMap C R A Sinf
      + innovWeight C R Sinf) :
    A * (Sinf * Ginf - 1)
      = (Sinf * Ginf - 1) * errMap C R A Sinf - Qw * (Ginf * errMap C R A Sinf) := by
  have hrow1 := gramian_add_mul_sub_one_eq (A := A) hR hSpsd hG
  calc A * (Sinf * Ginf - 1)
      = errMap C R A Sinf * (1 + Sinf * (Cᵀ * R⁻¹ * C)) * (Sinf * Ginf - 1) := by
        rw [errMap_mul_one_add hR hSpsd]
    _ = errMap C R A Sinf * Sinf * (Ginf + Cᵀ * R⁻¹ * C * (Sinf * Ginf - 1))
          - errMap C R A Sinf := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
          Matrix.mul_one, Matrix.mul_assoc]
        abel
    _ = (Sinf - Qw) * (Ginf * errMap C R A Sinf) - errMap C R A Sinf := by
        rw [hrow1, sub_eq_errMap_mul_mul_transpose_of_fixed hfix]
        simp only [Matrix.mul_assoc]
    _ = (Sinf * Ginf - 1) * errMap C R A Sinf
          - Qw * (Ginf * errMap C R A Sinf) := by
        simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
        abel

/-- **The frame `[[I, X₋], [Σ∞, Y₋]]` is onto** for the basis
`[X₋; Y₋] = [𝒢∞; Σ∞𝒢∞ − I]`, whatever `𝒢∞`: every pair `(v, w)` is
`(α + X₋β, Σ∞α + Y₋β)` with `β = Σ∞v − w` and `α = v − X₋β`. -/
theorem exists_frame_split (Sinf Ginf : Matrix ι ι ℝ) (v w : ι → ℝ) :
    ∃ α β : ι → ℝ, v = α + Ginf *ᵥ β
      ∧ w = Sinf *ᵥ α + (Sinf * Ginf - 1) *ᵥ β := by
  refine ⟨v - Ginf *ᵥ (Sinf *ᵥ v - w), Sinf *ᵥ v - w, by abel, ?_⟩
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub]
  abel

end Estimation
