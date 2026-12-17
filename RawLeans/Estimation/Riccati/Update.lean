/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/
import RawLeans.Matrix.QuadFormBounds
import RawLeans.Matrix.InvSqrt
import RawLeans.Matrix.Block

/-!
# The filter Riccati map

The covariance recursion of the Kalman filter for `x⁺ = A x + w`,
`y = C x + v`, with measurement noise covariance `R ≻ 0` and process noise
covariance `Q_w ⪰ 0`, over arbitrary finite index types:

* `innovCov C R Σ = CΣCᵀ + R`, the innovation covariance;
* `measUpdate C R Σ = Σ − ΣCᵀ(CΣCᵀ + R)⁻¹CΣ`, the measurement update;
* `kalmanGain C R Σ = ΣCᵀ(CΣCᵀ + R)⁻¹` and the Joseph form
  `josephForm C R K Σ = (I − KC)Σ(I − KC)ᵀ + KRKᵀ`;
* `riccatiStep C R A Q_w Σ = A·measUpdate C R Σ·Aᵀ + Q_w`, one step of the
  filter Riccati difference equation, and `riccatiIter`, its iterates from a
  seed;
* `errMap C R A Σ = A(I − K(Σ)C)`, the error map (closed filter loop), and
  `errProd`, its transition products along a run.

Main results:

* the update is the Joseph form at the Kalman gain and the minimum of the
  Joseph form over all gains (`josephForm_sub_measUpdate`); hence the update,
  the step and the iterates are PSD and monotone in the Löwner order, and the
  iterates satisfy the comparison principle `riccatiIter_mono`;
* the update contracts (`sub_measUpdate_posSemidef`) and satisfies the
  inverse-free identity `U(Σ)(I + CᵀR⁻¹CΣ) = Σ` (`measUpdate_mul_one_add`);
* the square-root factorization `U(Σ) = Σ^{1/2}(I + DᵀR⁻¹D)⁻¹Σ^{1/2}`,
  `D = CΣ^{1/2}` (`measUpdate_eq_sqrt_mul_inv_mul_sqrt`), whose middle factor is
  positive definite, so the update preserves kernels,
  `ker U(Σ) = ker Σ^{1/2} = ker Σ` (`measUpdate_mulVec_eq_zero_iff`);
* the difference identity `R(Σ₁) − R(Σ₂) = F(Σ₁)(Σ₁ − Σ₂)F(Σ₂)ᵀ`
  (`riccatiStep_sub_riccatiStep`), its unrolled form along two runs, and the
  gap identity above a fixed point (`riccatiStep_add_sub_of_fixed`);
* at a PSD fixed point `Σ∞` with `Q_w = GQGᵀ`, `Q ≻ 0`, the kernel of `Σ∞` is
  `Aᵀ`-invariant and annihilated by `Gᵀ` (`dare_fixed_ker_transpose_invariant`),
  and the filter acts as the raw dynamics on it
  (`errMap_transpose_mulVec_eq`).

Nothing here needs a pseudoinverse of `Σ`: only `CΣCᵀ + R` is inverted.
-/

namespace Estimation

open Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable (C : Matrix κ ι ℝ) (R : Matrix κ κ ℝ)

/-- The innovation covariance `S(Σ) = CΣCᵀ + R`. -/
noncomputable def innovCov (Sg : Matrix ι ι ℝ) : Matrix κ κ ℝ :=
  C * Sg * Cᵀ + R

/-- The measurement update `U(Σ) = Σ − ΣCᵀS(Σ)⁻¹CΣ`. -/
noncomputable def measUpdate (Sg : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Sg - Sg * Cᵀ * (innovCov C R Sg)⁻¹ * (C * Sg)

/-- One step of the filter Riccati difference equation,
`R(Σ) = A·U(Σ)·Aᵀ + Q_w`. -/
noncomputable def riccatiStep (A Qw Sg : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  A * measUpdate C R Sg * Aᵀ + Qw

/-- The iterates `Σ_T` of the filter Riccati difference equation from the seed
`Σ_0 = L`. -/
noncomputable def riccatiIter (A Qw L : Matrix ι ι ℝ) :
    ℕ → Matrix ι ι ℝ
  | 0 => L
  | T + 1 => riccatiStep C R A Qw (riccatiIter A Qw L T)

omit [DecidableEq ι] in
/-- The iterates start at the seed. -/
@[simp]
lemma riccatiIter_zero (A Qw L : Matrix ι ι ℝ) :
    riccatiIter C R A Qw L 0 = L := rfl

omit [DecidableEq ι] in
/-- One more iterate is one more step. -/
lemma riccatiIter_succ (A Qw L : Matrix ι ι ℝ) (T : ℕ) :
    riccatiIter C R A Qw L (T + 1)
      = riccatiStep C R A Qw (riccatiIter C R A Qw L T) := rfl

variable {C R}
variable {Sg : Matrix ι ι ℝ}

/-! ### The innovation covariance -/

omit [DecidableEq ι] [DecidableEq κ] [Fintype κ] in
/-- The innovation covariance is positive definite. -/
lemma innovCov_posDef [Finite κ] (hR : R.PosDef) (hSg : Sg.PosSemidef) :
    (innovCov C R Sg).PosDef := by
  unfold innovCov
  have h1 : (C * Sg * Cᵀ).PosSemidef := by
    have h2 := hSg.mul_mul_conjTranspose_same C
    rwa [show Cᴴ = Cᵀ from
      Matrix.conjTranspose_eq_transpose_of_trivial _] at h2
  exact Matrix.PosDef.posSemidef_add h1 hR

omit [DecidableEq ι] [DecidableEq κ] [Fintype κ] in
/-- The innovation covariance is symmetric. -/
lemma innovCov_transpose [Finite κ] (hR : R.PosDef) (hSg : Sg.PosSemidef) :
    (innovCov C R Sg)ᵀ = innovCov C R Sg :=
  (Matrix.isHermitian_iff_isSymm.mp (innovCov_posDef hR hSg).1).eq

omit [DecidableEq ι] in
/-- The innovation covariance is invertible (right inverse). -/
lemma innovCov_mul_inv (hR : R.PosDef) (hSg : Sg.PosSemidef) :
    innovCov C R Sg * (innovCov C R Sg)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (innovCov_posDef hR hSg).isUnit)

omit [DecidableEq ι] in
/-- The innovation covariance is invertible (left inverse). -/
lemma innovCov_inv_mul (hR : R.PosDef) (hSg : Sg.PosSemidef) :
    (innovCov C R Sg)⁻¹ * innovCov C R Sg = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (innovCov_posDef hR hSg).isUnit)

omit [DecidableEq ι] in
/-- The inverse innovation covariance is symmetric. -/
lemma innovCov_inv_transpose (hR : R.PosDef) (hSg : Sg.PosSemidef) :
    ((innovCov C R Sg)⁻¹)ᵀ = (innovCov C R Sg)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, innovCov_transpose hR hSg]

/-! ### The Joseph form: the update as a gain minimization

`josephForm K Σ = (I−KC)Σ(I−KC)ᵀ + KRKᵀ` is the covariance of the
`K`-gain estimator; the update is its minimum over `K`, attained at
the Kalman gain `K* = ΣCᵀS⁻¹`. This is the variational
characterization that makes the update — hence the whole recursion —
monotone in the Löwner order. -/

variable (C R) in
/-- The Joseph (fixed-gain) form. -/
noncomputable def josephForm (K : Matrix ι κ ℝ) (Sg : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  (1 - K * C) * Sg * (1 - K * C)ᵀ + K * R * Kᵀ

variable (C R) in
/-- The Kalman gain `K* = ΣCᵀS⁻¹`. -/
noncomputable def kalmanGain (Sg : Matrix ι ι ℝ) : Matrix ι κ ℝ :=
  Sg * Cᵀ * (innovCov C R Sg)⁻¹

omit [DecidableEq κ] in
variable (C R) in
/-- Expansion of the Joseph form (pure distribution, no hypotheses):
`josephForm K Σ = Σ − K(CΣ) − ΣCᵀKᵀ + K·S(Σ)·Kᵀ`. -/
lemma josephForm_eq (K : Matrix ι κ ℝ) (Sg : Matrix ι ι ℝ) :
    josephForm C R K Sg
      = Sg - K * (C * Sg) - Sg * Cᵀ * Kᵀ + K * innovCov C R Sg * Kᵀ := by
  unfold josephForm innovCov
  simp only [Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_assoc]
  abel

omit [DecidableEq ι] in
/-- `S(Σ)·K*ᵀ = CΣ`. -/
lemma innovCov_mul_kalmanGain_transpose (hR : R.PosDef) (hSg : Sg.PosSemidef) :
    innovCov C R Sg * (kalmanGain C R Sg)ᵀ = C * Sg := by
  unfold kalmanGain
  rw [Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, innovCov_inv_transpose hR hSg,
    (Matrix.isHermitian_iff_isSymm.mp hSg.1).eq, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ ((innovCov C R Sg)⁻¹) _,
    ← Matrix.mul_assoc (innovCov C R Sg) _ _,
    innovCov_mul_inv hR hSg, Matrix.one_mul]

omit [DecidableEq ι] in
/-- `K*·S(Σ) = ΣCᵀ`. -/
lemma kalmanGain_mul_innovCov (hR : R.PosDef) (hSg : Sg.PosSemidef) :
    kalmanGain C R Sg * innovCov C R Sg = Sg * Cᵀ := by
  unfold kalmanGain
  rw [Matrix.mul_assoc, innovCov_inv_mul hR hSg, Matrix.mul_one]

/-- The update is the Joseph form at the Kalman gain, and every other
gain exceeds it by the innovation-weighted gain error:
`josephForm K Σ − U(Σ) = (K−K*)·S(Σ)·(K−K*)ᵀ`. -/
lemma josephForm_sub_measUpdate (hR : R.PosDef) (hSg : Sg.PosSemidef)
    (K : Matrix ι κ ℝ) :
    josephForm C R K Sg - measUpdate C R Sg
      = (K - kalmanGain C R Sg) * innovCov C R Sg
          * (K - kalmanGain C R Sg)ᵀ := by
  have hSKt : innovCov C R Sg * (kalmanGain C R Sg)ᵀ = C * Sg :=
    innovCov_mul_kalmanGain_transpose hR hSg
  have hKS : kalmanGain C R Sg * innovCov C R Sg = Sg * Cᵀ :=
    kalmanGain_mul_innovCov hR hSg
  have hKSKt : kalmanGain C R Sg * innovCov C R Sg
      * (kalmanGain C R Sg)ᵀ
      = Sg * Cᵀ * (innovCov C R Sg)⁻¹ * (C * Sg) := by
    rw [hKS]
    unfold kalmanGain
    rw [Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, innovCov_inv_transpose hR hSg,
      (Matrix.isHermitian_iff_isSymm.mp hSg.1).eq]
    simp only [Matrix.mul_assoc]
  have hRHS : (K - kalmanGain C R Sg) * innovCov C R Sg * (K - kalmanGain C R Sg)ᵀ
      = K * innovCov C R Sg * Kᵀ - K * (C * Sg) - Sg * Cᵀ * Kᵀ
        + Sg * Cᵀ * (innovCov C R Sg)⁻¹ * (C * Sg) := by
    simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub]
    rw [Matrix.mul_assoc K (innovCov C R Sg) (kalmanGain C R Sg)ᵀ, hSKt,
      hKSKt, hKS]
    abel
  rw [josephForm_eq, measUpdate, hRHS]
  abel

/-- The update is the Joseph form at the Kalman gain. -/
lemma measUpdate_eq_josephForm (hR : R.PosDef) (hSg : Sg.PosSemidef) :
    measUpdate C R Sg = josephForm C R (kalmanGain C R Sg) Sg := by
  have h := josephForm_sub_measUpdate (C := C) hR hSg (kalmanGain C R Sg)
  rw [sub_self, Matrix.zero_mul, Matrix.zero_mul] at h
  exact (sub_eq_zero.mp h).symm

/-! ### PSD, symmetry, contraction -/

omit [DecidableEq κ] in
/-- The Joseph form is PSD for every gain. -/
lemma josephForm_posSemidef (hR : R.PosDef) (hSg : Sg.PosSemidef)
    (K : Matrix ι κ ℝ) : (josephForm C R K Sg).PosSemidef := by
  unfold josephForm
  have h1 : ((1 - K * C) * Sg * (1 - K * C)ᵀ).PosSemidef := by
    have h := hSg.mul_mul_conjTranspose_same (1 - K * C)
    rwa [show (1 - K * C)ᴴ = (1 - K * C)ᵀ from
      Matrix.conjTranspose_eq_transpose_of_trivial _] at h
  have h2 : (K * R * Kᵀ).PosSemidef := by
    have h := hR.posSemidef.mul_mul_conjTranspose_same K
    rwa [show Kᴴ = Kᵀ from
      Matrix.conjTranspose_eq_transpose_of_trivial _] at h
  exact h1.add h2

omit [DecidableEq ι] in
/-- The update stays PSD. -/
lemma measUpdate_posSemidef (hR : R.PosDef) (hSg : Sg.PosSemidef) :
    (measUpdate C R Sg).PosSemidef := by
  classical
  rw [measUpdate_eq_josephForm hR hSg]
  exact josephForm_posSemidef hR hSg _

omit [DecidableEq ι] in
/-- The update is symmetric. -/
lemma measUpdate_isHermitian (hR : R.PosDef) (hSg : Sg.PosSemidef) :
    (measUpdate C R Sg).IsHermitian :=
  (measUpdate_posSemidef hR hSg).1

omit [DecidableEq ι] in
/-- The measurement correction in closed form:
`Σ − U(Σ) = ΣCᵀS⁻¹(CΣ)`. -/
lemma sub_measUpdate_eq :
    Sg - measUpdate C R Sg
      = Sg * Cᵀ * (innovCov C R Sg)⁻¹ * (C * Sg) := by
  unfold measUpdate
  abel

omit [DecidableEq ι] in
/-- **The update contracts**: `Σ − U(Σ) = ΣCᵀS⁻¹CΣ ⪰ 0`. -/
lemma sub_measUpdate_posSemidef (hR : R.PosDef) (hSg : Sg.PosSemidef) :
    (Sg - measUpdate C R Sg).PosSemidef := by
  have heq : Sg - measUpdate C R Sg
      = Sg * Cᵀ * (innovCov C R Sg)⁻¹ * (Sg * Cᵀ)ᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose,
      (Matrix.isHermitian_iff_isSymm.mp hSg.1).eq]
    exact sub_measUpdate_eq
  rw [heq]
  have h := ((innovCov_posDef (C := C) hR hSg).inv.posSemidef).mul_mul_conjTranspose_same
    (Sg * Cᵀ)
  rwa [show (Sg * Cᵀ)ᴴ = (Sg * Cᵀ)ᵀ from
    Matrix.conjTranspose_eq_transpose_of_trivial _] at h

/-! ### The key identity and kernel preservation -/

/-- The factored form `U(Σ) = (I − ΣCᵀS⁻¹C)·Σ`. -/
lemma measUpdate_eq_mul :
    measUpdate C R Sg = (1 - Sg * Cᵀ * (innovCov C R Sg)⁻¹ * C) * Sg := by
  unfold measUpdate
  rw [Matrix.sub_mul, Matrix.one_mul]
  simp only [Matrix.mul_assoc]

/-- **The key identity** `U(Σ)·(I + CᵀR⁻¹CΣ) = Σ` (inverse-free on the
`Σ` side). -/
lemma measUpdate_mul_one_add (hR : R.PosDef) (hSg : Sg.PosSemidef) :
    measUpdate C R Sg * (1 + Cᵀ * R⁻¹ * (C * Sg)) = Sg := by
  have hRinv : R * R⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
      hR.isUnit)
  have hbr : R⁻¹ - (innovCov C R Sg)⁻¹
      - (innovCov C R Sg)⁻¹ * (C * Sg * Cᵀ) * R⁻¹ = 0 := by
    have h1 : (1 : Matrix κ κ ℝ) + C * Sg * Cᵀ * R⁻¹
        = innovCov C R Sg * R⁻¹ := by
      unfold innovCov
      rw [Matrix.add_mul, hRinv]
      abel
    calc R⁻¹ - (innovCov C R Sg)⁻¹
          - (innovCov C R Sg)⁻¹ * (C * Sg * Cᵀ) * R⁻¹
        = R⁻¹ - (innovCov C R Sg)⁻¹ * (1 + C * Sg * Cᵀ * R⁻¹) := by
          rw [Matrix.mul_add, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
          abel
      _ = R⁻¹ - (innovCov C R Sg)⁻¹ * (innovCov C R Sg * R⁻¹) := by rw [h1]
      _ = 0 := by
          rw [← Matrix.mul_assoc, innovCov_inv_mul hR hSg,
            Matrix.one_mul, sub_self]
  have hexpand : measUpdate C R Sg * (1 + Cᵀ * R⁻¹ * (C * Sg)) - Sg
      = Sg * Cᵀ * (R⁻¹ - (innovCov C R Sg)⁻¹
          - (innovCov C R Sg)⁻¹ * (C * Sg * Cᵀ) * R⁻¹)
        * (C * Sg) := by
    unfold measUpdate
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add,
      Matrix.mul_one, Matrix.mul_assoc]
    abel
  rw [hbr, Matrix.mul_zero, Matrix.zero_mul] at hexpand
  exact sub_eq_zero.mp hexpand

/-- The transposed key identity `(I + ΣCᵀR⁻¹C)·U(Σ) = Σ`. -/
lemma one_add_mul_measUpdate (hR : R.PosDef) (hSg : Sg.PosSemidef) :
    (1 + Sg * (Cᵀ * (R⁻¹ * C))) * measUpdate C R Sg = Sg := by
  have hRit : (R⁻¹)ᵀ = R⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, (Matrix.isHermitian_iff_isSymm.mp hR.1).eq]
  have h := congrArg Matrix.transpose (measUpdate_mul_one_add (C := C) hR hSg)
  rw [Matrix.transpose_mul, (Matrix.isHermitian_iff_isSymm.mp hSg.1).eq] at h
  have h2 : (1 + Cᵀ * R⁻¹ * (C * Sg))ᵀ
      = 1 + Sg * (Cᵀ * (R⁻¹ * C)) := by
    rw [Matrix.transpose_add, Matrix.transpose_one]
    congr 1
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
      (Matrix.isHermitian_iff_isSymm.mp hSg.1).eq, hRit]
    simp only [Matrix.mul_assoc]
  rw [h2, (Matrix.isHermitian_iff_isSymm.mp (measUpdate_isHermitian hR hSg)).eq] at h
  exact h

/-! ### The update through the square root of the prior -/

section SqrtFactor

open scoped MatrixOrder

/-- The middle factor `(I + DᵀR⁻¹D)⁻¹` of the square-root factorization is
positive definite, for any `D` and `R ≻ 0`. -/
lemma one_add_transpose_mul_inv_mul_inv_posDef (hR : R.PosDef) (D : Matrix κ ι ℝ) :
    ((1 + Dᵀ * R⁻¹ * D)⁻¹).PosDef := by
  have hinj : (Dᵀ * R⁻¹ * D).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      hR.inv.posSemidef.conjTranspose_mul_mul_same D
  exact (PosDef.one.add_posSemidef hinj).inv

/-- **The square-root factorization of the update**:
`U(Σ) = Σ^{1/2} (I + DᵀR⁻¹D)⁻¹ Σ^{1/2}` with `D = CΣ^{1/2}`, for `Σ ⪰ 0`,
`R ≻ 0`. It is `U(Σ) = Σ^{1/2}[I − Dᵀ(DDᵀ + R)⁻¹D]Σ^{1/2}` read through the
push-through identity `I − Dᵀ(DDᵀ + R)⁻¹D = (I + DᵀR⁻¹D)⁻¹` (Woodbury). -/
theorem measUpdate_eq_sqrt_mul_inv_mul_sqrt (hR : R.PosDef) (hSg : Sg.PosSemidef) :
    measUpdate C R Sg
      = CFC.sqrt Sg * (1 + (C * CFC.sqrt Sg)ᵀ * R⁻¹ * (C * CFC.sqrt Sg))⁻¹
          * CFC.sqrt Sg := by
  set H := CFC.sqrt Sg
  set D := C * H with hDdef
  have hHt : Hᵀ = H := transpose_sqrt Sg
  have hHH : H * H = Sg := hSg.sqrt_mul_self
  -- the innovation covariance is `DDᵀ + R`
  have hinnov : innovCov C R Sg = R + D * Dᵀ := by
    rw [innovCov, add_comm, hDdef, Matrix.transpose_mul, hHt, ← hHH]
    simp only [Matrix.mul_assoc]
  -- the push-through identity (Woodbury at `A = I`)
  have hpush : (1 + Dᵀ * R⁻¹ * D)⁻¹ = 1 - Dᵀ * (innovCov C R Sg)⁻¹ * D := by
    have hRdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det _).mp hR.isUnit
    have hRinv : R⁻¹⁻¹ = R := Matrix.nonsing_inv_nonsing_inv R hRdet
    have hSu : IsUnit (R⁻¹⁻¹ + D * (1 : Matrix ι ι ℝ)⁻¹ * Dᵀ) := by
      rw [hRinv, inv_one, Matrix.mul_one, ← hinnov]
      exact (innovCov_posDef hR hSg).isUnit
    have hW := Matrix.add_mul_mul_inv_eq_sub (1 : Matrix ι ι ℝ) Dᵀ R⁻¹ D isUnit_one
      ((Matrix.isUnit_nonsing_inv_iff).mpr hR.isUnit) hSu
    rw [hW, hRinv, inv_one, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, ← hinnov]
  rw [hpush, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hHH, hDdef,
    Matrix.transpose_mul, hHt, measUpdate]
  congr 1
  rw [← hHH]
  simp only [Matrix.mul_assoc]

omit [DecidableEq ι] in
/-- **Kernel preservation**: `U(Σ)v = 0 ↔ Σv = 0`. The middle factor of
`U(Σ) = Σ^{1/2}(I + DᵀR⁻¹D)⁻¹Σ^{1/2}` is positive definite, so
`ker U(Σ) = ker Σ^{1/2}`, and `ker Σ^{1/2} = ker Σ`. -/
lemma measUpdate_mulVec_eq_zero_iff (hR : R.PosDef) (hSg : Sg.PosSemidef)
    {v : ι → ℝ} : measUpdate C R Sg *ᵥ v = 0 ↔ Sg *ᵥ v = 0 := by
  classical
  set H := CFC.sqrt Sg
  set M := (1 + (C * H)ᵀ * R⁻¹ * (C * H))⁻¹
  have hM : M.PosDef := one_add_transpose_mul_inv_mul_inv_posDef hR (C * H)
  have hfactor : measUpdate C R Sg = Hᵀ * M * H := by
    rw [measUpdate_eq_sqrt_mul_inv_mul_sqrt hR hSg, transpose_sqrt]
  rw [← hSg.sqrt_mulVec_eq_zero_iff]
  constructor
  · -- `ker U(Σ) ⊆ ker Σ^{1/2}`: `M(Σ^{1/2}v) = 0` and `M` is nonsingular
    intro hU
    rw [hfactor] at hU
    have hMH : M *ᵥ (H *ᵥ v) = 0 := hM.posSemidef.mulVec_eq_zero_of_conj hU
    have hMinj := congrArg (fun w => M⁻¹ *ᵥ w) hMH
    simpa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit)]
      using hMinj
  · intro hH
    rw [hfactor, ← Matrix.mulVec_mulVec, hH, Matrix.mulVec_zero]

end SqrtFactor

/-! ### Monotonicity and the comparison principle -/

omit [DecidableEq κ] in
/-- The Joseph form is monotone in `Σ` for a fixed gain. -/
lemma josephForm_mono {Sg₁ Sg₂ : Matrix ι ι ℝ}
    (h12 : (Sg₂ - Sg₁).PosSemidef) (K : Matrix ι κ ℝ) :
    (josephForm C R K Sg₂ - josephForm C R K Sg₁).PosSemidef := by
  have heq : josephForm C R K Sg₂ - josephForm C R K Sg₁
      = (1 - K * C) * (Sg₂ - Sg₁) * (1 - K * C)ᵀ := by
    unfold josephForm
    rw [Matrix.mul_sub (1 - K * C) Sg₂ Sg₁,
      Matrix.sub_mul ((1 - K * C) * Sg₂) ((1 - K * C) * Sg₁)
        (1 - K * C)ᵀ]
    abel
  rw [heq]
  have h := h12.mul_mul_conjTranspose_same (1 - K * C)
  rwa [show (1 - K * C)ᴴ = (1 - K * C)ᵀ from
    Matrix.conjTranspose_eq_transpose_of_trivial _] at h

omit [DecidableEq ι] in
/-- **The update is monotone in the Löwner order.** -/
lemma measUpdate_mono {Sg₁ Sg₂ : Matrix ι ι ℝ} (hR : R.PosDef)
    (hSg₁ : Sg₁.PosSemidef) (hSg₂ : Sg₂.PosSemidef)
    (h12 : (Sg₂ - Sg₁).PosSemidef) :
    (measUpdate C R Sg₂ - measUpdate C R Sg₁).PosSemidef := by
  classical
  have hsplit : measUpdate C R Sg₂ - measUpdate C R Sg₁
      = (josephForm C R (kalmanGain C R Sg₂) Sg₂
          - josephForm C R (kalmanGain C R Sg₂) Sg₁)
        + (josephForm C R (kalmanGain C R Sg₂) Sg₁
          - measUpdate C R Sg₁) := by
    rw [measUpdate_eq_josephForm hR hSg₂]
    abel
  rw [hsplit]
  refine Matrix.PosSemidef.add (josephForm_mono h12 _) ?_
  rw [josephForm_sub_measUpdate hR hSg₁]
  have h := ((innovCov_posDef (C := C) hR hSg₁).posSemidef).mul_mul_conjTranspose_same
    (kalmanGain C R Sg₂ - kalmanGain C R Sg₁)
  rwa [show (kalmanGain C R Sg₂ - kalmanGain C R Sg₁)ᴴ
      = (kalmanGain C R Sg₂ - kalmanGain C R Sg₁)ᵀ from
    Matrix.conjTranspose_eq_transpose_of_trivial _] at h

omit [DecidableEq ι] in
/-- One covariance step preserves PSD. -/
lemma riccatiStep_posSemidef {A Qw : Matrix ι ι ℝ} (hR : R.PosDef)
    (hQw : Qw.PosSemidef) (hSg : Sg.PosSemidef) :
    (riccatiStep C R A Qw Sg).PosSemidef := by
  unfold riccatiStep
  have h1 : (A * measUpdate C R Sg * Aᵀ).PosSemidef := by
    have h := (measUpdate_posSemidef (C := C) hR hSg).mul_mul_conjTranspose_same A
    rwa [show Aᴴ = Aᵀ from
      Matrix.conjTranspose_eq_transpose_of_trivial _] at h
  exact h1.add hQw

omit [DecidableEq ι] in
/-- One covariance step is monotone in the Löwner order. -/
lemma riccatiStep_mono {A Qw Sg₁ Sg₂ : Matrix ι ι ℝ} (hR : R.PosDef)
    (hSg₁ : Sg₁.PosSemidef) (hSg₂ : Sg₂.PosSemidef)
    (h12 : (Sg₂ - Sg₁).PosSemidef) :
    (riccatiStep C R A Qw Sg₂ - riccatiStep C R A Qw Sg₁).PosSemidef := by
  have heq : riccatiStep C R A Qw Sg₂ - riccatiStep C R A Qw Sg₁
      = A * (measUpdate C R Sg₂ - measUpdate C R Sg₁) * Aᵀ := by
    unfold riccatiStep
    rw [Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [heq]
  have h := (measUpdate_mono (C := C) hR hSg₁ hSg₂ h12).mul_mul_conjTranspose_same A
  rwa [show Aᴴ = Aᵀ from
    Matrix.conjTranspose_eq_transpose_of_trivial _] at h

omit [DecidableEq ι] in
/-- The iterates stay PSD. -/
lemma riccatiIter_posSemidef {A Qw L : Matrix ι ι ℝ} (hR : R.PosDef)
    (hQw : Qw.PosSemidef) (hL : L.PosSemidef) :
    ∀ T, (riccatiIter C R A Qw L T).PosSemidef
  | 0 => hL
  | T + 1 => riccatiStep_posSemidef hR hQw (riccatiIter_posSemidef hR hQw hL T)

omit [DecidableEq ι] in
/-- **The comparison principle**: the recursion is
monotone in the initial condition, at every horizon. -/
theorem riccatiIter_mono {A Qw L₁ L₂ : Matrix ι ι ℝ} (hR : R.PosDef)
    (hQw : Qw.PosSemidef) (hL₁ : L₁.PosSemidef) (hL₂ : L₂.PosSemidef)
    (h12 : (L₂ - L₁).PosSemidef) :
    ∀ T, (riccatiIter C R A Qw L₂ T - riccatiIter C R A Qw L₁ T).PosSemidef
  | 0 => h12
  | T + 1 => riccatiStep_mono hR
      (riccatiIter_posSemidef hR hQw hL₁ T)
      (riccatiIter_posSemidef hR hQw hL₂ T)
      (riccatiIter_mono hR hQw hL₁ hL₂ h12 T)


variable (C R) in
/-- The error map `F(Σ) = A(I − K(Σ)C)`: the closed loop of the filter with
gain `K(Σ)`. -/
noncomputable def errMap (A Sg : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  A * (1 - kalmanGain C R Sg * C)

variable (C R) in
/-- The error-map transition products along a trajectory
(`Φ_T = F(Σ_{T−1})⋯F(Σ₀)`, newest factor first). -/
noncomputable def errProd (A Qw L : Matrix ι ι ℝ) : ℕ → Matrix ι ι ℝ
  | 0 => 1
  | T + 1 => errMap C R A (riccatiIter C R A Qw L T) * errProd A Qw L T

/-- The empty transition product is the identity. -/
@[simp]
lemma errProd_zero (A Qw L : Matrix ι ι ℝ) :
    errProd C R A Qw L 0 = 1 := rfl

/-- The transition product gains the newest error map on the left. -/
lemma errProd_succ (A Qw L : Matrix ι ι ℝ) (T : ℕ) :
    errProd C R A Qw L (T + 1)
      = errMap C R A (riccatiIter C R A Qw L T)
        * errProd C R A Qw L T := rfl

/-- The transposed error map in predictor form:
`F(Σ)ᵀ = Aᵀ − Cᵀ(A K(Σ))ᵀ`. -/
lemma errMap_transpose (A Sg : Matrix ι ι ℝ) :
    (errMap C R A Sg)ᵀ = Aᵀ - Cᵀ * (A * kalmanGain C R Sg)ᵀ := by
  unfold errMap
  rw [Matrix.transpose_mul, Matrix.transpose_sub,
    Matrix.transpose_one, Matrix.transpose_mul, Matrix.sub_mul,
    Matrix.one_mul, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-! ### The gain identity `U(Σ)Cᵀ = K(Σ)R` and its consequences -/

omit [DecidableEq ι] in
/-- `U(Σ)·Cᵀ = K(Σ)·R`. -/
lemma measUpdate_mul_transpose (hR : R.PosDef) (hSg : Sg.PosSemidef) :
    measUpdate C R Sg * Cᵀ = kalmanGain C R Sg * R := by
  have hCS : C * Sg * Cᵀ = innovCov C R Sg - R := by
    unfold innovCov; abel
  unfold measUpdate kalmanGain
  rw [Matrix.sub_mul,
    Matrix.mul_assoc (Sg * Cᵀ * (innovCov C R Sg)⁻¹) (C * Sg) Cᵀ,
    show C * Sg * Cᵀ = innovCov C R Sg - R from hCS,
    Matrix.mul_sub,
    Matrix.mul_assoc (Sg * Cᵀ) ((innovCov C R Sg)⁻¹) (innovCov C R Sg),
    innovCov_inv_mul hR hSg, Matrix.mul_one]
  abel

omit [DecidableEq ι] in
/-- `C·U(Σ) = R·K(Σ)ᵀ`. -/
lemma mul_measUpdate (hR : R.PosDef) (hSg : Sg.PosSemidef) :
    C * measUpdate C R Sg = R * (kalmanGain C R Sg)ᵀ := by
  have h := congrArg Matrix.transpose (measUpdate_mul_transpose (C := C) hR hSg)
  rw [Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose,
    (Matrix.isHermitian_iff_isSymm.mp (measUpdate_isHermitian hR hSg)).eq,
    (Matrix.isHermitian_iff_isSymm.mp hR.1).eq] at h
  exact h

/-- `U(Σ) = (I − K(Σ)C)·Σ`. -/
lemma measUpdate_eq_one_sub_kalmanGain_mul_mul :
    measUpdate C R Sg = (1 - kalmanGain C R Sg * C) * Sg := by
  rw [measUpdate_eq_mul]; rfl

/-- `U(Σ) = Σ·(I − K(Σ)C)ᵀ`. -/
lemma measUpdate_eq_mul_one_sub_kalmanGain_mul_transpose (hR : R.PosDef) (hSg : Sg.PosSemidef) :
    measUpdate C R Sg = Sg * (1 - kalmanGain C R Sg * C)ᵀ := by
  have h := congrArg Matrix.transpose
    (measUpdate_eq_one_sub_kalmanGain_mul_mul (C := C) (R := R) (Sg := Sg))
  rw [(Matrix.isHermitian_iff_isSymm.mp (measUpdate_isHermitian hR hSg)).eq, Matrix.transpose_mul,
    (Matrix.isHermitian_iff_isSymm.mp hSg.1).eq] at h
  exact h

/-! ### The difference identity -/

/-- The update-level difference identity:
`U(Σ₁) − U(Σ₂) = (I−K₁C)(Σ₁−Σ₂)(I−K₂C)ᵀ`. -/
lemma measUpdate_sub_measUpdate {Sg₁ Sg₂ : Matrix ι ι ℝ} (hR : R.PosDef)
    (hSg₁ : Sg₁.PosSemidef) (hSg₂ : Sg₂.PosSemidef) :
    measUpdate C R Sg₁ - measUpdate C R Sg₂
      = (1 - kalmanGain C R Sg₁ * C) * (Sg₁ - Sg₂)
          * (1 - kalmanGain C R Sg₂ * C)ᵀ := by
  have hexp : (1 - kalmanGain C R Sg₁ * C) * (Sg₁ - Sg₂)
        * (1 - kalmanGain C R Sg₂ * C)ᵀ
      = measUpdate C R Sg₁ * (1 - kalmanGain C R Sg₂ * C)ᵀ
        - (1 - kalmanGain C R Sg₁ * C) * measUpdate C R Sg₂ := by
    rw [Matrix.mul_sub (1 - kalmanGain C R Sg₁ * C) Sg₁ Sg₂,
      Matrix.sub_mul ((1 - kalmanGain C R Sg₁ * C) * Sg₁)
        ((1 - kalmanGain C R Sg₁ * C) * Sg₂) (1 - kalmanGain C R Sg₂ * C)ᵀ,
      ← measUpdate_eq_one_sub_kalmanGain_mul_mul,
      Matrix.mul_assoc (1 - kalmanGain C R Sg₁ * C) Sg₂
        (1 - kalmanGain C R Sg₂ * C)ᵀ,
      ← measUpdate_eq_mul_one_sub_kalmanGain_mul_transpose hR hSg₂]
  have h1 : measUpdate C R Sg₁ * (1 - kalmanGain C R Sg₂ * C)ᵀ
      = measUpdate C R Sg₁
        - kalmanGain C R Sg₁ * R * (kalmanGain C R Sg₂)ᵀ := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.mul_sub, Matrix.mul_one,
      ← Matrix.mul_assoc (measUpdate C R Sg₁) Cᵀ (kalmanGain C R Sg₂)ᵀ,
      measUpdate_mul_transpose hR hSg₁]
  have h2 : (1 - kalmanGain C R Sg₁ * C) * measUpdate C R Sg₂
      = measUpdate C R Sg₂
        - kalmanGain C R Sg₁ * R * (kalmanGain C R Sg₂)ᵀ := by
    rw [Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_assoc (kalmanGain C R Sg₁) C (measUpdate C R Sg₂),
      mul_measUpdate hR hSg₂,
      ← Matrix.mul_assoc (kalmanGain C R Sg₁) R (kalmanGain C R Sg₂)ᵀ]
  rw [hexp, h1, h2]
  abel

/-- **The difference identity**:
`R(Σ₁) − R(Σ₂) = F(Σ₁)(Σ₁−Σ₂)F(Σ₂)ᵀ`. -/
theorem riccatiStep_sub_riccatiStep {A Qw Sg₁ Sg₂ : Matrix ι ι ℝ} (hR : R.PosDef)
    (hSg₁ : Sg₁.PosSemidef) (hSg₂ : Sg₂.PosSemidef) :
    riccatiStep C R A Qw Sg₁ - riccatiStep C R A Qw Sg₂
      = errMap C R A Sg₁ * (Sg₁ - Sg₂) * (errMap C R A Sg₂)ᵀ := by
  have h : riccatiStep C R A Qw Sg₁ - riccatiStep C R A Qw Sg₂
      = A * (measUpdate C R Sg₁ - measUpdate C R Sg₂) * Aᵀ := by
    unfold riccatiStep
    rw [Matrix.mul_sub A (measUpdate C R Sg₁) (measUpdate C R Sg₂), Matrix.sub_mul]
    abel
  rw [h, measUpdate_sub_measUpdate hR hSg₁ hSg₂]
  unfold errMap
  rw [Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- **The unrolled difference**:
`Σ_T(L₁) − Σ_T(L₂) = Φ_T(L₁)·(L₁−L₂)·Φ_T(L₂)ᵀ`. -/
theorem riccatiIter_sub_riccatiIter {A Qw L₁ L₂ : Matrix ι ι ℝ} (hR : R.PosDef)
    (hQw : Qw.PosSemidef) (hL₁ : L₁.PosSemidef) (hL₂ : L₂.PosSemidef) :
    ∀ T, riccatiIter C R A Qw L₁ T - riccatiIter C R A Qw L₂ T
      = errProd C R A Qw L₁ T * (L₁ - L₂)
          * (errProd C R A Qw L₂ T)ᵀ
  | 0 => by simp
  | T + 1 => by
    rw [riccatiIter_succ, riccatiIter_succ,
      riccatiStep_sub_riccatiStep hR (riccatiIter_posSemidef hR hQw hL₁ T)
        (riccatiIter_posSemidef hR hQw hL₂ T),
      riccatiIter_sub_riccatiIter hR hQw hL₁ hL₂ T,
      errProd_succ, errProd_succ, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]

/-! ### The gap above a fixed point -/

/-- The gain factorization about a base covariance:
`I − K(Σ+V)C = (I − K(Σ)C)(I − VCᵀS(Σ+V)⁻¹C)`. -/
lemma one_sub_kalmanGain_add_mul (hR : R.PosDef) (hSg : Sg.PosSemidef)
    {V : Matrix ι ι ℝ} (hSV : (Sg + V).PosSemidef) :
    1 - kalmanGain C R (Sg + V) * C
      = (1 - kalmanGain C R Sg * C)
        * (1 - V * Cᵀ * (innovCov C R (Sg + V))⁻¹ * C) := by
  have hCVC : C * V * Cᵀ = innovCov C R (Sg + V) - innovCov C R Sg := by
    unfold innovCov
    rw [Matrix.mul_add C Sg V, Matrix.add_mul]
    abel
  have hKCW : kalmanGain C R Sg * C * (V * Cᵀ * (innovCov C R (Sg + V))⁻¹ * C)
      = kalmanGain C R Sg * C
        - Sg * Cᵀ * (innovCov C R (Sg + V))⁻¹ * C := by
    have h1 : kalmanGain C R Sg * C * (V * Cᵀ * (innovCov C R (Sg + V))⁻¹ * C)
        = kalmanGain C R Sg * (C * V * Cᵀ)
            * ((innovCov C R (Sg + V))⁻¹ * C) := by
      simp only [Matrix.mul_assoc]
    rw [h1, hCVC, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_assoc (kalmanGain C R Sg) (innovCov C R (Sg + V)) _,
      ← Matrix.mul_assoc (innovCov C R (Sg + V)) _ C,
      innovCov_mul_inv hR hSV, Matrix.one_mul,
      kalmanGain_mul_innovCov hR hSg]
    simp only [Matrix.mul_assoc]
  have hKplus : kalmanGain C R (Sg + V) * C
      = Sg * Cᵀ * (innovCov C R (Sg + V))⁻¹ * C
        + V * Cᵀ * (innovCov C R (Sg + V))⁻¹ * C := by
    unfold kalmanGain
    rw [Matrix.add_mul Sg V Cᵀ, Matrix.add_mul, Matrix.add_mul]
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul,
    hKCW, hKplus]
  abel

/-- **The gap identity**: at a fixed point `Σ∞`,
`R(Σ∞+V) − Σ∞ = F∞·(V − VCᵀS_V⁻¹CV)·F∞ᵀ`. -/
theorem riccatiStep_add_sub_of_fixed {A Qw Sinf V : Matrix ι ι ℝ} (hR : R.PosDef)
    (hSinf : Sinf.PosSemidef) (hSV : (Sinf + V).PosSemidef)
    (hfix : riccatiStep C R A Qw Sinf = Sinf) :
    riccatiStep C R A Qw (Sinf + V) - Sinf
      = errMap C R A Sinf
        * (V - V * Cᵀ * (innovCov C R (Sinf + V))⁻¹ * (C * V))
        * (errMap C R A Sinf)ᵀ := by
  have h1 : riccatiStep C R A Qw (Sinf + V) - Sinf
      = errMap C R A (Sinf + V) * V * (errMap C R A Sinf)ᵀ := by
    have h0 := riccatiStep_sub_riccatiStep (C := C) (A := A) (Qw := Qw) hR hSV hSinf
    rw [add_sub_cancel_left, hfix] at h0
    exact h0
  rw [h1]
  unfold errMap
  rw [one_sub_kalmanGain_add_mul hR hSinf hSV]
  have h2 : V - V * Cᵀ * (innovCov C R (Sinf + V))⁻¹ * (C * V)
      = (1 - V * Cᵀ * (innovCov C R (Sinf + V))⁻¹ * C) * V := by
    rw [Matrix.sub_mul, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  rw [h2]
  simp only [Matrix.mul_assoc]

/-- **Domination above a fixed point**:
`R(Σ∞+V) − Σ∞ ⪯ F∞VF∞ᵀ` — above the fixed point, the gap is dominated
by the fixed loop. -/
theorem riccatiStep_add_sub_le_of_fixed {A Qw Sinf V : Matrix ι ι ℝ} (hR : R.PosDef)
    (hSinf : Sinf.PosSemidef) (hV : V.PosSemidef)
    (hfix : riccatiStep C R A Qw Sinf = Sinf) :
    (errMap C R A Sinf * V * (errMap C R A Sinf)ᵀ
      - (riccatiStep C R A Qw (Sinf + V) - Sinf)).PosSemidef := by
  rw [riccatiStep_add_sub_of_fixed hR hSinf (hSinf.add hV) hfix]
  have heq : errMap C R A Sinf * V * (errMap C R A Sinf)ᵀ
      - errMap C R A Sinf
          * (V - V * Cᵀ * (innovCov C R (Sinf + V))⁻¹ * (C * V))
          * (errMap C R A Sinf)ᵀ
      = errMap C R A Sinf * V * Cᵀ * (innovCov C R (Sinf + V))⁻¹
          * (errMap C R A Sinf * V * Cᵀ)ᵀ := by
    rw [Matrix.mul_sub (errMap C R A Sinf) V _, Matrix.sub_mul]
    rw [Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, (Matrix.isHermitian_iff_isSymm.mp hV.1).eq]
    simp only [Matrix.mul_assoc]
    abel
  rw [heq]
  have hSV : (Sinf + V).PosSemidef := hSinf.add hV
  have h := ((innovCov_posDef (C := C) hR hSV).inv.posSemidef).mul_mul_conjTranspose_same
    (errMap C R A Sinf * V * Cᵀ)
  rwa [show (errMap C R A Sinf * V * Cᵀ)ᴴ
      = (errMap C R A Sinf * V * Cᵀ)ᵀ from
    Matrix.conjTranspose_eq_transpose_of_trivial _] at h

/-- The fixed point in predictor-Joseph form (general). -/
lemma fixed_predictor_stein {A Qw : Matrix ι ι ℝ} (hR : R.PosDef)
    {P : Matrix ι ι ℝ} (hP : P.PosSemidef)
    (hfix : riccatiStep C R A Qw P = P) :
    P = errMap C R A P * P * (errMap C R A P)ᵀ
      + (A * kalmanGain C R P) * R * (A * kalmanGain C R P)ᵀ + Qw := by
  conv_lhs => rw [← hfix]
  rw [riccatiStep, measUpdate_eq_josephForm hR hP]
  unfold josephForm errMap
  simp only [Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_assoc]


/-! ### The zero seed -/

omit [DecidableEq ι] in
/-- The update of the zero covariance is zero. -/
lemma measUpdate_zero : measUpdate C R (0 : Matrix ι ι ℝ) = 0 := by
  unfold measUpdate
  simp

omit [DecidableEq ι] in
/-- One step from the zero covariance gives the process noise `Q_w`. -/
lemma riccatiStep_zero {A Qw : Matrix ι ι ℝ} :
    riccatiStep C R A Qw (0 : Matrix ι ι ℝ) = Qw := by
  unfold riccatiStep
  rw [measUpdate_zero]
  simp

omit [DecidableEq ι] in
/-- The iterates from `L`, shifted by one, are the iterates from the step
of `L`. -/
lemma riccatiIter_shift {A Qw L : Matrix ι ι ℝ} (T : ℕ) :
    riccatiIter C R A Qw L (T + 1)
      = riccatiIter C R A Qw (riccatiStep C R A Qw L) T := by
  induction T with
  | zero => rfl
  | succ T ih => rw [riccatiIter_succ, ih, ← riccatiIter_succ]

omit [DecidableEq ι] in
/-- The zero-seed run is Löwner-nondecreasing. -/
lemma riccatiIter_zero_mono {A Qw : Matrix ι ι ℝ} (hR : R.PosDef)
    (hQw : Qw.PosSemidef) (T : ℕ) :
    (riccatiIter C R A Qw 0 (T + 1) - riccatiIter C R A Qw 0 T).PosSemidef := by
  rw [riccatiIter_shift, riccatiStep_zero]
  exact riccatiIter_mono hR hQw Matrix.PosSemidef.zero hQw
    (by simpa using hQw) T


/-! ### Kernel invariance at a fixed point -/

section Kernel

variable {κg : Type*} [Fintype κg]
variable {C : Matrix κ ι ℝ} {R : Matrix κ κ ℝ} {A Qw Sinf : Matrix ι ι ℝ}

omit [DecidableEq ι] in
/-- **Kernel invariance and noise annihilation** at a PSD fixed point
with `Q_w = GQGᵀ`, `Q ≻ 0`: for `w ∈ ker Σ∞`,
`Aᵀw ∈ ker Σ∞` and `Gᵀw = 0`. -/
theorem dare_fixed_ker_transpose_invariant (hR : R.PosDef) (hSinf : Sinf.PosSemidef)
    (hfix : riccatiStep C R A Qw Sinf = Sinf)
    {G : Matrix ι κg ℝ} {Q : Matrix κg κg ℝ} (hQ : Q.PosDef)
    (hQw : Qw = G * Q * Gᵀ)
    {w : ι → ℝ} (hw : Sinf *ᵥ w = 0) :
    Sinf *ᵥ (Aᵀ *ᵥ w) = 0 ∧ Gᵀ *ᵥ w = 0 := by
  -- split 0 = w'Σ∞w = ‖·‖²_{U} (Aᵀw) + ‖·‖²_Q (Gᵀw)
  have hq0 : quadForm Sinf w = 0 := by
    rw [quadForm, hw, dotProduct_zero]
  have hsplit : quadForm (measUpdate C R Sinf) (Aᵀ *ᵥ w)
      + quadForm Q (Gᵀ *ᵥ w) = 0 := by
    have h1 : quadForm (measUpdate C R Sinf) (Aᵀ *ᵥ w)
        = quadForm (A * measUpdate C R Sinf * Aᵀ) w := by
      rw [quadForm_mulVec, Matrix.transpose_transpose]
    have h2 : quadForm Q (Gᵀ *ᵥ w) = quadForm Qw w := by
      rw [quadForm_mulVec, Matrix.transpose_transpose, hQw]
    rw [h1, h2, ← quadForm_add_left]
    have h3 : A * measUpdate C R Sinf * Aᵀ + Qw = Sinf := by
      conv_rhs => rw [← hfix]
      rfl
    rw [h3, hq0]
  have hU : (0 : ℝ) ≤ quadForm (measUpdate C R Sinf) (Aᵀ *ᵥ w) :=
    (measUpdate_posSemidef hR hSinf).quadForm_nonneg _
  have hQq : (0 : ℝ) ≤ quadForm Q (Gᵀ *ᵥ w) :=
    hQ.posSemidef.quadForm_nonneg _
  constructor
  · -- U(Σ∞)(Aᵀw) = 0, then kernel preservation
    have hU0 : quadForm (measUpdate C R Sinf) (Aᵀ *ᵥ w) = 0 := by linarith
    have hUker : measUpdate C R Sinf *ᵥ (Aᵀ *ᵥ w) = 0 :=
      ((measUpdate_posSemidef hR hSinf).dotProduct_mulVec_zero_iff _).mp hU0
    exact (measUpdate_mulVec_eq_zero_iff hR hSinf).mp hUker
  · -- Q ≻ 0 forces Gᵀw = 0
    have hQ0 : quadForm Q (Gᵀ *ᵥ w) = 0 := by linarith
    by_contra hne
    exact absurd hQ0 (ne_of_gt (hQ.quadForm_pos hne))

/-- **The filter does not act on exactly-known directions**:
`F∞ᵀw = Aᵀw` whenever `Σ∞(Aᵀw) = 0` (no fixed point needed — pure
gain algebra plus symmetry). -/
theorem errMap_transpose_mulVec_eq (hR : R.PosDef)
    (hSinf : Sinf.PosSemidef) {w : ι → ℝ}
    (hw' : Sinf *ᵥ (Aᵀ *ᵥ w) = 0) :
    (errMap C R A Sinf)ᵀ *ᵥ w = Aᵀ *ᵥ w := by
  have hKt : (kalmanGain C R Sinf)ᵀ
      = (innovCov C R Sinf)⁻¹ * (C * Sinf) := by
    unfold kalmanGain
    rw [Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, innovCov_inv_transpose hR hSinf,
      (Matrix.isHermitian_iff_isSymm.mp hSinf.1).eq]
  have hexp : (errMap C R A Sinf)ᵀ
      = Aᵀ - Cᵀ * ((innovCov C R Sinf)⁻¹ * (C * Sinf)) * Aᵀ := by
    unfold errMap
    rw [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.transpose_mul, hKt, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_assoc]
  rw [hexp, Matrix.sub_mulVec]
  have h0 : (Cᵀ * ((innovCov C R Sinf)⁻¹ * (C * Sinf)) * Aᵀ) *ᵥ w
      = 0 := by
    have h1 : (Cᵀ * ((innovCov C R Sinf)⁻¹ * (C * Sinf)) * Aᵀ) *ᵥ w
        = Cᵀ *ᵥ ((innovCov C R Sinf)⁻¹ *ᵥ (C *ᵥ (Sinf *ᵥ (Aᵀ *ᵥ w)))) := by
      simp only [← Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [h1, hw']
    simp
  rw [h0, sub_zero]

end Kernel

end Estimation
