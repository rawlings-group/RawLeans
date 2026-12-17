/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/
import RawLeans.Estimation.System
import RawLeans.Estimation.Riccati.Update

/-!
# The time-varying Kalman filter of the estimation problem

The discrete Riccati iteration on the error covariance, the filter
gains, and the error-transition products, for a `GeneralSystem`
(whose stored data are the *inverse* covariances `Qi = Q⁻¹`,
`Ri = R⁻¹`). Well-posedness (`Σ(k) ≥ 0`, invertible innovation
covariance) and the measurement-update algebra needed by the
arrival-cost recursion come from the library's
filter Riccati map (`Estimation.Riccati.Update`), of which the objects
here are the instances at the system's data: `dreStep` is `riccatiStep`,
`dre` is `riccatiIter`, `MΣ` is `measUpdate`, and `errF`/`kfErrTrans`
equal `errMap`/`errProd`. Everything is image-parameterized — no
pseudoinverses, no matrix square roots.

`GeneralSystem.IsStrongSolution` is a strong solution of the problem's filter
Riccati equation; the covariance iterates are congruent under a change of
coordinates (`dre_conj`) and are the filter iterates from the new prior for
`withPrior` (`dre_withPrior`).
-/

namespace Estimation

open Matrix LinearSystems

namespace GeneralSystem

variable {n m p : ℕ} (S : GeneralSystem n m p)

/-! ### Covariance data -/

/-- The process covariance `Q = Qi⁻¹`. -/
noncomputable def Qcov : Matrix (Fin m) (Fin m) ℝ := S.Qi⁻¹

/-- The measurement covariance `R = Ri⁻¹`. -/
noncomputable def Rcov : Matrix (Fin p) (Fin p) ℝ := S.Ri⁻¹

/-- The process covariance is positive definite. -/
lemma Qcov_posDef : S.Qcov.PosDef := S.hQi.inv

/-- The measurement covariance is positive definite. -/
lemma Rcov_posDef : S.Rcov.PosDef := S.hRi.inv

/-- `Q⁻¹ Q = I`. -/
lemma Qi_mul_Qcov : S.Qi * S.Qcov = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
    S.hQi.isUnit)

private lemma Ri_mul_Rcov : S.Ri * S.Rcov = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
    S.hRi.isUnit)

/-- `R R⁻¹ = I`. -/
lemma Rcov_mul_Ri : S.Rcov * S.Ri = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
    S.hRi.isUnit)

/-! ### One covariance step

The filter objects are the library's filter Riccati map
(`Estimation.Riccati.Update`) at the system's data `C`, `R = Ri⁻¹`,
`A` and `Q_w = GQGᵀ`: `innovS` is `innovCov`, `measM Σ · Σ` is
`measUpdate`, `dreStep` is `riccatiStep`, `dre` is `riccatiIter`, the
prediction gain is `A` times `kalmanGain`, and `errF` is `errMap`. -/

variable (Sg : Matrix (Fin n) (Fin n) ℝ)

/-- The innovation covariance `S = CΣC' + R`. -/
noncomputable def innovS : Matrix (Fin p) (Fin p) ℝ :=
  innovCov S.C S.Rcov Sg

/-- The measurement-update factor `M = I − ΣC'S⁻¹C`. -/
noncomputable def measM : Matrix (Fin n) (Fin n) ℝ :=
  1 - Sg * S.Cᵀ * (S.innovS Sg)⁻¹ * S.C

/-- One step of the covariance recursion (the Riccati difference equation):
`Σ⁺ = A(Σ − ΣC'S⁻¹CΣ)A' + GQG'`. -/
noncomputable def dreStep : Matrix (Fin n) (Fin n) ℝ :=
  riccatiStep S.C S.Rcov S.A (S.G * S.Qcov * S.Gᵀ) Sg

/-- The prediction gain `L = AΣC'S⁻¹`. -/
noncomputable def kfGain : Matrix (Fin n) (Fin p) ℝ :=
  S.A * Sg * S.Cᵀ * (S.innovS Sg)⁻¹

/-- The filter-error transition `F = A − LC = A·M`. -/
noncomputable def errF : Matrix (Fin n) (Fin n) ℝ :=
  S.A - S.kfGain Sg * S.C

/-- `MΣ` is the measurement update `Σ − ΣC'S⁻¹CΣ`. -/
lemma measM_mul_eq_measUpdate :
    S.measM Sg * Sg = measUpdate S.C S.Rcov Sg :=
  measUpdate_eq_mul.symm

/-- The covariance step in the factored form `Σ⁺ = A(MΣ)A' + GQG'`. -/
lemma dreStep_eq :
    S.dreStep Sg = S.A * (S.measM Sg * Sg) * S.Aᵀ + S.G * S.Qcov * S.Gᵀ := by
  rw [measM_mul_eq_measUpdate]
  rfl

/-- The prediction gain is `A` times the Kalman (filter) gain. -/
lemma kfGain_eq_mul_kalmanGain :
    S.kfGain Sg = S.A * kalmanGain S.C S.Rcov Sg := by
  unfold kfGain kalmanGain innovS
  simp only [Matrix.mul_assoc]

/-- The filter-error transition is the error map `A(I − K(Σ)C)`. -/
lemma errF_eq_errMap : S.errF Sg = errMap S.C S.Rcov S.A Sg := by
  unfold errF errMap
  rw [kfGain_eq_mul_kalmanGain, Matrix.mul_sub, Matrix.mul_one,
    Matrix.mul_assoc]

variable {Sg}

section PSD

/-- The innovation covariance is invertible (left inverse). -/
lemma innovS_inv_mul (hSg : Sg.PosSemidef) :
    (S.innovS Sg)⁻¹ * S.innovS Sg = 1 :=
  innovCov_inv_mul S.Rcov_posDef hSg

/-- The measurement update is symmetric: `MΣ = (MΣ)ᵀ`. -/
lemma measM_mul_isHermitian (hSg : Sg.PosSemidef) :
    (S.measM Sg * Sg).IsHermitian := by
  rw [measM_mul_eq_measUpdate]
  exact measUpdate_isHermitian S.Rcov_posDef hSg

/-- The measurement update stays PSD: `MΣ = Σ − ΣCᵀS⁻¹CΣ ≥ 0`. -/
lemma measM_mul_posSemidef (hSg : Sg.PosSemidef) :
    (S.measM Sg * Sg).PosSemidef := by
  rw [measM_mul_eq_measUpdate]
  exact measUpdate_posSemidef S.Rcov_posDef hSg

/-- The covariance step preserves positive semidefiniteness. -/
lemma dreStep_posSemidef (hSg : Sg.PosSemidef) :
    (S.dreStep Sg).PosSemidef := by
  have hGQGt : (S.G * S.Qcov * S.Gᵀ).PosSemidef := by
    have h := S.Qcov_posDef.posSemidef.mul_mul_conjTranspose_same S.G
    rwa [show S.Gᴴ = S.Gᵀ from conjTranspose_eq_transpose_of_trivial _] at h
  exact riccatiStep_posSemidef S.Rcov_posDef hGQGt hSg

/-- `MΣ` is the image parameterization of `Σ`, vector form:
`MΣ(I + CᵀR⁻¹CΣ)u = Σu`. -/
lemma measM_mul_key_vec (hSg : Sg.PosSemidef) (u : Fin n → ℝ) :
    (S.measM Sg * Sg) *ᵥ ((1 + S.Cᵀ * S.Ri * (S.C * Sg)) *ᵥ u)
      = Sg *ᵥ u := by
  have hRcov_inv : S.Rcov⁻¹ = S.Ri :=
    Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
      S.hRi.isUnit)
  have hkey := measUpdate_mul_one_add (C := S.C) S.Rcov_posDef hSg
  rw [hRcov_inv] at hkey
  rw [Matrix.mulVec_mulVec, measM_mul_eq_measUpdate, hkey]

/-- **The support-aware measurement square** (image-parameterized): with
`ξ = e + Σz` and
`u = z + CᵀS⁻¹Ce`, prior-plus-output energy at `ξ` splits into the
innovation cost at the center and the post-measurement energy of `u`. -/
theorem meas_square (hSg : Sg.PosSemidef) (z e : Fin n → ℝ) :
    quadForm Sg z + quadForm S.Ri (S.C *ᵥ e + S.C *ᵥ (Sg *ᵥ z))
      = quadForm (S.innovS Sg)⁻¹ (S.C *ᵥ e)
        + (quadForm Sg
            (z + S.Cᵀ *ᵥ ((S.innovS Sg)⁻¹ *ᵥ (S.C *ᵥ e)))
          + quadForm S.Ri (S.C *ᵥ (Sg *ᵥ
              (z + S.Cᵀ *ᵥ ((S.innovS Sg)⁻¹ *ᵥ (S.C *ᵥ e)))))) := by
  have C_mul_Sig_mul_Ct : S.C * Sg * S.Cᵀ = S.innovS Sg - S.Rcov := by
    unfold innovS innovCov
    abel
  have hSgt : Sgᵀ = Sg := (Matrix.isHermitian_iff_isSymm.mp hSg.1).eq
  have hS_mul_inv : S.innovS Sg * (S.innovS Sg)⁻¹ = 1 :=
    innovCov_mul_inv S.Rcov_posDef hSg
  set c : Fin p → ℝ := S.C *ᵥ e
  set sv : Fin p → ℝ := (S.innovS Sg)⁻¹ *ᵥ c with hsv
  set g : Fin n → ℝ := S.Cᵀ *ᵥ sv with hg
  set P : Fin p → ℝ := S.C *ᵥ (Sg *ᵥ z) with hP
  -- `CΣg = c − R·s`
  have hCSg_eq : S.C *ᵥ (Sg *ᵥ g) = c - S.Rcov *ᵥ sv := by
    rw [hg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      C_mul_Sig_mul_Ct, Matrix.sub_mulVec, hsv,
      Matrix.mulVec_mulVec, hS_mul_inv, Matrix.one_mulVec]
  -- `g'Σg = s⬝c − s'Rs`
  have hquad_Sg_g : quadForm Sg g = sv ⬝ᵥ c - quadForm S.Rcov sv := by
    unfold quadForm
    have hg_Sig_g_via_sv : g ⬝ᵥ (Sg *ᵥ g) = sv ⬝ᵥ (S.C *ᵥ (Sg *ᵥ g)) := by
      rw [hg]
      rw [mulVec_dotProduct_eq, Matrix.transpose_transpose]
    rw [hg_Sig_g_via_sv, hCSg_eq, dotProduct_sub]
  -- innovation cost
  have hinnov_cost : quadForm (S.innovS Sg)⁻¹ c = c ⬝ᵥ sv := rfl
  -- cross term `z·Σg = P·s`
  have hcross_zSg_g : z ⬝ᵥ (Sg *ᵥ g) = P ⬝ᵥ sv := by
    rw [hg, dotProduct_mulVec_eq, hSgt, dotProduct_mulVec_eq,
      Matrix.transpose_transpose, hP]
  -- stage: expand the updated prior energy `quadForm Σ (z + g)`
  have hu : Sg *ᵥ (z + g) = Sg *ᵥ z + Sg *ᵥ g := Matrix.mulVec_add _ _ _
  have hexp_prior : quadForm Sg (z + g)
      = quadForm Sg z + 2 * (P ⬝ᵥ sv) + (sv ⬝ᵥ c - quadForm S.Rcov sv) := by
    rw [IsHermitian.quadForm_add hSg.1, hcross_zSg_g, hquad_Sg_g]
  -- stage: expand the updated measurement energy `quadForm R⁻¹ (C·Σ·(z + g))`
  have hCu : S.C *ᵥ (Sg *ᵥ (z + g)) = P + (c - S.Rcov *ᵥ sv) := by
    rw [hu, Matrix.mulVec_add, hCSg_eq, hP]
  have hexp_meas : quadForm S.Ri (S.C *ᵥ (Sg *ᵥ (z + g)))
      = quadForm S.Ri (P + c) - 2 * ((P + c) ⬝ᵥ sv)
        + quadForm S.Rcov sv := by
    rw [hCu]
    have hshift : P + (c - S.Rcov *ᵥ sv)
        = (P + c) + (-1 : ℝ) • (S.Rcov *ᵥ sv) := by module
    rw [hshift, IsHermitian.quadForm_add S.hRi.1, quadForm_smul_right]
    have hcross : (P + c) ⬝ᵥ (S.Ri *ᵥ ((-1 : ℝ) • (S.Rcov *ᵥ sv)))
        = -((P + c) ⬝ᵥ sv) := by
      rw [Matrix.mulVec_smul, dotProduct_smul]
      have hRi_Rcov_sv : S.Ri *ᵥ (S.Rcov *ᵥ sv) = sv := by
        rw [Matrix.mulVec_mulVec, S.Ri_mul_Rcov, Matrix.one_mulVec]
      rw [hRi_Rcov_sv]
      simp
    have hquad_Ri_Rcov_sv : quadForm S.Ri (S.Rcov *ᵥ sv) = quadForm S.Rcov sv := by
      rw [quadForm_mulVec]
      congr 1
      rw [show S.Rcovᵀ = S.Rcov from (Matrix.isHermitian_iff_isSymm.mp S.Rcov_posDef.1).eq,
        Matrix.mul_assoc, S.Ri_mul_Rcov, Matrix.mul_one]
    rw [hcross, hquad_Ri_Rcov_sv]
    ring
  -- stage: assemble the split
  have hLHS_comm : quadForm S.Ri (c + P) = quadForm S.Ri (P + c) := by
    rw [add_comm]
  rw [hinnov_cost, hexp_prior, hexp_meas, hLHS_comm]
  have hfinal : (P + c) ⬝ᵥ sv = P ⬝ᵥ sv + c ⬝ᵥ sv := add_dotProduct _ _ _
  have hcs : c ⬝ᵥ sv = sv ⬝ᵥ c := dotProduct_comm _ _
  rw [hP] at hfinal ⊢
  linarith [hfinal, hcs]

end PSD

/-! ### The covariance iterates and the filter-error transition -/

/-- The iterates of the Riccati difference equation from `Σ₀`: the filter Riccati iterates
at the system's data, seeded at the prior covariance. -/
noncomputable def dre : ℕ → Matrix (Fin n) (Fin n) ℝ :=
  riccatiIter S.C S.Rcov S.A (S.G * S.Qcov * S.Gᵀ) S.Sig0

/-- One more DRE iterate is one more covariance step. -/
lemma dre_succ (k : ℕ) : S.dre (k + 1) = S.dreStep (S.dre k) := rfl

/-- The covariance iterates are well defined (`Σ(k) ≥ 0`). -/
lemma dre_posSemidef : ∀ k, (S.dre k).PosSemidef
  | 0 => S.hSig0
  | k + 1 => S.dreStep_posSemidef (dre_posSemidef k)

/-- A **strong solution** of the problem's filter Riccati equation: `Σ∞ ⪰ 0`
is a fixed point of the covariance step and its error map
`F∞ = A (I − Σ∞Cᵀ(CΣ∞Cᵀ + R)⁻¹C)` has spectral radius at most one. -/
abbrev IsStrongSolution (Sinf : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsStrongRiccatiSolution S.C S.Rcov S.A (S.G * S.Qcov * S.Gᵀ) Sinf

/-- The covariance iterates in new state coordinates are congruent to the old
ones: `Σ̃(k) = T Σ(k) Tᵀ` (`GeneralSystem.conj`). -/
theorem dre_conj {T Tinv : Matrix (Fin n) (Fin n) ℝ} (hT : Tinv * T = 1) (k : ℕ) :
    (S.conj T Tinv).dre k = T * S.dre k * Tᵀ := by
  have hQw : T * S.G * S.Qcov * (T * S.G)ᵀ = T * (S.G * S.Qcov * S.Gᵀ) * Tᵀ := by
    rw [transpose_mul]
    simp only [Matrix.mul_assoc]
  unfold dre
  simp only [conj_A, conj_G, conj_C, conj_Sig0, Qcov, Rcov, conj_Qi, conj_Ri]
  rw [show T * S.G * S.Qi⁻¹ * (T * S.G)ᵀ = T * (S.G * S.Qi⁻¹ * S.Gᵀ) * Tᵀ from hQw]
  exact riccatiIter_conj hT _ _ _ k

/-- The covariance iterates from another prior. -/
theorem dre_withPrior (Sig0' : Matrix (Fin n) (Fin n) ℝ) (hSig0' : Sig0'.PosSemidef) (k : ℕ) :
    (S.withPrior Sig0' hSig0').dre k = riccatiIter S.C S.Rcov S.A (S.G * S.Qcov * S.Gᵀ) Sig0' k :=
  rfl

/-- The filter-error transition products `M(k)`:

`M(k) = (A − L(k−1)C)···(A − L(0)C)`. -/
noncomputable def kfErrTrans : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => 1
  | k + 1 => S.errF (S.dre k) * kfErrTrans k

/-- The empty transition product is the identity. -/
@[simp]
lemma kfErrTrans_zero : S.kfErrTrans 0 = 1 := rfl

/-- The transition product gains the newest filter-error factor on the left. -/
lemma kfErrTrans_succ (k : ℕ) :
    S.kfErrTrans (k + 1) = S.errF (S.dre k) * S.kfErrTrans k := rfl

/-- The filter-error transition products are the library's error-map
products along the DRE run. -/
lemma kfErrTrans_eq_errProd (k : ℕ) :
    S.kfErrTrans k = errProd S.C S.Rcov S.A (S.G * S.Qcov * S.Gᵀ) S.Sig0 k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [kfErrTrans_succ, errF_eq_errMap, ih]; rfl

end GeneralSystem

end Estimation
