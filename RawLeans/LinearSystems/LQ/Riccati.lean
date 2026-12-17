/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/
import RawLeans.LinearSystems.LQ.Windows
import RawLeans.LinearSystems.LQ.FeedbackCost
import RawLeans.LinearSystems.Detectability
import RawLeans.LinearSystems.Stabilization
import RawLeans.Matrix.Loewner
import RawLeans.LinearSystems.Stability.TimeVarying
import Mathlib.Topology.Instances.Matrix
/-!
# Convergence of the Riccati value iteration

The classical convergence theory of the discrete-time infinite-horizon LQ
problem. The value iterates `P_T = S.ric T` are Löwner-monotone; under a
uniform quadratic bound they converge (the matrix monotone convergence
theorem, `Matrix.exists_tendsto_of_loewner_monotone`) to a positive
semidefinite fixed point of the Riccati step, whose closed loop is Schur
whenever the state penalty is detectable (an eigenvector argument on the
Joseph form). Stabilizability supplies the uniform bound: the value iterates
are dominated by the cost of any Schur-stabilizing feedback.

Main results:

* `LQSystem.exists_quadForm_ric_le_of_stabilizable`: the uniform value bound;
* `LQSystem.exists_tendsto_ric_of_bounded`: monotone bounded convergence;
* `LQSystem.step_eq_of_tendsto_ric`, `LQSystem.tendsto_gainK_ric`: the limit
  is a fixed point and the gains converge;
* `LQSystem.isSchurStable_acl_of_step_eq`: the closed loop at a detectable
  PSD fixed point is Schur;
* `LQSystem.exists_tendsto_ric`: under stabilizability and detectability the
  value iteration converges to a PSD fixed point with Schur closed loop, and
  the gains converge with it.
-/

namespace LinearSystems

open Matrix Filter Topology

namespace LQSystem

/-! ### Stabilizability and detectability of an LQ problem -/

section Hypotheses

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (S : LQSystem ι κ)

/-- Stabilizability of the LQ dynamics `(A, B)`. -/
abbrev IsStabilizable : Prop :=
  LinearSystems.IsStabilizable (complexify S.A) (complexify S.B)

/-- The LQ problem with `A = 0`, `B = 0` is stabilizable: its only mode is stable. -/
example : IsStabilizable (⟨0, 0, 0, 1, .zero, .one⟩ : LQSystem (Fin 1) (Fin 1)) := by
  intro μ v hμ hAv _
  rw [complexify_zero, transpose_zero, zero_mulVec, eq_comm, smul_eq_zero] at hAv
  exact hAv.resolve_left (by rintro rfl; norm_num at hμ)

/-- Detectability of the LQ state penalty: no unstable mode of `A` is
invisible to `Qs`. For `Qs = CᵀRC` with `R ≻ 0` this is detectability of
`(A, C)`. -/
abbrev IsDetectable : Prop :=
  LinearSystems.IsDetectable (complexify S.A) (complexify S.Qs)

/-- The LQ problem with `A = 0`, `Qs = 0` is detectable: its only mode is stable. -/
example : IsDetectable (⟨0, 0, 0, 1, .zero, .one⟩ : LQSystem (Fin 1) (Fin 1)) := by
  intro μ v hμ hAv _
  rw [complexify_zero, zero_mulVec, eq_comm, smul_eq_zero] at hAv
  exact hAv.resolve_left (by rintro rfl; norm_num at hμ)

end Hypotheses

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (S : LQSystem ι κ)

omit [DecidableEq ι] in
/-- **Monotone bounded convergence of the value iterates**: the iterates are
Löwner-nondecreasing, so a uniform quadratic bound makes them converge to a
PSD limit. -/
theorem exists_tendsto_ric_of_bounded {c : ℝ}
    (hb : ∀ (T : ℕ) (x : ι → ℝ), quadForm (S.ric T) x ≤ c * ‖x‖ ^ 2) :
    ∃ P : Matrix ι ι ℝ, P.PosSemidef ∧ Tendsto S.ric atTop (𝓝 P) := by
  classical
  have hmono : ∀ T, (S.ric (T + 1) - S.ric T).PosSemidef := fun T =>
    posSemidef_sub_of_quadForm_le (S.ric_isHermitian T) (S.ric_isHermitian (T + 1))
      (S.quadForm_ric_mono · T)
  obtain ⟨P, hP, -, htend⟩ :=
    Matrix.exists_tendsto_of_loewner_monotone S.ric_posSemidef hmono hb
  exact ⟨P, hP, htend⟩

/-! ### The limit is a fixed point (continuity of the Riccati step) -/

omit [DecidableEq ι] in
/-- Continuity of the curvature inverse `(S.gainΓ ·)⁻¹` at any PSD
point: the curvature is positive definite there, hence invertible. -/
private lemma continuousAt_gainΓ_inv {P : Matrix ι ι ℝ}
    (hP : P.PosSemidef) :
    ContinuousAt (fun Q : Matrix ι ι ℝ => (S.gainΓ Q)⁻¹) P := by
  classical
  have hdet : (S.gainΓ P).det ≠ 0 := (S.gainΓ_posDef hP).det_pos.ne'
  have hΓcont : Continuous fun Q : Matrix ι ι ℝ =>
      S.gainΓ Q := by
    unfold gainΓ
    exact continuous_const.add ((continuous_const.matrix_mul
      continuous_id).matrix_mul continuous_const)
  refine ContinuousAt.comp ?_ hΓcont.continuousAt
  refine continuousAt_matrix_inv _ ?_
  have hinverse_eq : (Ring.inverse : ℝ → ℝ) = Inv.inv := by
    funext x
    exact Ring.inverse_eq_inv x
  rw [hinverse_eq]
  exact continuousAt_inv₀ hdet

omit [DecidableEq ι] in
/-- The Riccati step is continuous wherever the curvature is
invertible — in particular at any PSD point. -/
private theorem continuousAt_step {P : Matrix ι ι ℝ}
    (hP : P.PosSemidef) : ContinuousAt S.step P := by
  have hinv := S.continuousAt_gainΓ_inv hP
  -- assemble `step` from continuous pieces and the inverse
  have hcorrection_continuous : ContinuousAt (fun Q : Matrix ι ι ℝ =>
      S.Aᵀ * Q * S.B * (S.gainΓ Q)⁻¹ * S.Bᵀ * Q * S.A) P := by
    have hL : Continuous fun Q : Matrix ι ι ℝ =>
        S.Aᵀ * Q * S.B :=
      (continuous_const.matrix_mul continuous_id).matrix_mul
        continuous_const
    have hR : Continuous fun Q : Matrix ι ι ℝ =>
        S.Bᵀ * Q * S.A :=
      (continuous_const.matrix_mul continuous_id).matrix_mul
        continuous_const
    have hmul2 : ContinuousAt (fun Q : Matrix ι ι ℝ =>
        S.Aᵀ * Q * S.B * (S.gainΓ Q)⁻¹) P := by
      have hpair : ContinuousAt (fun Q : Matrix ι ι ℝ =>
          (S.Aᵀ * Q * S.B, (S.gainΓ Q)⁻¹)) P :=
        hL.continuousAt.prodMk hinv
      have hbil : Continuous fun p :
          Matrix ι κ ℝ × Matrix κ κ ℝ =>
            p.1 * p.2 :=
        continuous_fst.matrix_mul continuous_snd
      exact hbil.continuousAt.comp hpair
    have hpair2 : ContinuousAt (fun Q : Matrix ι ι ℝ =>
        (S.Aᵀ * Q * S.B * (S.gainΓ Q)⁻¹, S.Bᵀ * Q * S.A)) P :=
      hmul2.prodMk hR.continuousAt
    have hbil2 : Continuous fun p :
        Matrix ι κ ℝ × Matrix κ ι ℝ =>
          p.1 * p.2 :=
      continuous_fst.matrix_mul continuous_snd
    have hproduct_continuous := hbil2.continuousAt.comp hpair2
    have heq : (fun Q : Matrix ι ι ℝ =>
        S.Aᵀ * Q * S.B * (S.gainΓ Q)⁻¹ * S.Bᵀ * Q * S.A)
        = fun Q =>
          S.Aᵀ * Q * S.B * (S.gainΓ Q)⁻¹ * (S.Bᵀ * Q * S.A) := by
      funext Q
      simp only [Matrix.mul_assoc]
    rw [heq]
    exact hproduct_continuous
  have hlinear_part_continuous : ContinuousAt (fun Q : Matrix ι ι ℝ =>
      S.Qs + S.Aᵀ * Q * S.A) P :=
    (continuous_const.add ((continuous_const.matrix_mul
      continuous_id).matrix_mul continuous_const)).continuousAt
  exact hlinear_part_continuous.sub hcorrection_continuous

omit [DecidableEq ι] in
/-- The limit of the value iterates is a Riccati fixed point. -/
theorem step_eq_of_tendsto_ric {P : Matrix ι ι ℝ}
    (hP : P.PosSemidef)
    (htend : Tendsto (fun T => S.ric T) atTop (nhds P)) :
    S.step P = P := by
  have hstep_tendsto : Tendsto (fun T => S.step (S.ric T)) atTop
      (nhds (S.step P)) := (S.continuousAt_step hP).tendsto.comp htend
  have htail_tendsto : Tendsto (fun T => S.ric (T + 1)) atTop (nhds P) :=
    htend.comp (tendsto_add_atTop_nat 1)
  have hstep_eq_tail : (fun T => S.step (S.ric T)) = fun T => S.ric (T + 1) := rfl
  rw [hstep_eq_tail] at hstep_tendsto
  exact tendsto_nhds_unique hstep_tendsto htail_tendsto

omit [DecidableEq ι] in
/-- The gains converge along with the iterates. -/
theorem tendsto_gainK_ric {P : Matrix ι ι ℝ}
    (hP : P.PosSemidef)
    (htend : Tendsto (fun T => S.ric T) atTop (nhds P)) :
    Tendsto (fun T => S.gainK (S.ric T)) atTop
      (nhds (S.gainK P)) := by
  have hinv := S.continuousAt_gainΓ_inv hP
  have hR : Continuous fun Q : Matrix ι ι ℝ =>
      S.Bᵀ * Q * S.A :=
    (continuous_const.matrix_mul continuous_id).matrix_mul
      continuous_const
  have hpair : ContinuousAt (fun Q : Matrix ι ι ℝ =>
      ((S.gainΓ Q)⁻¹, S.Bᵀ * Q * S.A)) P := hinv.prodMk hR.continuousAt
  have hbil : Continuous fun p :
      Matrix κ κ ℝ × Matrix κ ι ℝ =>
        p.1 * p.2 :=
    continuous_fst.matrix_mul continuous_snd
  have hproduct_tendsto := (hbil.continuousAt.comp hpair).tendsto.comp htend
  have heq : (fun T => S.gainK (S.ric T))
      = fun T => (S.gainΓ (S.ric T))⁻¹ * (S.Bᵀ * S.ric T * S.A) := by
    funext T
    unfold gainK
    simp only [Matrix.mul_assoc]
  have hlimit_gain : S.gainK P = (S.gainΓ P)⁻¹ * (S.Bᵀ * P * S.A) := by
    unfold gainK
    simp only [Matrix.mul_assoc]
  rw [heq, hlimit_gain]
  exact hproduct_tendsto

/-! ### The closed loop at a fixed point is Schur (detectability) -/

/-- **The closed loop at a detectable fixed point is Schur**: an
eigenvector with `‖μ‖ ≥ 1` would make the Joseph decrement vanish,
exposing an undetectable unstable mode. -/
theorem isSchurStable_acl_of_step_eq {P : Matrix ι ι ℝ}
    (hP : P.PosSemidef) (hfix : S.step P = P) (hdet : S.IsDetectable) :
    IsSchurStable (S.Acl P) := by
  intro μ hμ
  by_contra hge
  push Not at hge
  -- extract an eigenvector
  have hspec : μ ∈ spectrum ℂ (Matrix.toLin' (complexify (S.Acl P))) := by
    rw [Matrix.spectrum_toLin']
    exact hμ
  obtain ⟨v, hv⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr
    hspec).exists_hasEigenvector
  have hAv : complexify (S.Acl P) *ᵥ v = μ • v := by
    have heigenvector := hv.apply_eq_smul
    rwa [Matrix.toLin'_apply] at heigenvector
  set vr : ι → ℝ := fun i => (v i).re
  set vi : ι → ℝ := fun i => (v i).im
  -- the Joseph identity evaluated on the eigenvector
  have hjoseph := S.step_eq_joseph hP
  rw [hfix] at hjoseph
  -- real quadratic forms of the real and imaginary parts
  have hAclr : ∀ x : ι → ℝ,
      quadForm P (S.Acl P *ᵥ x) = quadForm ((S.Acl P)ᵀ * P * S.Acl P) x :=
    fun x => quadForm_mulVec _ _ _
  have hqf : ∀ x : ι → ℝ, quadForm P x
      = quadForm P (S.Acl P *ᵥ x) + quadForm S.Qs x
        + quadForm ((S.gainK P)ᵀ * S.Ru * S.gainK P) x := by
    intro x
    conv_lhs => rw [hjoseph]
    rw [quadForm_add_left, quadForm_add_left, hAclr]
  -- the eigen-relation moves the closed loop across the real parts
  have hre : S.Acl P *ᵥ vr = fun i => (μ • v : ι → ℂ) i |>.re := by
    funext i
    rw [← hAv]
    exact (complexify_mulVec_re _ v i).symm
  have him : S.Acl P *ᵥ vi = fun i => (μ • v : ι → ℂ) i |>.im := by
    funext i
    rw [← hAv]
    exact (complexify_mulVec_im _ v i).symm
  -- `‖μ‖ ≥ 1` forces the quadratic decrement to vanish
  have hgrow : quadForm P (S.Acl P *ᵥ vr) + quadForm P (S.Acl P *ᵥ vi)
      = ‖μ‖ ^ 2 * (quadForm P vr + quadForm P vi) := by
    have hbase_energy : (star v ⬝ᵥ (complexify P *ᵥ v)).re
        = quadForm P vr + quadForm P vi :=
      re_star_dotProduct_complexify_mulVec P v
    have hscaled_energy : (star (μ • v) ⬝ᵥ (complexify P *ᵥ (μ • v))).re
        = quadForm P (fun i => ((μ • v : ι → ℂ) i).re)
          + quadForm P (fun i => ((μ • v : ι → ℂ) i).im) :=
      re_star_dotProduct_complexify_mulVec P (μ • v)
    have hscaling_identity : star (μ • v) ⬝ᵥ (complexify P *ᵥ (μ • v))
        = (star μ * μ) • (star v ⬝ᵥ (complexify P *ᵥ v)) := by
      rw [Matrix.mulVec_smul, star_smul, smul_dotProduct,
        dotProduct_smul, smul_smul]
    have hnorm_scalar : (star μ * μ : ℂ) = ((‖μ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
    have hreal_scaling : (star (μ • v) ⬝ᵥ (complexify P *ᵥ (μ • v))).re
        = ‖μ‖ ^ 2 * (star v ⬝ᵥ (complexify P *ᵥ v)).re := by
      rw [hscaling_identity, hnorm_scalar]
      exact Complex.re_ofReal_mul _ _
    rw [hscaled_energy, hbase_energy] at hreal_scaling
    rw [hre, him]
    exact hreal_scaling
  -- sum the Joseph identities on `vr` and `vi`
  have hqvr := hqf vr
  have hqvi := hqf vi
  have hpnn : 0 ≤ quadForm P vr + quadForm P vi :=
    add_nonneg (hP.quadForm_nonneg _) (hP.quadForm_nonneg _)
  have hqnn : 0 ≤ quadForm S.Qs vr + quadForm S.Qs vi :=
    add_nonneg (S.hQs.quadForm_nonneg _) (S.hQs.quadForm_nonneg _)
  have hkr : ∀ x : ι → ℝ,
      quadForm ((S.gainK P)ᵀ * S.Ru * S.gainK P) x
        = quadForm S.Ru (S.gainK P *ᵥ x) :=
    fun x => (quadForm_mulVec _ _ _).symm
  have hrnn : 0 ≤ quadForm S.Ru (S.gainK P *ᵥ vr)
      + quadForm S.Ru (S.gainK P *ᵥ vi) :=
    add_nonneg (S.hRu.posSemidef.quadForm_nonneg _)
      (S.hRu.posSemidef.quadForm_nonneg _)
  have hμ2 : 1 ≤ ‖μ‖ ^ 2 := one_le_pow₀ hge
  have hzero : quadForm S.Qs vr + quadForm S.Qs vi = 0
      ∧ quadForm S.Ru (S.gainK P *ᵥ vr)
        + quadForm S.Ru (S.gainK P *ᵥ vi) = 0 := by
    rw [hkr] at hqvr hqvi
    constructor <;> nlinarith [hgrow, hqvr, hqvi]
  -- kernel extraction: the mode is invisible and uncontrolled
  have hQsvr : S.Qs *ᵥ vr = 0 :=
    (S.hQs.dotProduct_mulVec_zero_iff vr).mp (show quadForm S.Qs vr = 0 by
      have hvr_nonneg := S.hQs.quadForm_nonneg vr
      have hvi_nonneg := S.hQs.quadForm_nonneg vi
      linarith [hzero.1])
  have hQsvi : S.Qs *ᵥ vi = 0 :=
    (S.hQs.dotProduct_mulVec_zero_iff vi).mp (show quadForm S.Qs vi = 0 by
      have hvr_nonneg := S.hQs.quadForm_nonneg vr
      have hvi_nonneg := S.hQs.quadForm_nonneg vi
      linarith [hzero.1])
  have hKvr : S.gainK P *ᵥ vr = 0 := by
    by_contra hne
    have hvr_pos := S.hRu.quadForm_pos hne
    have hvi_nonneg := S.hRu.posSemidef.quadForm_nonneg (S.gainK P *ᵥ vi)
    linarith [hzero.2]
  have hKvi : S.gainK P *ᵥ vi = 0 := by
    by_contra hne
    have hvi_pos := S.hRu.quadForm_pos hne
    have hvr_nonneg := S.hRu.posSemidef.quadForm_nonneg (S.gainK P *ᵥ vr)
    linarith [hzero.2]
  -- assemble the complex kernel facts
  have hQsv : complexify S.Qs *ᵥ v = 0 := by
    funext i
    refine Complex.ext ?_ ?_
    · rw [complexify_mulVec_re]
      have hreal_part : (fun j => (v j).re) = vr := rfl
      rw [hreal_part, hQsvr]
      rfl
    · rw [complexify_mulVec_im]
      have himag_part : (fun j => (v j).im) = vi := rfl
      rw [himag_part, hQsvi]
      rfl
  have hKv : complexify (S.gainK P) *ᵥ v = 0 := by
    funext i
    refine Complex.ext ?_ ?_
    · rw [complexify_mulVec_re]
      have hreal_part : (fun j => (v j).re) = vr := rfl
      rw [hreal_part, hKvr]
      rfl
    · rw [complexify_mulVec_im]
      have himag_part : (fun j => (v j).im) = vi := rfl
      rw [himag_part, hKvi]
      rfl
  -- the mode is an eigenvector of the open loop
  have hAv' : complexify S.A *ᵥ v = μ • v := by
    have hopen_loop : S.A = S.Acl P + S.B * S.gainK P := by
      unfold Acl
      abel
    rw [hopen_loop, complexify_add, Matrix.add_mulVec, hAv, complexify_mul,
      ← Matrix.mulVec_mulVec, hKv, Matrix.mulVec_zero, add_zero]
  exact hv.2 (hdet μ v hge hAv' hQsv)

omit [DecidableEq ι] in
/-- **The uniform value bound**: under stabilizability the Riccati value
iterates are uniformly quadratically bounded. A Schur-stabilizing feedback
`K` exists; its closed loop decays geometrically, so its rollout cost is
bounded by `c‖x‖²` uniformly in the horizon, and the optimal cost `x'P_T x`
is at most that rollout cost. -/
theorem exists_quadForm_ric_le_of_stabilizable (hstab : S.IsStabilizable) :
    ∃ c : ℝ, 0 < c ∧ ∀ (T : ℕ) (x : ι → ℝ),
      quadForm (S.ric T) x ≤ c * ‖x‖ ^ 2 := by
  classical
  obtain ⟨K, hK⟩ := exists_isSchurStable_add_mul S.A S.B hstab
  obtain ⟨c, ρ, hc, hρ0, hρ1, hpow⟩ := hK.exists_norm_pow_le
  obtain ⟨cb, hcb, hbound⟩ := S.exists_cost_feedback_bound K hc hρ0 hρ1 hpow
  exact ⟨cb, hcb, fun T x => (S.quadForm_ric_le_cost x _ T).trans (hbound x T)⟩

/-- **Convergence of the Riccati value iteration** (discrete-time
infinite-horizon LQR): under stabilizability and detectability the value
iterates converge to a positive semidefinite fixed point of the Riccati step
with Schur closed loop, and the gains converge along with them. -/
theorem exists_tendsto_ric (hstab : S.IsStabilizable) (hdet : S.IsDetectable) :
    ∃ P : Matrix ι ι ℝ, P.PosSemidef ∧ S.step P = P ∧
      IsSchurStable (S.Acl P) ∧
      Tendsto (fun T => S.ric T) atTop (𝓝 P) ∧
      Tendsto (fun T => S.gainK (S.ric T)) atTop (𝓝 (S.gainK P)) := by
  -- uniform bound from stabilizability
  obtain ⟨_, _, hbounded⟩ := S.exists_quadForm_ric_le_of_stabilizable hstab
  -- monotone bounded convergence
  obtain ⟨P, hPpsd, htend⟩ := S.exists_tendsto_ric_of_bounded hbounded
  -- fixed point by continuity of the Riccati step
  have hfix := S.step_eq_of_tendsto_ric hPpsd htend
  -- Schur closed loop (Joseph eigenvector argument) and gain convergence
  exact ⟨P, hPpsd, hfix, S.isSchurStable_acl_of_step_eq hPpsd hfix hdet, htend,
    S.tendsto_gainK_ric hPpsd htend⟩

/-- The optimal trajectory is the reverse product of the closed-loop
factors `A − BK(P_{T−1−j})`. -/
lemma optTraj_eq_revProd (x : ι → ℝ) (T : ℕ) :
    ∀ k, k ≤ T →
      S.optTraj x T k = revProd (fun r => S.Acl (S.ric r)) (T - k) k *ᵥ x
  | 0, _ => by simp [LQSystem.optTraj]
  | k + 1, hk => by
    change S.Acl (S.ric (T - 1 - k)) *ᵥ S.optTraj x T k = _
    rw [optTraj_eq_revProd x T k (by omega), Matrix.mulVec_mulVec]
    congr 1
    have h1 : T - (k + 1) = T - 1 - k := by omega
    have h2 : T - 1 - k + 1 = T - k := by omega
    rw [revProd_succ, h1, h2]

end LQSystem

end LinearSystems
