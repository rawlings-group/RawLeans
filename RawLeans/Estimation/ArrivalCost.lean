import RawLeans.Estimation.Stability

/-!
# The arrival-cost recursion and the Kalman filter

The support-constrained arrival cost of the full-information problem: at
every horizon the terminally constrained problem is feasible exactly on
an affine set centered at the Kalman-filter error iterate `M(T)a`, with
the covariance of the Riccati difference equation, and its value is the
accumulated innovation cost plus the covariance-weighted displacement
(`isLeast_arrivalCosts`). Everything is image-parameterized, with no pseudoinverses.

The corollaries identify the full-information estimator with the
time-varying Kalman filter:

* `value_eq_arrivalValue`: the optimal value is the accumulated innovation cost;
* `optTerm_eq_kfErrTrans_mulVec`: the optimal terminal error is the filter error `M(T)a`;
* `isGASkf_iff_isGAS`: GAS of the filter is GAS of the optimal estimator.
-/

namespace Estimation

open Matrix LinearSystems

namespace GeneralSystem

variable {n m p : ℕ} (S : GeneralSystem n m p)

/-! ### The arrival objects -/

/-- Costs of feasible decisions steering the error to `ξ` at `T`. -/
def arrivalCosts (a : Fin n → ℝ) (T : ℕ) (ξ : Fin n → ℝ) : Set ℝ :=
  {c | ∃ e₀ ω, S.Feasible a e₀ ∧ S.errLQ.traj e₀ ω T = ξ
    ∧ c = S.cost a e₀ ω T}

/-- The arrival center: the Kalman-filter error iterate. -/
noncomputable def arrivalCenter (a : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => a
  | T + 1 => S.errF (S.dre T) *ᵥ arrivalCenter a T

/-- The accumulated innovation cost `½ Σ_{k<T} ‖C·center(k)‖²_{S(k)⁻¹}`. -/
noncomputable def arrivalValue (a : Fin n → ℝ) : ℕ → ℝ
  | 0 => 0
  | T + 1 => arrivalValue a T
      + (1 / 2) * quadForm (S.innovS (S.dre T))⁻¹ (S.C *ᵥ S.arrivalCenter a T)

/-- The arrival-cost center starts at the prior mismatch `a`. -/
@[simp] lemma arrivalCenter_zero (a : Fin n → ℝ) : S.arrivalCenter a 0 = a := rfl

private lemma arrivalCenter_succ (a : Fin n → ℝ) (T : ℕ) :
    S.arrivalCenter a (T + 1) = S.errF (S.dre T) *ᵥ S.arrivalCenter a T := rfl

/-- The arrival-cost constant is zero at time `0`. -/
@[simp] lemma arrivalValue_zero (a : Fin n → ℝ) : S.arrivalValue a 0 = 0 := rfl

private lemma arrivalValue_succ (a : Fin n → ℝ) (T : ℕ) :
    S.arrivalValue a (T + 1) = S.arrivalValue a T
      + (1 / 2) * quadForm (S.innovS (S.dre T))⁻¹ (S.C *ᵥ S.arrivalCenter a T) := rfl

section OneStep
variable {Sg : Matrix (Fin n) (Fin n) ℝ}

/-! ### The one-step pushforward -/

/-- The successor covariance splits the quadratic blockwise. -/
private lemma quadForm_dreStep (w : Fin n → ℝ) :
    quadForm (S.dreStep Sg) w
      = quadForm (S.measM Sg * Sg) (S.Aᵀ *ᵥ w)
        + quadForm S.Qcov (S.Gᵀ *ᵥ w) := by
  -- push each block-quadratic through its transport to the outer `w`
  have hmeas_conj : quadForm (S.measM Sg * Sg) (S.Aᵀ *ᵥ w)
      = quadForm (S.A * (S.measM Sg * Sg) * S.Aᵀ) w := by
    rw [quadForm_mulVec, Matrix.transpose_transpose]
  have hproc_conj : quadForm S.Qcov (S.Gᵀ *ᵥ w)
      = quadForm (S.G * S.Qcov * S.Gᵀ) w := by
    rw [quadForm_mulVec, Matrix.transpose_transpose]
  rw [hmeas_conj, hproc_conj, dreStep_eq]
  unfold quadForm
  rw [Matrix.add_mulVec, dotProduct_add]

/-- `Qi`-energy of a `Qcov`-image. -/
private lemma quadForm_Qi_Qcov (x : Fin m → ℝ) :
    quadForm S.Qi (S.Qcov *ᵥ x) = quadForm S.Qcov x := by
  rw [quadForm_mulVec]
  congr 1
  rw [show S.Qcovᵀ = S.Qcov from (Matrix.isHermitian_iff_isSymm.mp S.Qcov_posDef.1).eq,
    Matrix.mul_assoc, S.Qi_mul_Qcov, Matrix.mul_one]

/-- **Pushforward lower bound** (completion of squares with the
explicit multiplier): any decomposition of a successor displacement
costs at least its `Σ⁺`-energy. -/
private lemma pushforward_lower (hSg : Sg.PosSemidef) (v : Fin n → ℝ)
    (ω : Fin m → ℝ) (w : Fin n → ℝ)
    (hcon : S.A *ᵥ ((S.measM Sg * Sg) *ᵥ v) - S.G *ᵥ ω
      = S.dreStep Sg *ᵥ w) :
    quadForm (S.dreStep Sg) w
      ≤ quadForm (S.measM Sg * Sg) v + quadForm S.Qi ω := by
  have hMH := S.measM_mul_isHermitian hSg
  -- stage: expand the completed measurement square (v - Aᵀw)ᵀ MΣ (v - Aᵀw)
  have hmeas_completed : quadForm (S.measM Sg * Sg) (v - S.Aᵀ *ᵥ w)
      = quadForm (S.measM Sg * Sg) v
        - 2 * (v ⬝ᵥ ((S.measM Sg * Sg) *ᵥ (S.Aᵀ *ᵥ w)))
        + quadForm (S.measM Sg * Sg) (S.Aᵀ *ᵥ w) := by
    have hsub_as_smul : v - S.Aᵀ *ᵥ w = v + (-1 : ℝ) • (S.Aᵀ *ᵥ w) := by module
    rw [hsub_as_smul, IsHermitian.quadForm_add hMH, quadForm_smul_right]
    have hcross_sign : v ⬝ᵥ ((S.measM Sg * Sg) *ᵥ ((-1 : ℝ) • (S.Aᵀ *ᵥ w)))
        = -(v ⬝ᵥ ((S.measM Sg * Sg) *ᵥ (S.Aᵀ *ᵥ w))) := by
      rw [Matrix.mulVec_smul, dotProduct_smul]
      simp
    rw [hcross_sign]
    ring
  -- stage: expand the completed process square (ω + Qcov·Gᵀw)ᵀ Qi (...)
  have hproc_completed : quadForm S.Qi (ω + S.Qcov *ᵥ (S.Gᵀ *ᵥ w))
      = quadForm S.Qi ω + 2 * (ω ⬝ᵥ (S.Gᵀ *ᵥ w))
        + quadForm S.Qcov (S.Gᵀ *ᵥ w) := by
    rw [IsHermitian.quadForm_add S.hQi.1]
    have hQi_Qcov_reduce : ω ⬝ᵥ (S.Qi *ᵥ (S.Qcov *ᵥ (S.Gᵀ *ᵥ w)))
        = ω ⬝ᵥ (S.Gᵀ *ᵥ w) := by
      rw [Matrix.mulVec_mulVec, S.Qi_mul_Qcov, Matrix.one_mulVec]
    rw [hQi_Qcov_reduce, S.quadForm_Qi_Qcov]
  -- stage: transpose the two cross terms into pairings against `w`
  have hmeas_pairing : v ⬝ᵥ ((S.measM Sg * Sg) *ᵥ (S.Aᵀ *ᵥ w))
      = w ⬝ᵥ (S.A *ᵥ ((S.measM Sg * Sg) *ᵥ v)) := by
    rw [dotProduct_mulVec_eq, (Matrix.isHermitian_iff_isSymm.mp hMH).eq,
      dotProduct_mulVec_eq, Matrix.transpose_transpose,
      dotProduct_comm]
  have hproc_pairing : ω ⬝ᵥ (S.Gᵀ *ᵥ w) = w ⬝ᵥ (S.G *ᵥ ω) := by
    rw [dotProduct_mulVec_eq, Matrix.transpose_transpose,
      dotProduct_comm]
  -- stage: the completed squares are nonnegative
  have hmeas_sq_nonneg : 0 ≤ quadForm (S.measM Sg * Sg) (v - S.Aᵀ *ᵥ w) :=
    (S.measM_mul_posSemidef hSg).quadForm_nonneg _
  have hproc_sq_nonneg : 0 ≤ quadForm S.Qi (ω + S.Qcov *ᵥ (S.Gᵀ *ᵥ w)) :=
    S.hQi.posSemidef.quadForm_nonneg _
  -- stage: pair the constraint against `w` to recover the Σ⁺-energy
  have hconstraint_pair : w ⬝ᵥ (S.A *ᵥ ((S.measM Sg * Sg) *ᵥ v))
      - w ⬝ᵥ (S.G *ᵥ ω) = quadForm (S.dreStep Sg) w := by
    rw [← dotProduct_sub, hcon]
    rfl
  have hdre_split := S.quadForm_dreStep (Sg := Sg) w
  rw [hmeas_pairing] at hmeas_completed
  rw [hproc_pairing] at hproc_completed
  linarith

/-- **Pushforward image**: successor displacements land in the range of
the successor covariance. -/
private lemma pushforward_mem_range (hSg : Sg.PosSemidef) (v : Fin n → ℝ)
    (ω : Fin m → ℝ) :
    ∃ w, S.A *ᵥ ((S.measM Sg * Sg) *ᵥ v) - S.G *ᵥ ω
      = S.dreStep Sg *ᵥ w := by
  -- reduce range-membership of a psd matrix to orthogonality with its kernel
  have hker_char := IsHermitian.mem_range_iff_forall_ker (S.dreStep_posSemidef hSg).1
    (S.A *ᵥ ((S.measM Sg * Sg) *ᵥ v) - S.G *ᵥ ω)
  rw [hker_char]
  intro q hq
  -- stage: a kernel vector of `Σ⁺` has zero Σ⁺-energy, so both blocks vanish
  have hquad_zero : quadForm (S.dreStep Sg) q = 0 := by
    unfold quadForm
    rw [hq, dotProduct_zero]
  rw [S.quadForm_dreStep] at hquad_zero
  have hmeas_nonneg : (0:ℝ) ≤ quadForm (S.measM Sg * Sg) (S.Aᵀ *ᵥ q) :=
    (S.measM_mul_posSemidef hSg).quadForm_nonneg _
  have hproc_nonneg : (0:ℝ) ≤ quadForm S.Qcov (S.Gᵀ *ᵥ q) :=
    S.Qcov_posDef.posSemidef.quadForm_nonneg _
  have hmeas_zero : quadForm (S.measM Sg * Sg) (S.Aᵀ *ᵥ q) = 0 := by
    linarith
  have hproc_zero : quadForm S.Qcov (S.Gᵀ *ᵥ q) = 0 := by
    linarith
  -- stage: recover the vanishing of `MΣ·Aᵀq` and `Gᵀq`
  have hMSg_At_q_zero :=
    ((S.measM_mul_posSemidef hSg).dotProduct_mulVec_zero_iff (S.Aᵀ *ᵥ q)).mp hmeas_zero
  have hGt_q_zero : S.Gᵀ *ᵥ q = 0 := by
    by_contra hne
    exact absurd hproc_zero (ne_of_gt (S.Qcov_posDef.quadForm_pos hne))
  -- stage: transpose the pairings; both terms of the displacement collapse
  rw [dotProduct_sub]
  have hq_dot_meas : q ⬝ᵥ (S.A *ᵥ ((S.measM Sg * Sg) *ᵥ v)) = 0 := by
    rw [dotProduct_mulVec_eq]
    rw [dotProduct_mulVec_eq,
      (Matrix.isHermitian_iff_isSymm.mp (S.measM_mul_isHermitian hSg)).eq, hMSg_At_q_zero,
      zero_dotProduct]
  have hq_dot_G : q ⬝ᵥ (S.G *ᵥ ω) = 0 := by
    rw [dotProduct_mulVec_eq, hGt_q_zero, zero_dotProduct]
  rw [hq_dot_meas, hq_dot_G, sub_zero]

end OneStep

section StepHelpers
variable {Sg : Matrix (Fin n) (Fin n) ℝ}

/-! ### One-step helpers -/

/-- The update coordinate of a supported point. -/
private noncomputable def updCoord (Sg : Matrix (Fin n) (Fin n) ℝ)
    (z e : Fin n → ℝ) : Fin n → ℝ :=
  (1 + S.Cᵀ * S.Ri * (S.C * Sg))
    *ᵥ (z + S.Cᵀ *ᵥ ((S.innovS Sg)⁻¹ *ᵥ (S.C *ᵥ e)))

/-- One-step energy: prior-plus-output cost in update coordinates. -/
private lemma one_step_energy (hSg : Sg.PosSemidef) (z e : Fin n → ℝ) :
    quadForm Sg z + quadForm S.Ri (S.C *ᵥ (e + Sg *ᵥ z))
      = quadForm (S.innovS Sg)⁻¹ (S.C *ᵥ e)
        + quadForm (S.measM Sg * Sg) (S.updCoord Sg z e) := by
  -- expand the resolvent-conjugated quadratic in `MΣ` as `Σ`-energy plus output cost
  have quadForm_measM_resolvent : ∀ (hSg : Sg.PosSemidef) (u : Fin n → ℝ),
      quadForm (S.measM Sg * Sg) ((1 + S.Cᵀ * S.Ri * (S.C * Sg)) *ᵥ u)
        = quadForm Sg u + quadForm S.Ri (S.C *ᵥ (Sg *ᵥ u)) := by
    intro hSg u
    unfold quadForm
    rw [S.measM_mul_key_vec hSg]
    have hbilinear_split : ((1 + S.Cᵀ * S.Ri * (S.C * Sg)) *ᵥ u) ⬝ᵥ (Sg *ᵥ u)
        = u ⬝ᵥ (Sg *ᵥ u)
          + (S.Cᵀ * S.Ri * (S.C * Sg)) *ᵥ u ⬝ᵥ (Sg *ᵥ u) := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec, add_dotProduct]
    rw [hbilinear_split]
    congr 1
    have hsplit : (S.Cᵀ * S.Ri * (S.C * Sg)) *ᵥ u
        = S.Cᵀ *ᵥ (S.Ri *ᵥ (S.C *ᵥ (Sg *ᵥ u))) := by
      simp only [← Matrix.mulVec_mulVec]
    rw [hsplit, mulVec_dotProduct_eq, Matrix.transpose_transpose,
      dotProduct_comm]
  have houtput_split : S.C *ᵥ (e + Sg *ᵥ z) = S.C *ᵥ e + S.C *ᵥ (Sg *ᵥ z) := by
    rw [Matrix.mulVec_add]
  rw [houtput_split, S.meas_square hSg z e]
  congr 1
  unfold updCoord
  rw [quadForm_measM_resolvent hSg]

/-- The displacement identity: a supported point moves under the
dynamics to the recentered image plus an `MΣ`-image displacement. -/
private lemma displacement (hSg : Sg.PosSemidef) (z e : Fin n → ℝ) :
    S.A *ᵥ (e + Sg *ᵥ z) - S.errF Sg *ᵥ e
      = S.A *ᵥ ((S.measM Sg * Sg) *ᵥ S.updCoord Sg z e) := by
  have measM_recenter : ∀ (e : Fin n → ℝ),
      e - S.measM Sg *ᵥ e = Sg *ᵥ (S.Cᵀ *ᵥ ((S.innovS Sg)⁻¹ *ᵥ (S.C *ᵥ e))) := by
    intro e
    unfold measM
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    simp only [← Matrix.mulVec_mulVec]
    module
  have errF_eq_A_mul_measM : S.errF Sg = S.A * S.measM Sg := by
    unfold errF measM kfGain
    rw [Matrix.mul_sub, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  have hupd_key : (S.measM Sg * Sg) *ᵥ S.updCoord Sg z e
      = Sg *ᵥ (z + S.Cᵀ *ᵥ ((S.innovS Sg)⁻¹ *ᵥ (S.C *ᵥ e))) := by
    unfold updCoord
    exact S.measM_mul_key_vec hSg _
  rw [hupd_key, errF_eq_A_mul_measM, ← Matrix.mulVec_mulVec]
  rw [show Sg *ᵥ (z + S.Cᵀ *ᵥ ((S.innovS Sg)⁻¹ *ᵥ (S.C *ᵥ e)))
      = Sg *ᵥ z + (e - S.measM Sg *ᵥ e) from by
    rw [measM_recenter, Matrix.mulVec_add]]
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub]
  module

/-- Witness algebra: the update coordinate of the arrival witness is
`Aᵀw`. -/
private lemma updCoord_witness (hSg : Sg.PosSemidef) (e w : Fin n → ℝ) :
    S.updCoord Sg
      ((S.measM Sg)ᵀ *ᵥ (S.Aᵀ *ᵥ w)
        - S.Cᵀ *ᵥ ((S.innovS Sg)⁻¹ *ᵥ (S.C *ᵥ e))) e
      = S.Aᵀ *ᵥ w := by
  have measM_mul_gain :
      S.measM Sg * Sg * (S.Cᵀ * S.Ri) = Sg * S.Cᵀ * (S.innovS Sg)⁻¹ := by
    -- `U(Σ)Cᵀ = K(Σ)R`, and `R·Ri = 1`
    rw [measM_mul_eq_measUpdate, ← Matrix.mul_assoc,
      measUpdate_mul_transpose S.Rcov_posDef hSg, Matrix.mul_assoc,
      S.Rcov_mul_Ri, Matrix.mul_one]
    rfl
  have measM_mul_resolvent :
      S.measM Sg * (1 + Sg * (S.Cᵀ * S.Ri * S.C)) = 1 := by
    have hgain := measM_mul_gain
    have hMSg_reassoc : S.measM Sg * (Sg * (S.Cᵀ * S.Ri * S.C))
        = Sg * S.Cᵀ * (S.innovS Sg)⁻¹ * S.C := by
      calc S.measM Sg * (Sg * (S.Cᵀ * S.Ri * S.C))
          = S.measM Sg * Sg * (S.Cᵀ * S.Ri) * S.C := by
            simp only [Matrix.mul_assoc]
        _ = Sg * S.Cᵀ * (S.innovS Sg)⁻¹ * S.C := by rw [hgain]
    rw [Matrix.mul_add, Matrix.mul_one, hMSg_reassoc]
    unfold measM
    abel
  have resolvent_mul_measM_transpose :
      (1 + S.Cᵀ * S.Ri * S.C * Sg) * (S.measM Sg)ᵀ = 1 := by
    have htrans := congrArg Matrix.transpose measM_mul_resolvent
    rw [Matrix.transpose_mul, Matrix.transpose_one] at htrans
    have hresolvent_tr : (1 + Sg * (S.Cᵀ * S.Ri * S.C))ᵀ
        = 1 + S.Cᵀ * S.Ri * S.C * Sg := by
      rw [Matrix.transpose_add, Matrix.transpose_one]
      congr 1
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
        (Matrix.isHermitian_iff_isSymm.mp hSg.1).eq,
        (Matrix.isHermitian_iff_isSymm.mp S.hRi.1).eq]
      simp only [Matrix.mul_assoc]
    rw [hresolvent_tr] at htrans
    exact htrans
  unfold updCoord
  -- stage: the added output correction cancels the subtracted one
  rw [show (S.measM Sg)ᵀ *ᵥ (S.Aᵀ *ᵥ w)
      - S.Cᵀ *ᵥ ((S.innovS Sg)⁻¹ *ᵥ (S.C *ᵥ e))
      + S.Cᵀ *ᵥ ((S.innovS Sg)⁻¹ *ᵥ (S.C *ᵥ e))
      = (S.measM Sg)ᵀ *ᵥ (S.Aᵀ *ᵥ w) from by module]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  -- stage: the resolvent factor inverts `(measM Sg)ᵀ`
  have hresolvent_inv : (1 + S.Cᵀ * S.Ri * (S.C * Sg)) * (S.measM Sg)ᵀ = 1 := by
    have hraw := resolvent_mul_measM_transpose
    rwa [show S.Cᵀ * S.Ri * S.C * Sg = S.Cᵀ * S.Ri * (S.C * Sg) from
      Matrix.mul_assoc _ _ _] at hraw
  rw [hresolvent_inv, Matrix.one_mul]

/-- The stage-cost split of the horizon-extended objective. -/
private lemma cost_succ_split (a e₀ : Fin n → ℝ) (ω : ℕ → Fin m → ℝ)
    (T : ℕ) :
    S.cost a e₀ ω (T + 1)
      = S.cost a e₀ ω T
        + (1 / 2) * (quadForm S.Qi (ω T)
          + quadForm S.Ri (S.C *ᵥ S.errLQ.traj e₀ ω T)) := by
  unfold cost LQSystem.cost
  rw [Finset.sum_range_succ]
  -- the LQ stage-cost weights identify with the estimation weights (Qs≙Ri, Ru≙Qi)
  have hQs_eq_Ri : quadForm S.errLQ.Qs (S.errLQ.traj e₀ ω T)
      = quadForm S.Ri (S.C *ᵥ S.errLQ.traj e₀ ω T) := S.quadForm_errLQ_Qs _
  have hRu_eq_Qi : quadForm S.errLQ.Ru (ω T) = quadForm S.Qi (ω T) := rfl
  rw [hQs_eq_Ri, hRu_eq_Qi]
  ring

/-- The trajectory step in error form. -/
private lemma traj_succ_errLQ (e₀ : Fin n → ℝ) (ω : ℕ → Fin m → ℝ) (T : ℕ) :
    S.errLQ.traj e₀ ω (T + 1)
      = S.A *ᵥ S.errLQ.traj e₀ ω T - S.G *ᵥ ω T := by
  rw [LQSystem.traj_succ, errLQ_A_eq, errLQ_B_eq, Matrix.neg_mulVec]
  module

end StepHelpers

/-! ### The arrival recursion -/

/-- **The arrival-cost recursion**: at every horizon, the terminally constrained
full-information problem is feasible exactly on the affine set
`arrivalCenter + im(dre T)`, and on it the least cost is the accumulated
innovation cost plus the covariance-weighted displacement — the
support-constrained arrival recursion whose center update is the
Kalman filter. -/
theorem isLeast_arrivalCosts (a : Fin n → ℝ) : ∀ T : ℕ,
    (∀ z, IsLeast (S.arrivalCosts a T (S.arrivalCenter a T + S.dre T *ᵥ z))
      (S.arrivalValue a T + (1 / 2) * quadForm (S.dre T) z))
    ∧ (∀ ξ, (S.arrivalCosts a T ξ).Nonempty
        → ∃ z, ξ = S.arrivalCenter a T + S.dre T *ᵥ z) := by
  have dreStep_mulVec : ∀ {Sg : Matrix (Fin n) (Fin n) ℝ} (w : Fin n → ℝ),
      S.dreStep Sg *ᵥ w
        = S.A *ᵥ ((S.measM Sg * Sg) *ᵥ (S.Aᵀ *ᵥ w)) + S.G *ᵥ (S.Qcov *ᵥ (S.Gᵀ *ᵥ w)) := by
    intro Sg w
    rw [dreStep_eq, Matrix.add_mulVec]
    simp only [← Matrix.mulVec_mulVec]
  intro T
  induction T with
  | zero =>
    constructor
    · intro z
      constructor
      · -- witness: the prior-image `a + Sig0·z` at zero horizon, no noise
        refine ⟨a + S.Sig0 *ᵥ z, fun _ => 0,
          (S.feasible_iff_range a _).mpr ⟨z, by module⟩, rfl, ?_⟩
        unfold cost priorPenalty
        rw [show a + S.Sig0 *ᵥ z - a = S.Sig0 *ᵥ z from by module,
          quadForm_symmPinv_image S.hSig0.1]
        have hcost_zero : S.errLQ.cost (a + S.Sig0 *ᵥ z) (fun _ => 0) 0 = 0 :=
          S.errLQ.cost_zero _ _
        rw [hcost_zero]
        change S.arrivalValue a 0 + (1 / 2) * quadForm (S.dre 0) z = _
        rw [arrivalValue_zero]
        change 0 + (1 / 2) * quadForm S.Sig0 z
          = (1 / 2) * quadForm S.Sig0 z + (1 / 2) * 0
        ring
      · -- lower bound at horizon zero: every feasible witness realizes exactly Sig0-energy
        rintro c ⟨e₀, ω, hfeas, htraj, rfl⟩
        have he₀ : e₀ = S.arrivalCenter a 0 + S.dre 0 *ᵥ z := htraj
        unfold cost priorPenalty
        have hcost_zero : S.errLQ.cost e₀ ω 0 = 0 := S.errLQ.cost_zero _ _
        rw [hcost_zero]
        have hprior_disp : e₀ - a = S.Sig0 *ᵥ z := by
          rw [he₀]
          change a + S.Sig0 *ᵥ z - a = S.Sig0 *ᵥ z
          module
        rw [hprior_disp, quadForm_symmPinv_image S.hSig0.1]
        change S.arrivalValue a 0 + (1 / 2) * quadForm (S.dre 0) z ≤ _
        rw [arrivalValue_zero]
        change 0 + (1 / 2) * quadForm S.Sig0 z
          ≤ (1 / 2) * quadForm S.Sig0 z + (1 / 2) * 0
        ring_nf
        exact le_refl _
    · rintro ξ ⟨c, e₀, ω, hfeas, htraj, hc⟩
      obtain ⟨z, hz⟩ := (S.feasible_iff_range a _).mp hfeas
      refine ⟨z, ?_⟩
      rw [← htraj]
      change e₀ = a + S.Sig0 *ᵥ z
      rw [← hz]
      module
  | succ T ih =>
    obtain ⟨ihLeast, ihSupp⟩ := ih
    have hps := S.dre_posSemidef T
    constructor
    · intro w
      constructor
      · -- membership: extend the horizon-`T` witness
        set zstar : Fin n → ℝ :=
          (S.measM (S.dre T))ᵀ *ᵥ (S.Aᵀ *ᵥ w)
            - S.Cᵀ *ᵥ ((S.innovS (S.dre T))⁻¹
              *ᵥ (S.C *ᵥ S.arrivalCenter a T))
        obtain ⟨e₀s, ωs, hfs, htrajs, hcosts⟩ := (ihLeast zstar).1
        set ωT : Fin m → ℝ := -(S.Qcov *ᵥ (S.Gᵀ *ᵥ w)) with hωT
        set ωext : ℕ → Fin m → ℝ :=
          fun j => if j < T then ωs j else ωT with hωext
        have hagree : ∀ j < T, ωext j = ωs j := by
          intro j hj
          rw [hωext]
          simp [hj]
        have htrajT : S.errLQ.traj e₀s ωext T
            = S.arrivalCenter a T + S.dre T *ᵥ zstar := by
          rw [S.errLQ.traj_congr e₀s hagree, htrajs]
        have hωextT : ωext T = ωT := by
          rw [hωext]
          simp
        refine ⟨e₀s, ωext, hfs, ?_, ?_⟩
        · -- stage: the extended trajectory reaches arrivalCenter(T+1) + Σ⁺·w
          rw [S.traj_succ_errLQ, htrajT, hωextT, hωT]
          have hdisp := S.displacement hps zstar (S.arrivalCenter a T)
          rw [S.updCoord_witness hps] at hdisp
          have hA_of_arrC_plus : S.A *ᵥ (S.arrivalCenter a T + S.dre T *ᵥ zstar)
              = S.errF (S.dre T) *ᵥ S.arrivalCenter a T
                + S.A *ᵥ ((S.measM (S.dre T) * S.dre T)
                  *ᵥ (S.Aᵀ *ᵥ w)) := by
            rw [← hdisp]
            module
          rw [hA_of_arrC_plus, ← arrivalCenter_succ,
            S.dre_succ T,
            dreStep_mulVec, Matrix.mulVec_neg]
          module
        · -- the extended cost equals the arrival value
          rw [S.cost_succ_split]
          have hcc : S.cost a e₀s ωext T = S.cost a e₀s ωs T := by
            unfold cost
            rw [S.errLQ.cost_congr e₀s hagree]
          rw [hcc, ← hcosts, hωextT, htrajT]
          have hen := S.one_step_energy hps zstar (S.arrivalCenter a T)
          rw [S.updCoord_witness hps] at hen
          have hneg : quadForm S.Qi ωT
              = quadForm S.Qcov (S.Gᵀ *ᵥ w) := by
            rw [hωT, show -(S.Qcov *ᵥ (S.Gᵀ *ᵥ w))
                = (-1 : ℝ) • (S.Qcov *ᵥ (S.Gᵀ *ᵥ w)) from by module,
              quadForm_smul_right, S.quadForm_Qi_Qcov]
            norm_num
          rw [hneg, S.arrivalValue_succ,
            S.dre_succ T,
            S.quadForm_dreStep]
          linarith [hen]
      · -- lower bound through the pushforward
        rintro cval ⟨e₀, ω, hfeas, htraj, rfl⟩
        have hmemT : S.cost a e₀ ω T
            ∈ S.arrivalCosts a T (S.errLQ.traj e₀ ω T) :=
          ⟨e₀, ω, hfeas, rfl, rfl⟩
        obtain ⟨zT, hzT⟩ := ihSupp _ ⟨_, hmemT⟩
        have hlow := (ihLeast zT).2 (by rw [← hzT]; exact hmemT)
        have hdisp := S.displacement hps zT (S.arrivalCenter a T)
        have hstep := S.traj_succ_errLQ e₀ ω T
        rw [htraj, hzT] at hstep
        -- hstep : arrivalCenter(T+1) + Σ⁺w = A(ct + ΣzT) − Gω(T)
        rw [S.arrivalCenter_succ,
          S.dre_succ T] at hstep
        -- stage: rearrange the trajectory step into the pushforward-lower shape
        have hcon : S.A *ᵥ ((S.measM (S.dre T) * S.dre T)
              *ᵥ S.updCoord (S.dre T) zT (S.arrivalCenter a T))
            - S.G *ᵥ ω T = S.dreStep (S.dre T) *ᵥ w := by
          rw [← hdisp]
          have hstep_add := sub_eq_iff_eq_add.mp hstep.symm
          rw [hstep_add]
          module
        have hpush := S.pushforward_lower hps _ (ω T) w hcon
        have hen := S.one_step_energy hps zT (S.arrivalCenter a T)
        rw [S.cost_succ_split, hzT]
        rw [S.arrivalValue_succ,
          S.dre_succ T]
        linarith [hen, hpush, hlow]
    · -- support at `T+1`
      rintro ξp ⟨cval, e₀, ω, hfeas, htraj, -⟩
      have hmemT : S.cost a e₀ ω T
          ∈ S.arrivalCosts a T (S.errLQ.traj e₀ ω T) :=
        ⟨e₀, ω, hfeas, rfl, rfl⟩
      obtain ⟨zT, hzT⟩ := ihSupp _ ⟨_, hmemT⟩
      obtain ⟨w, hw⟩ := S.pushforward_mem_range hps
        (S.updCoord (S.dre T) zT (S.arrivalCenter a T)) (ω T)
      refine ⟨w, ?_⟩
      have hdisp := S.displacement hps zT (S.arrivalCenter a T)
      rw [← htraj, S.traj_succ_errLQ, hzT, S.arrivalCenter_succ,
        S.dre_succ T, ← hw,
        ← hdisp]
      module

/-! ### Corollaries: the filter error and the innovations decomposition -/

/-- **The innovations decomposition**: the optimal value is the
accumulated innovation cost of the Kalman filter. -/
theorem value_eq_arrivalValue (a : Fin n → ℝ) (T : ℕ) :
    S.value a T = S.arrivalValue a T := by
  refine le_antisymm ?_ ?_
  · -- the arrival center (z = 0) is attainable at cost `arrivalValue`
    have harr_center := (S.isLeast_arrivalCosts a T).1 0
    rw [Matrix.mulVec_zero, add_zero, quadForm_zero_right, mul_zero, add_zero]
      at harr_center
    obtain ⟨e₀, ω, hfeas, htraj, hcost⟩ := harr_center.1
    calc S.value a T ≤ S.cost a e₀ ω T := S.value_le_cost hfeas ω T
      _ = S.arrivalValue a T := hcost.symm
  · -- the optimum lands on the support: value ≥ arrivalValue + ½·quadForm(dre) ≥ arrivalValue
    have hmem : S.cost a (S.optInit a T)
        (S.optNoise a T) T
        ∈ S.arrivalCosts a T (S.errLQ.traj (S.optInit a T)
          (S.optNoise a T) T) :=
      ⟨_, _, S.optInit_feasible a T, rfl, rfl⟩
    obtain ⟨z, hz⟩ := (S.isLeast_arrivalCosts a T).2 _ ⟨_, hmem⟩
    have hopt_lower : S.arrivalValue a T + (1 / 2) * quadForm (S.dre T) z
        ≤ S.cost a (S.optInit a T) (S.optNoise a T) T :=
      ((S.isLeast_arrivalCosts a T).1 z).2 (by rw [← hz]; exact hmem)
    have hquad_nonneg := (S.dre_posSemidef T).quadForm_nonneg z
    have hopt_value := S.cost_optInit_optNoise a T
    linarith [hopt_lower, hopt_value.ge, hopt_value.le]

/-- The arrival center is the Kalman-filter error iterate. -/
theorem arrivalCenter_eq_kfErrTrans_mulVec (a : Fin n → ℝ) : ∀ T : ℕ,
    S.arrivalCenter a T = S.kfErrTrans T *ᵥ a
  | 0 => by
    rw [arrivalCenter_zero, kfErrTrans_zero, Matrix.one_mulVec]
  | T + 1 => by
    rw [arrivalCenter_succ, kfErrTrans_succ, arrivalCenter_eq_kfErrTrans_mulVec a T,
      Matrix.mulVec_mulVec]

/-- **The full-information estimator is the Kalman filter**: the
horizon-`T` optimal terminal error of the full-information problem is
the time-varying Kalman filter error `M(T)a`. -/
theorem optTerm_eq_kfErrTrans_mulVec (a : Fin n → ℝ) (T : ℕ) :
    S.optTerm a T = S.kfErrTrans T *ᵥ a := by
  have optTerm_eq_arrC : S.optTerm a T = S.arrivalCenter a T := by
    -- stage: the optimizer lives on the arrival support, at some offset `z`
    have hmem : S.cost a (S.optInit a T)
        (S.optNoise a T) T
        ∈ S.arrivalCosts a T (S.errLQ.traj (S.optInit a T)
          (S.optNoise a T) T) :=
      ⟨_, _, S.optInit_feasible a T, rfl, rfl⟩
    obtain ⟨z, hz⟩ := (S.isLeast_arrivalCosts a T).2 _ ⟨_, hmem⟩
    have hopt_lower : S.arrivalValue a T + (1 / 2) * quadForm (S.dre T) z
        ≤ S.cost a (S.optInit a T) (S.optNoise a T) T :=
      ((S.isLeast_arrivalCosts a T).1 z).2 (by rw [← hz]; exact hmem)
    have hopt_value := S.cost_optInit_optNoise a T
    have hvalue_eq_arrV := S.value_eq_arrivalValue a T
    -- stage: the displacement quad form is squeezed to zero, so `dre·z = 0`
    have hquad_le_zero : quadForm (S.dre T) z ≤ 0 := by linarith
    have hquad_zero : quadForm (S.dre T) z = 0 :=
      le_antisymm hquad_le_zero ((S.dre_posSemidef T).quadForm_nonneg z)
    have hdreZ_zero := ((S.dre_posSemidef T).dotProduct_mulVec_zero_iff z).mp hquad_zero
    rw [S.optTerm_eq_traj, hz, hdreZ_zero, add_zero]
  rw [optTerm_eq_arrC, S.arrivalCenter_eq_kfErrTrans_mulVec]

/-- GAS of the Kalman filter is GAS of the optimal estimator: the two
errors coincide (`optTerm_eq_kfErrTrans_mulVec`). -/
theorem isGASkf_iff_isGAS : S.IsGASkf ↔ S.IsGAS := by
  rw [S.isGAS_iff_isGASsigma]
  unfold IsGASkf IsGASsigma
  constructor
  · rintro ⟨σ, h0, hb⟩
    exact ⟨σ, h0, fun T a => by rw [S.optTerm_eq_kfErrTrans_mulVec]; exact hb T a⟩
  · rintro ⟨σ, h0, hb⟩
    exact ⟨σ, h0, fun T a => by rw [← S.optTerm_eq_kfErrTrans_mulVec]; exact hb T a⟩

end GeneralSystem

end Estimation
