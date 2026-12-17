import RawLeans.Estimation.System

/-!
# The estimation problem in estimate coordinates

The horizon-`T` full-information problem posed in the decision variables
of the estimator: an initial estimate `χ(0)` and a noise sequence `ω`,
dynamics `χ⁺ = Aχ + Gω`, nominal data `y(k) = CAᵏx(0)`, residuals
`ν = y − Cχ`, cost `½‖χ(0) − x̄₀‖²_{Σ₀†} + ½Σ(‖ω‖²_{Q⁻¹} + ‖ν‖²_{R⁻¹})`
and the support constraint `χ(0) − x̄₀ ∈ range Σ₀`.

The affine bijection `e = Aᵏx(0) − χ` carries it to the error-coordinate
problem of `Estimation.System` (`chiCost_eq_cost`), so its optimizer is
`x(0) − optInit` (`chiOpt`), with the same value and uniqueness.
-/

namespace Estimation

open Matrix LinearSystems Filter

namespace GeneralSystem

variable {n m p : ℕ} (S : GeneralSystem n m p)

/-! ### The problem in estimate coordinates -/

/-- The estimate trajectory `χ`. -/
noncomputable def chiTraj (χ₀ : Fin n → ℝ) (ω : ℕ → Fin m → ℝ) :
    ℕ → Fin n → ℝ
  | 0 => χ₀
  | k + 1 => S.A *ᵥ chiTraj χ₀ ω k + S.G *ᵥ ω k

/-- Nominal (noise-free) measurements `y(k) = CAᵏx(0)`. -/
noncomputable def nominalY (x₀ : Fin n → ℝ) (k : ℕ) : Fin p → ℝ :=
  S.C *ᵥ (S.A ^ k *ᵥ x₀)

/-- The measurement residual `ν(k) = y(k) − Cχ(k)`. -/
noncomputable def chiResid (x₀ χ₀ : Fin n → ℝ) (ω : ℕ → Fin m → ℝ)
    (k : ℕ) : Fin p → ℝ :=
  S.nominalY x₀ k - S.C *ᵥ S.chiTraj χ₀ ω k

/-- The horizon-`T` objective in estimate coordinates,
`½‖χ(0) − x̄₀‖²_{Σ₀†} + ½Σ_{k<T}(‖ω(k)‖²_{Q⁻¹} + ‖ν(k)‖²_{R⁻¹})`. -/
noncomputable def chiCost (x₀ xbar χ₀ : Fin n → ℝ)
    (ω : ℕ → Fin m → ℝ) (T : ℕ) : ℝ :=
  (1 / 2) * quadForm (symmPinv S.hSig0.1) (χ₀ - xbar)
    + ∑ k ∈ Finset.range T,
        (1 / 2) * (quadForm S.Qi (ω k) + quadForm S.Ri (S.chiResid x₀ χ₀ ω k))

/-- The support constraint `χ(0) − x̄₀ ∈ range Σ₀`. -/
def ChiFeasible (xbar χ₀ : Fin n → ℝ) : Prop :=
  ∃ z, χ₀ - xbar = S.Sig0 *ᵥ z

/-- `ChiFeasible` is satisfiable: the initial estimate `χ(0) = x̄₀` is
feasible. -/
example (xbar : Fin n → ℝ) : S.ChiFeasible xbar xbar := ⟨0, by simp⟩

/-- The support constraint as orthogonality to the null space of `Σ₀`. -/
lemma chiFeasible_iff_ker (xbar χ₀ : Fin n → ℝ) :
    S.ChiFeasible xbar χ₀
      ↔ ∀ u, S.Sig0 *ᵥ u = 0 → u ⬝ᵥ (χ₀ - xbar) = 0 := by
  unfold ChiFeasible
  constructor
  · rintro ⟨z, hz⟩
    rw [hz]
    exact fun u hu =>
      ((IsHermitian.mem_range_iff_forall_ker S.hSig0.1 (S.Sig0 *ᵥ z)).mp
        ⟨z, rfl⟩) u hu
  · intro h
    exact (IsHermitian.mem_range_iff_forall_ker S.hSig0.1 (χ₀ - xbar)).mpr h

/-! ### The affine bijection to error coordinates -/

/-- The error along a `χ`-trajectory is the error-system trajectory of
the mismatched initial error, with the same noise. -/
lemma sub_chiTraj_eq_traj (x₀ χ₀ : Fin n → ℝ) (ω : ℕ → Fin m → ℝ) : ∀ k,
    S.A ^ k *ᵥ x₀ - S.chiTraj χ₀ ω k
      = S.errLQ.traj (x₀ - χ₀) ω k
  | 0 => by
    simp [chiTraj, LQSystem.traj_zero]
  | k + 1 => by
    -- Update rule for χ and the A^{k+1} split, exposed as separate substitutions.
    have hchi_succ : S.chiTraj χ₀ ω (k + 1)
        = S.A *ᵥ S.chiTraj χ₀ ω k + S.G *ᵥ ω k := rfl
    have hA_pow_succ : S.A ^ (k + 1) *ᵥ x₀ = S.A *ᵥ (S.A ^ k *ᵥ x₀) := by
      rw [Matrix.mulVec_mulVec, ← pow_succ']
    rw [LQSystem.traj_succ, ← sub_chiTraj_eq_traj x₀ χ₀ ω k]
    change S.A ^ (k + 1) *ᵥ x₀ - S.chiTraj χ₀ ω (k + 1) = _
    rw [hchi_succ, errLQ_A_eq, errLQ_B_eq, hA_pow_succ,
      Matrix.mulVec_sub, Matrix.neg_mulVec]
    module

/-- Residuals are outputs of the error trajectory. -/
lemma chiResid_eq_mulVec_traj (x₀ χ₀ : Fin n → ℝ) (ω : ℕ → Fin m → ℝ) (k : ℕ) :
    S.chiResid x₀ χ₀ ω k = S.C *ᵥ S.errLQ.traj (x₀ - χ₀) ω k := by
  unfold chiResid nominalY
  rw [← S.sub_chiTraj_eq_traj x₀ χ₀ ω k, Matrix.mulVec_sub]

/-- The estimate-coordinate cost is the error-coordinate cost. -/
theorem chiCost_eq_cost (x₀ xbar χ₀ : Fin n → ℝ)
    (ω : ℕ → Fin m → ℝ) (T : ℕ) :
    S.chiCost x₀ xbar χ₀ ω T
      = S.cost (x₀ - xbar) (x₀ - χ₀) ω T := by
  unfold chiCost cost priorPenalty
  -- Rewrite the prior penalty in error coordinates: χ(0) − x̄₀ = −(e(0) − ē₀).
  have hprior_error : χ₀ - xbar = -((x₀ - χ₀) - (x₀ - xbar)) := by module
  rw [hprior_error, quadForm_neg]
  congr 1
  unfold LQSystem.cost
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  -- Residuals are error-trajectory outputs, and the noise weights coincide.
  rw [S.chiResid_eq_mulVec_traj, S.quadForm_errLQ_Qs]
  -- the R-weight on error-system inputs is `S.Qi` by construction
  rw [show S.errLQ.Ru = S.Qi from rfl]
  ring

/-- Feasibility corresponds. -/
private lemma chiFeasible_iff (x₀ xbar χ₀ : Fin n → ℝ) :
    S.ChiFeasible xbar χ₀ ↔ S.Feasible (x₀ - xbar) (x₀ - χ₀) := by
  rw [S.feasible_iff_range]
  unfold ChiFeasible
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨-z, ?_⟩
    rw [Matrix.mulVec_neg, ← hz]
    module
  · rintro ⟨z, hz⟩
    refine ⟨-z, ?_⟩
    rw [Matrix.mulVec_neg, ← hz]
    module

/-! ### The optimizer -/

/-- The optimal initial estimate `x̂(0|T)`. -/
noncomputable def chiOpt (x₀ xbar : Fin n → ℝ) (T : ℕ) : Fin n → ℝ :=
  x₀ - S.optInit (x₀ - xbar) T

/-- The optimal noise `ŵ(·|T)`. -/
noncomputable def chiOptCtrl (x₀ xbar : Fin n → ℝ) (T k : ℕ) :
    Fin m → ℝ :=
  S.optNoise (x₀ - xbar) T k

/-- The optimal estimate trajectory `x̂(k|T)`. -/
noncomputable def chiOptTraj (x₀ xbar : Fin n → ℝ) (T k : ℕ) :
    Fin n → ℝ :=
  S.A ^ k *ᵥ x₀
    - S.errLQ.traj (S.optInit (x₀ - xbar) T) (S.chiOptCtrl x₀ xbar T) k

/-- The optimizer attains the value. -/
theorem chiCost_chiOpt (x₀ xbar : Fin n → ℝ) (T : ℕ) :
    S.chiCost x₀ xbar (S.chiOpt x₀ xbar T) (S.chiOptCtrl x₀ xbar T) T
      = S.value (x₀ - xbar) T := by
  rw [chiCost_eq_cost]
  -- Recover the error-coordinate initial error: x(0) − x̂(0|T) = ê(0|T).
  have hchiOpt_error : x₀ - S.chiOpt x₀ xbar T = S.optInit (x₀ - xbar) T := by
    unfold chiOpt; module
  rw [hchiOpt_error]
  exact S.cost_optInit_optNoise (x₀ - xbar) T

/-- Joint optimality: no feasible decision does better. -/
theorem value_le_chiCost {x₀ xbar χ₀ : Fin n → ℝ}
    (hfeas : S.ChiFeasible xbar χ₀) (ω : ℕ → Fin m → ℝ) (T : ℕ) :
    S.value (x₀ - xbar) T ≤ S.chiCost x₀ xbar χ₀ ω T := by
  rw [chiCost_eq_cost]
  exact S.value_le_cost ((S.chiFeasible_iff x₀ xbar χ₀).mp hfeas) ω T

/-- **Uniqueness in estimate coordinates**: minimizers are unique in both
components, by transporting `eq_opt_of_cost_eq_value` through
`χ = x − e`. -/
theorem chiOpt_unique {x₀ xbar χ₀ : Fin n → ℝ} {ω : ℕ → Fin m → ℝ}
    {T : ℕ} (hfeas : S.ChiFeasible xbar χ₀)
    (hmin : S.chiCost x₀ xbar χ₀ ω T = S.value (x₀ - xbar) T) :
    χ₀ = S.chiOpt x₀ xbar T ∧ ∀ k < T, ω k = S.chiOptCtrl x₀ xbar T k := by
  -- Push the assumed minimality into error coordinates and apply
  -- uniqueness there.
  rw [chiCost_eq_cost] at hmin
  obtain ⟨hinit_eq, hnoise_eq⟩ :=
    S.eq_opt_of_cost_eq_value ((S.chiFeasible_iff x₀ xbar χ₀).mp hfeas) hmin
  refine ⟨?_, hnoise_eq⟩
  -- Translate the initial-error equality back into a χ(0) equality.
  unfold chiOpt
  rw [← hinit_eq]
  module

end GeneralSystem

end Estimation
