import RawLeans.Estimation.System

/-!
# The infinite-horizon objects of the estimation problem

Definitions and unconditional identities for the horizon limit of the
full-information problem of a `GeneralSystem`:

* `valueLim`, the supremum of the horizon-`T` values, and the limits
  `optInitLim`, `optCtrlLim` of the optimizer;
* the stage cost `stageCost` and the infinite-horizon cost `infCost`;
* `value_isLeast`: the value is the least feasible cost;
* the exact gap identity `cost_eq_value_add_cost_sub`: the cost of a feasible pair exceeds
  the value by the zero-prior cost of its deviation from the optimizer;
* `truncation_gap`: a longer-horizon optimizer, truncated, deviates from
  the shorter-horizon optimizer by at most the value increment;
* `value_le_of_sig0_posDef`: for `Σ₀ ≻ 0` the value is bounded by
  `½λ̄(Σ₀⁻¹)‖a‖²` uniformly in the horizon.

Their convergence, which needs conditions on the prior, is not here.
-/

namespace Estimation

open Matrix LinearSystems Filter

open scoped Matrix.Norms.Operator

namespace GeneralSystem

variable {n m p : ℕ} (S : GeneralSystem n m p)

/-! ### The limiting value -/

/-- The limiting value `V∞⁰(a) = sup_T V⁰_T(a)` (the junk value `0` of
`iSup` when the values are unbounded). -/
noncomputable def valueLim (a : Fin n → ℝ) : ℝ :=
  ⨆ T, S.value a T

/-- **The value bound for a positive definite prior**: when `Σ₀ ≻ 0` every
initial error is feasible, so the candidate `e₀ = 0`, `ω = 0` gives
`V⁰_T ≤ ½‖a‖²_{Σ₀⁻¹} ≤ ½λ̄(Σ₀⁻¹)‖a‖₂²`, uniformly in `T`. -/
theorem value_le_of_sig0_posDef (hpd : S.Sig0.PosDef) (a : Fin n → ℝ) (T : ℕ) :
    S.value a T ≤ ((1 / 2) * eigMax hpd.inv.1) * norm₂ a ^ 2 := by
  -- with `Σ₀ > 0`, every initial error is feasible, so `e₀ = 0` is
  have hfeas : S.Feasible a 0 := by
    intro u hu
    have hu0 : u = 0 := by
      by_contra hne
      have hpos := hpd.re_dotProduct_pos hne
      rw [hu, dotProduct_zero] at hpos
      exact lt_irrefl 0 hpos
    rw [hu0, zero_dotProduct]
  -- the zero-noise rollout from `0` stays at `0`, so it has zero cost
  have htraj0 : ∀ k, S.errLQ.traj 0 (fun _ => 0) k = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [LQSystem.traj_succ, ih, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
  have hcost_zero : S.errLQ.cost 0 (fun _ => 0) T = 0 := by
    unfold LQSystem.cost
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [htraj0]
    simp [quadForm]
  -- the candidate `(0, 0)` bounds `V_T` by `½‖a‖²_{Σ₀⁻¹} ≤ c_v ‖a‖²`
  have hvalue_le := S.value_le_cost hfeas (fun _ => 0) T
  unfold cost priorPenalty at hvalue_le
  rw [hcost_zero, mul_zero, add_zero, zero_sub, quadForm_neg] at hvalue_le
  have hpinv : symmPinv S.hSig0.1 = S.Sig0⁻¹ := symmPinv_eq_inv hpd
  rw [hpinv] at hvalue_le
  have hquad_le := quadForm_le_eigMax_dotProduct hpd.inv.1 a
  rw [norm₂_sq]
  linarith

/-- **The value is the least cost**: `V⁰_T(a)` is the least element of the
set of costs of feasible decision pairs. -/
theorem value_isLeast (a : Fin n → ℝ) (T : ℕ) :
    IsLeast {c : ℝ | ∃ e₀ ω, S.Feasible a e₀ ∧ c = S.cost a e₀ ω T}
      (S.value a T) := by
  constructor
  · exact ⟨S.optInit a T, S.optNoise a T,
      S.optInit_feasible a T, (S.cost_optInit_optNoise a T).symm⟩
  · rintro c ⟨e₀, ω, hfeas, rfl⟩
    exact S.value_le_cost hfeas ω T

/-! ### The exact gap and the truncation gap -/

/-- **The exact gap**: the minimum of the positive definite stacked
quadratic `V_T(z) = ½z'H_Tz + d_T'z + f_T` gives
`V_T(z) − V_T⁰ = ½‖z − ẑ_T‖²_{H_T}`, and `½‖δz‖²_{H_T}` expanded along the two
contributions to `H_T` is `‖δα₁‖²_{Σ̃₀⁻¹} + Σ(‖δω‖²_{Q⁻¹} + ‖δν‖²_{R⁻¹})` —
the zero-prior cost of the deviation pair. -/
theorem cost_eq_value_add_cost_sub {a e₀ : Fin n → ℝ}
    (hfeas : S.Feasible a e₀) (ω : ℕ → Fin m → ℝ) (T : ℕ) :
    S.cost a e₀ ω T
      = S.value a T
        + S.cost 0 (e₀ - S.optInit a T)
            (fun j => ω j - S.optNoise a T j) T := by
  have stackW_sub : ∀ (z z' : S.StackIdx T → ℝ) (k : ℕ),
      S.stackW T (z - z') k = S.stackW T z k - S.stackW T z' k := by
    intro z z' k
    unfold stackW padCtrl
    split_ifs
    · rfl
    · simp
  have stackE_sub : ∀ (z z' : S.StackIdx T → ℝ),
      S.stackE T (z - z') = S.stackE T z - S.stackE T z' := by
    intro z z'
    unfold stackE
    rw [← Matrix.mulVec_sub]
    rfl
  -- the pair as a stacked decision `z = (α₁, ω̄_T)`
  obtain ⟨z, hz, hzω⟩ := S.exists_stack_of_feasible T hfeas ω
  have hcost_stack : S.cost a e₀ ω T = S.cost a (a + S.stackE T z) (S.stackW T z) T := by
    rw [hz]
    unfold cost
    congr 2
    exact S.errLQ.cost_congr _ fun j hj => (hzω j hj).symm
  -- the stacked quadratic at its minimizer, then read `ẑ_T` as the optimizer
  rw [hcost_stack, S.stackCost_expand T a z, ← S.value_eq_cost_stackOpt]
  congr 1
  unfold stackQ
  have he : S.stackE T (z - S.stackOpt T a) = e₀ - S.optInit a T := by
    rw [stackE_sub, S.optInit_eq_stackOpt T a, hz]
    abel
  rw [he]
  unfold cost
  congr 2
  refine S.errLQ.cost_congr _ fun j hj => ?_
  rw [stackW_sub, hzω j hj, S.optNoise_eq_stackOpt T a j hj]

/-! ### The optimizer limits -/

/-- The limiting optimal initial error. -/
noncomputable def optInitLim (a : Fin n → ℝ) : Fin n → ℝ :=
  limUnder atTop (fun T => S.optInit a T)

/-- The limiting optimal noise sequence. -/
noncomputable def optCtrlLim (a : Fin n → ℝ) (k : ℕ) : Fin m → ℝ :=
  limUnder atTop (fun T => S.optNoise a T k)

/-- **Truncation gap**: for
`T ≤ τ`, the `τ`-optimal pair at horizon `T` deviates from the
`T`-optimum by at most the value increment, in the gap metric. -/
theorem truncation_gap (a : Fin n → ℝ) {T τ : ℕ} (h : T ≤ τ) :
    S.cost 0 (S.optInit a τ - S.optInit a T)
      (fun j => S.optNoise a τ j
        - S.optNoise a T j) T
      ≤ S.value a τ - S.value a T := by
  have hgap := S.cost_eq_value_add_cost_sub (S.optInit_feasible a τ)
    (S.optNoise a τ) T
  -- the τ-optimal pair at horizon `T` costs at most `V_τ` by cost monotonicity
  have hcost_le_val : S.cost a (S.optInit a τ)
      (S.optNoise a τ) T ≤ S.value a τ := by
    unfold cost
    have hcost_mono := S.errLQ.cost_mono (S.optInit a τ)
      (S.optNoise a τ) h
    have hcost_at_τ := S.cost_optInit_optNoise a τ
    unfold cost at hcost_at_τ
    linarith
  linarith

/-! ### Stage costs -/

/-- One stage cost `½(‖ω(k)‖²_{Q⁻¹} + ‖C e(k)‖²_{R⁻¹})` of the error system. -/
noncomputable def stageCost (e₀ : Fin n → ℝ) (ω : ℕ → Fin m → ℝ)
    (k : ℕ) : ℝ :=
  (1 / 2) * (quadForm S.errLQ.Qs (S.errLQ.traj e₀ ω k) + quadForm S.errLQ.Ru (ω k))

/-- Each stage cost is nonnegative. -/
lemma stageCost_nonneg (e₀ : Fin n → ℝ) (ω : ℕ → Fin m → ℝ) (k : ℕ) :
    0 ≤ S.stageCost e₀ ω k :=
  mul_nonneg (by norm_num) (S.errLQ.stage_nonneg _ _)

/-- Half the LQ cost over horizon `T` is the sum of the first `T` stage costs. -/
lemma cost_eq_sum_stageCost (e₀ : Fin n → ℝ) (ω : ℕ → Fin m → ℝ) (T : ℕ) :
    (1 / 2) * S.errLQ.cost e₀ ω T = ∑ k ∈ Finset.range T, S.stageCost e₀ ω k := by
  unfold LQSystem.cost stageCost
  rw [Finset.mul_sum]

/-! ### The infinite-horizon cost -/


/-- The infinite-horizon cost `V_∞` of a decision pair: prior penalty
plus the series of stage costs. -/
noncomputable def infCost (a e₀ : Fin n → ℝ) (ω : ℕ → Fin m → ℝ) : ℝ :=
  S.priorPenalty a e₀ + ∑' k, S.stageCost e₀ ω k

end GeneralSystem

end Estimation
