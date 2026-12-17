import RawLeans.Estimation.KalmanFilter

/-!
# Stability of the optimal estimator

Global asymptotic stability of the full-information estimator of a
`GeneralSystem`, stated on the optimal terminal error `x̂(T|T) − x(T)` as
a function of the prior mismatch `a = x(0) − x̄₀`:

* `IsGAS`: a class-`KL` bound in the Euclidean norm;
* `IsGASsigma`: the linear-rate (σ) form, equivalent by homogeneity of the
  optimizer (`isGAS_iff_isGASsigma`);
* `IsGASsup`: the σ-form in the sup norm (`isGASsigma_iff_isGASsup`);
* `IsGASkl`: the product `KL` form `β(r, k) = α(k)·r` with `α` antitone
  (`isGAS_iff_isGASkl`);
* `IsGASkf`: the σ-form for the error `M(k)a` of the time-varying Kalman
  filter;
* `IsGES`: global exponential stability, which implies GAS
  (`IsGES.isGAS`).
-/

namespace Estimation

open Matrix LinearSystems Filter

open scoped Matrix.Norms.Operator

namespace GeneralSystem

variable {n m p : ℕ} (S : GeneralSystem n m p)

/-- A one-state system with no dynamics, no noise input and an exact prior
(`A = G = C = Σ₀ = 0`, unit weights). The optimal terminal error is the prior
mismatch at time `0` and zero afterwards, so every stability notion below
holds for it. -/
private noncomputable def exactPriorSystem : GeneralSystem 1 1 1 where
  A := 0
  G := 0
  C := 0
  Sig0 := 0
  Qi := 1
  Ri := 1
  hSig0 := PosSemidef.zero
  hQi := PosDef.one
  hRi := PosDef.one

/-- With an exact prior the optimal initial error is the prior mismatch, and
with no dynamics the error vanishes after one step. -/
private lemma exactPriorSystem_optTerm (a : Fin 1 → ℝ) (T : ℕ) :
    exactPriorSystem.optTerm a T = if T = 0 then a else 0 := by
  rcases T with _ | T
  · have hfeas := exactPriorSystem.optInit_feasible a 0
    have hdot := hfeas (exactPriorSystem.optInit a 0 - a) (zero_mulVec _)
    simpa [optTerm, sub_eq_zero] using dotProduct_self_eq_zero.mp hdot
  · simp [optTerm, LQSystem.traj_succ, errLQ, exactPriorSystem]

/-- Global asymptotic stability of the optimal estimator: there is a
class-`KL` function `β` with `‖x(k) − x̂(k)‖₂ ≤ β(‖x(0) − x̄₀‖₂, k)`, in the
Euclidean norm `norm₂`. -/
def IsGAS : Prop :=
  ∃ β : KLFun, ∀ (k : ℕ) (a : Fin n → ℝ),
    norm₂ (S.optTerm a k) ≤ β (norm₂ a) k

/-- The σ-form of GAS: a rate `σ(k) → 0` with
`‖x(k) − x̂(k)‖₂ ≤ σ(k)‖x(0) − x̄₀‖₂`. -/
def IsGASsigma : Prop :=
  ∃ σ : ℕ → ℝ, Tendsto σ atTop (nhds 0) ∧
    ∀ (T : ℕ) (a : Fin n → ℝ), norm₂ (S.optTerm a T) ≤ σ T * norm₂ a

/-- GAS is equivalent to its σ-form: the optimizer is linear in the prior
mismatch, so the `KL` function may be taken as `β(r, k) = σ(k)·r`. -/
theorem isGAS_iff_isGASsigma : S.IsGAS ↔ S.IsGASsigma := by
  have optTerm_zero : ∀ (T : ℕ), S.optTerm (0 : Fin n → ℝ) T = 0 := by
    intro T
    have hzero := S.optTerm_smul 0 0 T
    simpa using hzero
  constructor
  · -- GAS ⇒ σ-form: take `σ(k) = β(1, k)` and normalize `a` to unit norm.
    rintro ⟨β, hβ⟩
    refine ⟨fun k => (β : ℝ → ℕ → ℝ) 1 k,
      β.tendsto_zero' 1 one_pos.le, ?_⟩
    intro T a
    by_cases ha : a = 0
    · subst ha
      rw [optTerm_zero, norm₂_zero, mul_zero]
    · have hnorm : 0 < norm₂ a := norm₂_pos_iff.mpr ha
      -- Homogeneity: pull the norm out and apply β at the unit vector.
      have hopt_scaled : S.optTerm a T = norm₂ a • S.optTerm ((norm₂ a)⁻¹ • a) T := by
        rw [← S.optTerm_smul, smul_smul,
          mul_inv_cancel₀ hnorm.ne', one_smul]
      have hunit : norm₂ ((norm₂ a)⁻¹ • a) = 1 := by
        rw [norm₂_smul, abs_of_pos (inv_pos.mpr hnorm),
          inv_mul_cancel₀ hnorm.ne']
      have hβ_unit := hβ T ((norm₂ a)⁻¹ • a)
      rw [hunit] at hβ_unit
      rw [hopt_scaled, norm₂_smul, abs_of_pos hnorm]
      calc norm₂ a * norm₂ (S.optTerm ((norm₂ a)⁻¹ • a) T)
          ≤ norm₂ a * (β : ℝ → ℕ → ℝ) 1 T :=
            mul_le_mul_of_nonneg_left hβ_unit hnorm.le
        _ = (β : ℝ → ℕ → ℝ) 1 T * norm₂ a := mul_comm _ _
  · -- σ-form ⇒ GAS: majorize σ by an antitone rate α, then `β(r,k) = α(k)·r` works.
    rintro ⟨σ, hσ0, hσb⟩
    obtain ⟨α, hpos, hanti, h0, hle⟩ := exists_antitone_pos_tendsto_zero_le hσ0
    refine ⟨KLFun.ofRate α hpos hanti h0, ?_⟩
    intro k a
    have hσ_bound := hσb k a
    have hα_dominates : σ k * norm₂ a ≤ α k * norm₂ a :=
      mul_le_mul_of_nonneg_right (hle k) (norm₂_nonneg _)
    rw [KLFun.ofRate_apply]
    linarith

private lemma exactPriorSystem_isGASsigma : exactPriorSystem.IsGASsigma := by
  refine ⟨fun T => (1 / 2 : ℝ) ^ T, tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    (by norm_num), fun T a => ?_⟩
  rw [exactPriorSystem_optTerm]
  split_ifs with hT
  · simp [hT]
  · simpa using mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) T) (norm₂_nonneg a)

/-- `IsGASsigma` is satisfiable: the system with an exact prior and no
dynamics. -/
example : exactPriorSystem.IsGASsigma := exactPriorSystem_isGASsigma

/-- `IsGAS` is satisfiable: the system with an exact prior and no dynamics. -/
example : exactPriorSystem.IsGAS :=
  exactPriorSystem.isGAS_iff_isGASsigma.mpr exactPriorSystem_isGASsigma

/-- The σ-form of GAS in the sup norm. -/
def IsGASsup : Prop :=
  ∃ σ : ℕ → ℝ, Tendsto σ atTop (nhds 0) ∧
    ∀ (T : ℕ) (a : Fin n → ℝ), ‖S.optTerm a T‖ ≤ σ T * ‖a‖

/-- The Euclidean and sup-norm σ-forms are equivalent, through
`‖x‖∞ ≤ ‖x‖₂ ≤ √n·‖x‖∞`. -/
theorem isGASsigma_iff_isGASsup : S.IsGASsigma ↔ S.IsGASsup := by
  -- The two norms differ by the constant `c = √n`, so their σ-forms are equivalent.
  set c : ℝ := Real.sqrt (Fintype.card (Fin n) : ℝ)
  have hc_nonneg : 0 ≤ c := Real.sqrt_nonneg _
  have hrate : ∀ σ : ℕ → ℝ, Tendsto σ atTop (nhds 0) →
      Tendsto (fun T => c * max (σ T) 0) atTop (nhds 0) := by
    intro σ hσ0
    have hmax_tends : Tendsto (fun T => max (σ T) 0) atTop (nhds 0) := by
      have := hσ0.max (tendsto_const_nhds (x := (0:ℝ)) (f := atTop (α := ℕ)))
      simpa using this
    simpa using hmax_tends.const_mul c
  constructor
  · -- Euclidean → sup: `‖·‖∞ ≤ ‖·‖₂ ≤ √n·‖·‖∞`.
    rintro ⟨σ, hσ0, hσb⟩
    refine ⟨fun T => c * max (σ T) 0, hrate σ hσ0, fun T a => ?_⟩
    have hsup_le_norm₂ := norm_le_norm₂ (S.optTerm a T)
    have hσ_bound := hσb T a
    have hnorm₂_le_sqrt_sup := norm₂_le_sqrt_card_mul_norm a
    have hσ_le_max : σ T * norm₂ a ≤ max (σ T) 0 * norm₂ a :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (norm₂_nonneg _)
    have hmax_bound : max (σ T) 0 * norm₂ a ≤ max (σ T) 0 * (c * ‖a‖) :=
      mul_le_mul_of_nonneg_left hnorm₂_le_sqrt_sup (le_max_right _ _)
    calc ‖S.optTerm a T‖ ≤ norm₂ (S.optTerm a T) := hsup_le_norm₂
      _ ≤ σ T * norm₂ a := hσ_bound
      _ ≤ max (σ T) 0 * (c * ‖a‖) := hσ_le_max.trans hmax_bound
      _ = c * max (σ T) 0 * ‖a‖ := by ring
  · -- Sup → Euclidean: same conversion the other way.
    rintro ⟨σ, hσ0, hσb⟩
    refine ⟨fun T => c * max (σ T) 0, hrate σ hσ0, fun T a => ?_⟩
    have hnorm₂_le_sqrt_sup := norm₂_le_sqrt_card_mul_norm (S.optTerm a T)
    have hσ_bound := hσb T a
    have hsup_le_norm₂ := norm_le_norm₂ a
    have hσ_le_max : σ T * ‖a‖ ≤ max (σ T) 0 * ‖a‖ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    have hmax_bound : max (σ T) 0 * ‖a‖ ≤ max (σ T) 0 * norm₂ a :=
      mul_le_mul_of_nonneg_left hsup_le_norm₂ (le_max_right _ _)
    calc norm₂ (S.optTerm a T) ≤ c * ‖S.optTerm a T‖ := hnorm₂_le_sqrt_sup
      _ ≤ c * (σ T * ‖a‖) := mul_le_mul_of_nonneg_left hσ_bound hc_nonneg
      _ ≤ c * (max (σ T) 0 * norm₂ a) :=
          mul_le_mul_of_nonneg_left (hσ_le_max.trans hmax_bound) hc_nonneg
      _ = c * max (σ T) 0 * norm₂ a := by ring

/-- `IsGASsup` is satisfiable: the system with an exact prior and no
dynamics. -/
example : exactPriorSystem.IsGASsup :=
  exactPriorSystem.isGASsigma_iff_isGASsup.mp exactPriorSystem_isGASsigma

/-- The `KL`-form of GAS with an antitone rate: `β(r,k) = α(k)·r` for an
`L`-function `α`. -/
def IsGASkl : Prop :=
  ∃ α : ℕ → ℝ, Antitone α ∧ Tendsto α atTop (nhds 0) ∧
    ∀ (k : ℕ) (a : Fin n → ℝ), norm₂ (S.optTerm a k) ≤ α k * norm₂ a

/-- The `σ`-form and the monotone-`KL` form of GAS agree (monotonize
the rate by tail suprema). -/
theorem isGAS_iff_isGASkl : S.IsGAS ↔ S.IsGASkl := by
  rw [S.isGAS_iff_isGASsigma]
  constructor
  · rintro ⟨σ, hσ0, hσb⟩
    -- monotonize: majorize σ by an antitone positive rate via tail suprema
    obtain ⟨α, _hpos, hanti, hα0, hle⟩ := exists_antitone_pos_tendsto_zero_le hσ0
    refine ⟨α, hanti, hα0, fun k a => ?_⟩
    -- bound: `‖x̂(k)‖ ≤ σ(k)·‖a‖ ≤ α(k)·‖a‖`
    have hσ_bound := hσb k a
    have hα_dominates : σ k * norm₂ a ≤ α k * norm₂ a :=
      mul_le_mul_of_nonneg_right (hle k) (norm₂_nonneg a)
    linarith
  · rintro ⟨α, _hanti, hα0, hαb⟩
    exact ⟨α, hα0, fun T a => hαb T a⟩

/-- `IsGASkl` is satisfiable: the system with an exact prior and no
dynamics. -/
example : exactPriorSystem.IsGASkl :=
  exactPriorSystem.isGAS_iff_isGASkl.mp
    (exactPriorSystem.isGAS_iff_isGASsigma.mpr exactPriorSystem_isGASsigma)

/-- GAS of the time-varying Kalman filter: the σ-form for the recursive
filter error `ê(k) = M(k)ê(0)`. -/
def IsGASkf : Prop :=
  ∃ σ : ℕ → ℝ, Filter.Tendsto σ Filter.atTop (nhds 0) ∧
    ∀ (T : ℕ) (a : Fin n → ℝ), norm₂ (S.kfErrTrans T *ᵥ a) ≤ σ T * norm₂ a

/-- `IsGASkf` is satisfiable: for the system with no dynamics the filter
error transition vanishes after one step. -/
example : exactPriorSystem.IsGASkf := by
  have hM : ∀ T, exactPriorSystem.kfErrTrans T = if T = 0 then 1 else 0 := by
    rintro (_ | T)
    · rfl
    · simp [kfErrTrans_succ, errF, kfGain, exactPriorSystem]
  refine ⟨fun T => (1 / 2 : ℝ) ^ T, tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    (by norm_num), fun T a => ?_⟩
  rw [hM]
  split_ifs with hT
  · simp [hT]
  · simpa using mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) T) (norm₂_nonneg a)

/-- Global exponential stability of the optimal estimator, in the sup
norm. -/
def IsGES : Prop :=
  ∃ c ρ : ℝ, 0 < c ∧ 0 < ρ ∧ ρ < 1 ∧
    ∀ (T : ℕ) (a : Fin n → ℝ), ‖S.optTerm a T‖ ≤ c * ρ ^ T * ‖a‖

/-- `IsGES` is satisfiable: the system with an exact prior and no dynamics,
with `c = 1` and `ρ = 1/2`. -/
example : exactPriorSystem.IsGES := by
  refine ⟨1, 1 / 2, one_pos, by norm_num, by norm_num, fun T a => ?_⟩
  rw [exactPriorSystem_optTerm]
  split_ifs with hT
  · simp [hT]
  · simp

/-- Exponential stability implies asymptotic stability. -/
theorem IsGES.isGAS {S : GeneralSystem n m p} (h : S.IsGES) :
    S.IsGAS := by
  obtain ⟨c, ρ, hc, hρ0, hρ1, hb⟩ := h
  rw [S.isGAS_iff_isGASsigma, S.isGASsigma_iff_isGASsup]
  refine ⟨fun T => c * ρ ^ T, ?_, hb⟩
  have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1
  have h2 := h1.const_mul c
  simpa using h2

end GeneralSystem

end Estimation
