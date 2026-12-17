/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/
import RawLeans.LinearSystems.LQ.Riccati
import RawLeans.Estimation.Riccati.Stabilizing

/-!
# The stabilizing solution of the control Riccati equation and the infinite-horizon value

This file sits next to `LQ/Riccati.lean` and imports the filter-form
uniqueness of `Estimation/Riccati/Stabilizing.lean`.

For `x⁺ = Ax + Bu` with stage cost `x'Qs x + u'Ru u`:

* **Duality.** The control Riccati step is the filter Riccati step of the
  dual data `(Aᵀ, Bᵀ, Qs, Ru)` (`LQSystem.step_eq_riccatiStep`), and at a
  symmetric `P` the filter error map of the dual data is the transposed
  closed loop (`LQSystem.errMap_eq_transpose_acl`).
* **Uniqueness.** Two positive semidefinite fixed points of the Riccati
  step whose closed loops are Schur stable coincide
  (`LQSystem.eq_of_step_eq_of_isSchurStable`), by the filter-form
  uniqueness `Estimation.eq_of_isSchurStable_errMap` on the dual data.
* **The infinite-horizon value.** `LQSystem.infValue x` is the least
  infinite-horizon cost `∑_{k ≥ 0} (x(k)'Qs x(k) + u(k)'Ru u(k))` over the
  input sequences of finite cost (no `½` is carried). At a stabilizing
  fixed point `P` that is the limit of the value iterates it equals
  `x'Px`, attained by the frozen feedback `u = −K(P)x`
  (`LQSystem.isLeast_hasSum_stage`, `LQSystem.infValue_eq_quadForm`).
* **Assembly** (`LQSystem.exists_stabilizing_tendsto_ric`): under
  stabilizability and detectability the value iterates converge to the
  unique stabilizing solution `P`, whose closed loop is Schur, and the
  infinite-horizon value is `x'Px`.
-/

namespace LinearSystems

open Matrix Filter Topology

namespace LQSystem

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (S : LQSystem ι κ)

/-! ### Duality with the filter Riccati equation -/

omit [DecidableEq ι] [DecidableEq κ] in
/-- The filter innovation covariance of the dual data is the control
curvature: `BᵀPB + Ru = Γ(P)`. -/
lemma innovCov_eq_gainΓ (P : Matrix ι ι ℝ) :
    Estimation.innovCov S.Bᵀ S.Ru P = S.gainΓ P := by
  rw [Estimation.innovCov, gainΓ, transpose_transpose, add_comm]

omit [DecidableEq ι] in
/-- **Duality**: the control Riccati step is the filter Riccati step of the
dual data `(Aᵀ, Bᵀ, Qs, Ru)`. -/
theorem step_eq_riccatiStep (P : Matrix ι ι ℝ) :
    S.step P = Estimation.riccatiStep S.Bᵀ S.Ru S.Aᵀ S.Qs P := by
  rw [Estimation.riccatiStep, Estimation.measUpdate, innovCov_eq_gainΓ, step,
    transpose_transpose, transpose_transpose]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  abel

/-- At a symmetric `P` the filter error map of the dual data is the
transposed closed loop: `Aᵀ(1 − PBΓ(P)⁻¹Bᵀ) = (A − BK(P))ᵀ`. -/
theorem errMap_eq_transpose_acl {P : Matrix ι ι ℝ} (hP : Pᵀ = P) :
    Estimation.errMap S.Bᵀ S.Ru S.Aᵀ P = (S.Acl P)ᵀ := by
  rw [Estimation.errMap, Estimation.kalmanGain, innovCov_eq_gainΓ, Acl, gainK,
    transpose_transpose, transpose_sub, transpose_mul, transpose_mul, transpose_mul,
    transpose_mul, transpose_nonsing_inv, S.gainΓ_transpose hP, hP,
    Matrix.mul_sub, Matrix.mul_one, transpose_transpose]
  simp only [Matrix.mul_assoc]

/-! ### Uniqueness of the stabilizing solution -/

/-- **Uniqueness of the stabilizing solution**: two positive semidefinite
solutions of the algebraic Riccati equation `P = step P` whose closed loops
`A − BK(P)` are Schur stable coincide. The filter-form uniqueness on the
dual data. -/
theorem eq_of_step_eq_of_isSchurStable {P P' : Matrix ι ι ℝ}
    (hP : P.PosSemidef) (hP' : P'.PosSemidef)
    (hfix : S.step P = P) (hfix' : S.step P' = P')
    (hS : IsSchurStable (S.Acl P)) (hS' : IsSchurStable (S.Acl P')) :
    P = P' := by
  have hsymm : ∀ {M : Matrix ι ι ℝ}, M.PosSemidef → Mᵀ = M := fun hM =>
    (isHermitian_iff_isSymm.mp hM.1).eq
  refine Estimation.eq_of_isSchurStable_errMap (C := S.Bᵀ) (A := S.Aᵀ) (Qw := S.Qs) S.hRu hP hP'
    ?_ ?_ ?_ ?_
  · rwa [← step_eq_riccatiStep]
  · rwa [← step_eq_riccatiStep]
  · rw [S.errMap_eq_transpose_acl (hsymm hP)]
    exact hS.transpose
  · rw [S.errMap_eq_transpose_acl (hsymm hP')]
    exact hS'.transpose

/-! ### The infinite-horizon value -/

omit [DecidableEq ι] [DecidableEq κ] in
/-- The quadratic form is continuous in the vector. -/
private lemma continuous_quadForm (M : Matrix ι ι ℝ) :
    Continuous fun v : ι → ℝ => quadForm M v :=
  continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)

omit [DecidableEq ι] [DecidableEq κ] in
/-- The quadratic form is continuous in the matrix. -/
private lemma continuous_quadForm_matrix (x : ι → ℝ) :
    Continuous fun M : Matrix ι ι ℝ => quadForm M x :=
  continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)

/-- The infinite-horizon value `V_∞(x)`: the infimum of the infinite-horizon
costs `∑_{k ≥ 0} (x(k)'Qs x(k) + u(k)'Ru u(k))` over the input sequences for
which the series converges. -/
noncomputable def infValue (x : ι → ℝ) : ℝ :=
  sInf {c | ∃ u : ℕ → κ → ℝ,
    HasSum (fun k => quadForm S.Qs (S.traj x u k) + quadForm S.Ru (u k)) c}

omit [DecidableEq ι] in
/-- The partial sums of a convergent cost series are its finite-horizon
costs, so every finite infinite-horizon cost dominates the value iterate
of every horizon. -/
private lemma quadForm_ric_le_of_hasSum {x : ι → ℝ} {u : ℕ → κ → ℝ} {c : ℝ}
    (hc : HasSum (fun k => quadForm S.Qs (S.traj x u k) + quadForm S.Ru (u k)) c)
    (T : ℕ) : quadForm (S.ric T) x ≤ c :=
  (S.quadForm_ric_le_cost x u T).trans
    (sum_le_hasSum (Finset.range T) (fun _ _ => S.stage_nonneg _ _) hc)

/-- **The infinite-horizon value is attained at `x'Px`**: at a positive
semidefinite solution `P` of the algebraic Riccati equation that is the
limit of the value iterates and has a Schur closed loop, `x'Px` is the least
infinite-horizon cost from `x`. Every convergent cost series dominates each
`x'P_T x`, hence the limit `x'Px`; the frozen feedback `u(k) = −K(P)x(k)`
costs `x'Px − x(T)'Px(T)` up to `T`, and `x(T) → 0`. -/
theorem isLeast_hasSum_stage {P : Matrix ι ι ℝ} (hP : P.PosSemidef) (hfix : S.step P = P)
    (hS : IsSchurStable (S.Acl P)) (htend : Tendsto (fun T => S.ric T) atTop (𝓝 P))
    (x : ι → ℝ) :
    IsLeast {c | ∃ u : ℕ → κ → ℝ,
      HasSum (fun k => quadForm S.Qs (S.traj x u k) + quadForm S.Ru (u k)) c}
      (quadForm P x) := by
  refine ⟨⟨fun j => -(S.gainK P *ᵥ (S.Acl P ^ j *ᵥ x)), ?_⟩, ?_⟩
  · -- the frozen feedback: telescoped partial sums tend to `x'Px`
    rw [hasSum_iff_tendsto_nat_of_nonneg fun k => S.stage_nonneg _ _]
    have hcost : ∀ T, ∑ k ∈ Finset.range T,
        (quadForm S.Qs (S.traj x (fun j => -(S.gainK P *ᵥ (S.Acl P ^ j *ᵥ x))) k)
          + quadForm S.Ru (-(S.gainK P *ᵥ (S.Acl P ^ k *ᵥ x))))
        = quadForm P x - quadForm P (S.Acl P ^ T *ᵥ x) :=
      S.cost_fixedGain hP hfix x
    simp only [hcost]
    -- the closed-loop state decays, so its terminal value vanishes
    obtain ⟨c, ρ, _, hρ0, hρ1, hpow⟩ := hS.exists_norm_pow_mulVec_le
    have hstate : Tendsto (fun T => S.Acl P ^ T *ᵥ x) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun T => hpow T x) ?_
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).const_mul c).mul_const ‖x‖
    have hterminal := ((continuous_quadForm P).tendsto 0).comp hstate
    rw [Function.comp_def, quadForm_zero_right] at hterminal
    simpa using tendsto_const_nhds.sub hterminal
  · -- every convergent cost series is at least `x'Px`
    rintro c ⟨u, hc⟩
    exact le_of_tendsto' (((continuous_quadForm_matrix x).tendsto P).comp htend)
      (S.quadForm_ric_le_of_hasSum hc)

/-- **The infinite-horizon value is `x'Px`**, under the hypotheses of
`isLeast_hasSum_stage`. -/
theorem infValue_eq_quadForm {P : Matrix ι ι ℝ} (hP : P.PosSemidef) (hfix : S.step P = P)
    (hS : IsSchurStable (S.Acl P)) (htend : Tendsto (fun T => S.ric T) atTop (𝓝 P))
    (x : ι → ℝ) : S.infValue x = quadForm P x :=
  (S.isLeast_hasSum_stage hP hfix hS htend x).csInf_eq

/-! ### Assembly -/

/-- **The discrete-time infinite-horizon LQR**: under stabilizability of
`(A, B)` and detectability of the state penalty, the value iterates
`P_T = ric T` converge to a positive semidefinite solution `P` of the
algebraic Riccati equation whose closed loop `A − BK(P)` is Schur stable;
`P` is the unique positive semidefinite solution with a Schur closed loop,
and the infinite-horizon value is `V_∞(x) = x'Px`. -/
theorem exists_stabilizing_tendsto_ric (hstab : S.IsStabilizable) (hdet : S.IsDetectable) :
    ∃ P : Matrix ι ι ℝ, P.PosSemidef ∧ S.step P = P ∧ IsSchurStable (S.Acl P) ∧
      Tendsto (fun T => S.ric T) atTop (𝓝 P) ∧
      (∀ P' : Matrix ι ι ℝ, P'.PosSemidef → S.step P' = P' → IsSchurStable (S.Acl P') →
        P' = P) ∧
      ∀ x, S.infValue x = quadForm P x := by
  obtain ⟨P, hP, hfix, hS, htend, -⟩ := S.exists_tendsto_ric hstab hdet
  exact ⟨P, hP, hfix, hS, htend,
    fun P' hP' hfix' hS' => S.eq_of_step_eq_of_isSchurStable hP' hP hfix' hfix hS' hS,
    S.infValue_eq_quadForm hP hfix hS htend⟩

end LQSystem

/-- The scalar problem `x⁺ = u`, stage cost `x² + u²`: the Riccati step is
`P ↦ 1` (the input cancels the state in one step), so `P = 1` solves the
algebraic Riccati equation. -/
example : (⟨0, 1, 1, 1, .one, .one⟩ : LQSystem (Fin 1) (Fin 1)).step 1 = 1 := by
  simp [LQSystem.step]

end LinearSystems
