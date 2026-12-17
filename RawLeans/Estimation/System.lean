/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import RawLeans.Matrix.SumBlocks
import RawLeans.LinearSystems.LQ.Basic
import RawLeans.Matrix.Pseudoinverse
import RawLeans.LinearSystems.Detectability
import RawLeans.LinearSystems.Reachability
import RawLeans.Matrix.StableSplit
import RawLeans.Matrix.SpectralSupport
import RawLeans.LinearSystems.Stability.ComparisonFunctions
import RawLeans.Matrix.EigenBounds
import RawLeans.Matrix.EuclideanNorm
import RawLeans.Estimation.Riccati.Similarity

/-!
# The full-information estimation problem

`GeneralSystem n m p` holds the data of the full-information estimation
problem for `x(k+1) = A x(k) + G w(k)`, `y(k) = C x(k) + v(k)`: the prior
variance `Σ₀ ⪰ 0` and the noise weights `Q⁻¹, R⁻¹ ≻ 0`. In the error
coordinates `e = x − x̂` and with prior mismatch `a = x(0) − x̄₀`, the
horizon-`T` problem minimizes

  `½‖e(0) − a‖²_{Σ₀†} + ½ Σ_{k<T} (‖ω(k)‖²_{Q⁻¹} + ‖C e(k)‖²_{R⁻¹})`

over initial errors with `e(0) − a` in the range of `Σ₀` (`Feasible`).

Main results:

* `exists_isMinOn_cost`: the minimum exists (the cost is continuous and
  coercive in the coordinates `(α₁, ω̄_T)` of the range of `Σ₀`); `value`
  and the optimizer `optInit`, `optNoise`, `optTerm` are defined from it;
* `eq_opt_of_cost_eq_value`: the minimizer is unique. In the stacked
  decision `z = (α₁, ω̄_T)` the cost is `½z'Hz + d'z + f` with `H ≻ 0`
  (`stackCost_eq`, `stackHess_posDef`), and `stackOpt = −H⁻¹d` is the
  unique minimizer (`stack_eq_stackOpt_of_min`);
* `optTerm_smul`: the optimizer is linear in the prior mismatch.

The file closes with the standing conditions on `(A, G, C, Σ₀)`:
detectability of `(A, C)` (`IsDetectable`), the kernel of `Σ₀` meeting the
unstable, uncontrollable subspace of `(A, G)` only at zero
(`PriorKerDisjointUUC`), and no uncontrollable eigenvalue of `(A, G)` on the
unit circle (`NoUnitCircleUncontrollable`). Stability of the optimal
estimator is in `Estimation.Stability`. Further:

* `PriorKerDisjointAUC`: the prior kernel meets the antistable, uncontrollable
  subspace only at zero, implied by `PriorKerDisjointUUC`;
* `GeneralSystem.conj`: the same problem in the state coordinates `x̃ = T x`,
  `(A, G, C, Σ₀) ↦ (T A T⁻¹, T G, C T⁻¹, T Σ₀ Tᵀ)`, under which the standing
  conditions are invariant (`conj_isDetectable_iff`,
  `conj_priorKerDisjointUUC_iff`, `conj_priorKerDisjointAUC_iff`,
  `conj_noUnitCircleUncontrollable_iff`,
  `conj_unitCircleUncontrollableSemisimple_iff`);
* `GeneralSystem.UnitCircleUncontrollableSemisimple`: the uncontrollable
  unit-circle modes of `(A, G)` are semisimple;
* `GeneralSystem.withPrior`: the same problem with another prior.
-/

namespace Estimation

open Matrix LinearSystems Filter

open scoped Matrix.Norms.Operator

/-- The general estimation data: dynamics, noise input, output, prior,
and noise penalties. -/
structure GeneralSystem (n m p : ℕ) where
  /-- State matrix. -/
  A : Matrix (Fin n) (Fin n) ℝ
  /-- Noise input matrix. -/
  G : Matrix (Fin n) (Fin m) ℝ
  /-- Output matrix. -/
  C : Matrix (Fin p) (Fin n) ℝ
  /-- The initial variance `Σ₀`. -/
  Sig0 : Matrix (Fin n) (Fin n) ℝ
  /-- Process-noise penalty `Q⁻¹`. -/
  Qi : Matrix (Fin m) (Fin m) ℝ
  /-- Measurement-noise penalty `R⁻¹`. -/
  Ri : Matrix (Fin p) (Fin p) ℝ
  /-- `Σ₀ ≥ 0`. -/
  hSig0 : Sig0.PosSemidef
  /-- `Q > 0`. -/
  hQi : Qi.PosDef
  /-- `R > 0`. -/
  hRi : Ri.PosDef

namespace GeneralSystem

variable {n m p : ℕ} (S : GeneralSystem n m p)

/-- The LQ problem of the error system: dynamics `e⁺ = A e − G ω`, state
weight `CᵀR⁻¹C` and input weight `Q⁻¹`. The prior does not enter. -/
noncomputable def errLQ : LQSystem (Fin n) (Fin m) where
  A := S.A
  B := -S.G
  Qs := S.Cᵀ * S.Ri * S.C
  Ru := S.Qi
  hQs := by
    have h := S.hRi.posSemidef.mul_mul_conjTranspose_same S.Cᵀ
    rwa [show (S.Cᵀ)ᴴ = S.C from by
      rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose]]
      at h
  hRu := S.hQi

/-- The state matrix of the error LQ system is `A`. -/
lemma errLQ_A_eq : S.errLQ.A = S.A := rfl

/-- The input matrix of the error LQ system is `−G`. -/
lemma errLQ_B_eq : S.errLQ.B = -S.G := rfl

/-- The state weight of the error LQ system is the measurement penalty
`eᵀ Qs e = (C e)ᵀ R⁻¹ (C e)`. -/
lemma quadForm_errLQ_Qs (e : Fin n → ℝ) :
    quadForm S.errLQ.Qs e = quadForm S.Ri (S.C *ᵥ e) := by
  rw [quadForm_mulVec]
  rfl

/-- The prior penalty `½‖e(0) − a‖²_{Σ₀†}`. -/
noncomputable def priorPenalty (a e₀ : Fin n → ℝ) : ℝ :=
  (1 / 2) * quadForm (symmPinv S.hSig0.1) (e₀ - a)

/-- Feasibility of an initial error: `e(0) − a` is orthogonal to the kernel
of `Σ₀`, that is, it lies in the range of `Σ₀` (`feasible_iff_range`). -/
def Feasible (a e₀ : Fin n → ℝ) : Prop :=
  ∀ u : Fin n → ℝ, S.Sig0 *ᵥ u = 0 → u ⬝ᵥ (e₀ - a) = 0

/-- `Feasible` is satisfiable: the initial error `e(0) = a` is feasible. -/
example (a : Fin n → ℝ) : S.Feasible a a := fun u _ => by
  rw [sub_self, dotProduct_zero]

/-- The horizon-`T` cost of a decision pair: the prior penalty plus
`½ Σ_{k<T} (‖ω(k)‖²_{Q⁻¹} + ‖C e(k)‖²_{R⁻¹})`; the LQ layer's `cost` carries
the stage sums without the `½`. -/
noncomputable def cost (a e₀ : Fin n → ℝ) (ω : ℕ → Fin m → ℝ)
    (T : ℕ) : ℝ :=
  S.priorPenalty a e₀ + (1 / 2) * S.errLQ.cost e₀ ω T

/-- The prior penalty is nonnegative. -/
lemma priorPenalty_nonneg (a e₀ : Fin n → ℝ) : 0 ≤ S.priorPenalty a e₀ :=
  mul_nonneg (by norm_num) (S.hSig0.symmPinv.quadForm_nonneg _)

/-- The horizon-`T` cost is nonnegative. -/
lemma cost_nonneg (a e₀ : Fin n → ℝ) (ω : ℕ → Fin m → ℝ) (T : ℕ) :
    0 ≤ S.cost a e₀ ω T := by
  unfold cost
  have hcost_nonneg : (0:ℝ) ≤ S.errLQ.cost e₀ ω T :=
    Finset.sum_nonneg fun k _ => S.errLQ.stage_nonneg _ _
  linarith [S.priorPenalty_nonneg a e₀]

/-- Feasibility in range form: `e(0) − a` lies in the range of `Σ₀`. -/
lemma feasible_iff_range (a e₀ : Fin n → ℝ) :
    S.Feasible a e₀ ↔ ∃ z, e₀ - a = S.Sig0 *ᵥ z :=
  (IsHermitian.mem_range_iff_forall_ker S.hSig0.1 (e₀ - a)).symm

/-- The initial error `e(0) = a` is feasible. -/
lemma feasible_self (a : Fin n → ℝ) : S.Feasible a a := by
  intro u _
  rw [sub_self, dotProduct_zero]

/-- The difference of two feasible initial errors for the same `a` is feasible
for `a = 0`. -/
lemma feasible_sub {a e₀ e₀' : Fin n → ℝ} (h : S.Feasible a e₀)
    (h' : S.Feasible a e₀') : S.Feasible 0 (e₀ - e₀') := by
  intro u hu
  have hdot_e₀ := h u hu
  have hdot_e₀' := h' u hu
  have hrewrite : e₀ - e₀' - 0 = (e₀ - a) - (e₀' - a) := by abel
  rw [hrewrite, dotProduct_sub, hdot_e₀, hdot_e₀', sub_zero]

private lemma feasible_smul {a e₀ : Fin n → ℝ} (c : ℝ) (h : S.Feasible a e₀) :
    S.Feasible (c • a) (c • e₀) := by
  intro u hu
  have hshift : c • e₀ - c • a = c • (e₀ - a) := (smul_sub c e₀ a).symm
  rw [hshift, dotProduct_smul, h u hu, smul_zero]

/-! ### The variational core: the cross term and criticality -/

/-- The first-order cross term of the cost along a decision direction
`(d, δ)`. -/
private noncomputable def crossTerm (a e₀ : Fin n → ℝ) (ω : ℕ → Fin m → ℝ)
    (d : Fin n → ℝ) (δ : ℕ → Fin m → ℝ) (T : ℕ) : ℝ :=
  (1 / 2) * ((e₀ - a) ⬝ᵥ (symmPinv S.hSig0.1 *ᵥ d)
    + S.errLQ.costCross e₀ d ω δ T)

/-- **Quadratic expansion of the cost along a line of decisions.** -/
private theorem cost_add_smul (a e₀ d : Fin n → ℝ) (ω δ : ℕ → Fin m → ℝ)
    (T : ℕ) (t : ℝ) :
    S.cost a (e₀ + t • d) (fun j => ω j + t • δ j) T
      = S.cost a e₀ ω T + 2 * t * S.crossTerm a e₀ ω d δ T
        + t ^ 2 * S.cost 0 d δ T := by
  have priorPen_add_smul :
      S.priorPenalty a (e₀ + t • d)
        = S.priorPenalty a e₀ + t * ((e₀ - a) ⬝ᵥ (symmPinv S.hSig0.1 *ᵥ d))
          + t ^ 2 * S.priorPenalty 0 d := by
    unfold priorPenalty
    have hshift_by_td : e₀ + t • d - a = (e₀ - a) + t • d := by abel
    rw [hshift_by_td, IsHermitian.quadForm_add (symmPinv_isHermitian S.hSig0.1),
      quadForm_smul_right, sub_zero]
    have hdot_scale : (e₀ - a) ⬝ᵥ (symmPinv S.hSig0.1 *ᵥ (t • d))
        = t * ((e₀ - a) ⬝ᵥ (symmPinv S.hSig0.1 *ᵥ d)) := by
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    rw [hdot_scale]
    ring
  unfold cost crossTerm
  rw [priorPen_add_smul, S.errLQ.cost_add_smul e₀ d ω δ T t]
  ring

/-- A critical decision: feasible, with vanishing cross term in every
feasible direction. -/
private def IsCritical (a e₀ : Fin n → ℝ) (ω : ℕ → Fin m → ℝ) (T : ℕ) : Prop :=
  S.Feasible a e₀ ∧ ∀ (d : Fin n → ℝ) (δ : ℕ → Fin m → ℝ),
    S.Feasible 0 d → S.crossTerm a e₀ ω d δ T = 0

/-- A quadratic `2tc + t²D` with `D ≥ 0` that is nonnegative for every `t`
has `c = 0`. -/
private lemma cross_eq_zero_of_nonneg {c D : ℝ} (hD : 0 ≤ D)
    (h : ∀ t : ℝ, 0 ≤ 2 * t * c + t ^ 2 * D) : c = 0 := by
  -- Evaluate the nonnegative quadratic at the near-minimizer `t = -c/(D+1)`.
  have hDpos : (0:ℝ) < D + 1 := by linarith
  have hquad := h (-c / (D + 1))
  have hexpand : 2 * (-c / (D + 1)) * c + (-c / (D + 1)) ^ 2 * D
      = c ^ 2 / (D + 1) * (D / (D + 1) - 2) := by
    field_simp
    ring
  rw [hexpand] at hquad
  -- The bracket is strictly negative and the prefactor nonneg, forcing `c² = 0`.
  have hbracket_neg : D / (D + 1) - 2 < 0 := by
    have hlt_one : D / (D + 1) < 1 := (div_lt_one hDpos).mpr (by linarith)
    linarith
  have hprefactor_nonneg : (0:ℝ) ≤ c ^ 2 / (D + 1) := by positivity
  have hsq_zero : c ^ 2 = 0 := by
    have hquot_zero : c ^ 2 / (D + 1) = 0 := by nlinarith
    field_simp at hquot_zero
    linarith
  exact pow_eq_zero_iff (by norm_num) |>.mp hsq_zero

/-- A critical point is a global minimum over the feasible set. -/
private theorem isMin_of_isCritical {a e₀ : Fin n → ℝ} {ω : ℕ → Fin m → ℝ}
    {T : ℕ} (h : S.IsCritical a e₀ ω T) {e₀' : Fin n → ℝ}
    (hfeas' : S.Feasible a e₀') (ω' : ℕ → Fin m → ℝ) :
    S.cost a e₀ ω T ≤ S.cost a e₀' ω' T := by
  obtain ⟨hfeas, hcrit⟩ := h
  -- Move to the competitor along the feasible direction `d = e₀' − e₀`.
  set d := e₀' - e₀ with hd
  set δ : ℕ → Fin m → ℝ := fun j => ω' j - ω j with hδ
  have hd_feas : S.Feasible 0 d := S.feasible_sub hfeas' hfeas
  have hexpand := S.cost_add_smul a e₀ d ω δ T 1
  have hshift_e₀ : e₀ + (1:ℝ) • d = e₀' := by
    rw [hd, one_smul]; abel
  have hshift_ω : (fun j => ω j + (1:ℝ) • δ j) = ω' := by
    funext j; rw [hδ]; simp
  rw [hshift_e₀, hshift_ω] at hexpand
  -- Cross term vanishes (criticality); quadratic part is nonneg.
  have hcross_zero := hcrit d δ hd_feas
  have hquad_nonneg := S.cost_nonneg 0 d δ T
  rw [hexpand, hcross_zero]
  nlinarith

/-! ### Existence of the minimum: continuity and coercivity in the
`(α₁, ω̄_T)` coordinates, then Weierstrass. -/

/-- Padding a horizon-`T` noise block into a sequence. -/
noncomputable def padCtrl {T : ℕ} (w : Fin T × Fin m → ℝ) :
    ℕ → Fin m → ℝ :=
  fun k => if h : k < T then (fun i => w (⟨k, h⟩, i)) else 0

private lemma padCtrl_lt {T : ℕ} (w : Fin T × Fin m → ℝ) {k : ℕ}
    (hk : k < T) : padCtrl w k = fun i => w (⟨k, hk⟩, i) := by
  unfold padCtrl
  rw [dif_pos hk]

private lemma continuous_mulVecC {a b : Type*} [Fintype b]
    (M : Matrix a b ℝ) : Continuous (fun v : b → ℝ => M *ᵥ v) :=
  M.mulVecLin.continuous_of_finiteDimensional

private lemma continuous_quadFormC {a : Type*} [Fintype a]
    (M : Matrix a a ℝ) : Continuous (fun v : a → ℝ => quadForm M v) := by
  unfold quadForm
  exact continuous_id.dotProduct
    ((continuous_mulVecC M).comp continuous_id)

/-- Continuity of the joint cost `V_T(a + U₁α₁, padCtrl w)` in the
`(α₁, ω̄_T)` coordinates. -/
private lemma jc_continuous (a : Fin n → ℝ) (T : ℕ) :
    Continuous (fun z : ((S.hSig0.1.SuppIdx → ℝ) × (Fin T × Fin m → ℝ)) =>
      S.cost a (a + S.hSig0.1.suppEigenvectors *ᵥ z.1) (padCtrl z.2) T) := by
  -- stage: the state trajectory is continuous in `(α₁, ω̄_T)` at every horizon
  have htraj : ∀ k, Continuous (fun z :
      ((S.hSig0.1.SuppIdx → ℝ) × (Fin T × Fin m → ℝ)) =>
        S.errLQ.traj (a + S.hSig0.1.suppEigenvectors *ᵥ z.1) (padCtrl z.2) k) := by
    intro k
    induction k with
    | zero =>
      simp only [LQSystem.traj_zero]
      exact continuous_const.add
        ((continuous_mulVecC (S.hSig0.1.suppEigenvectors)).comp continuous_fst)
    | succ k ih =>
      simp only [LQSystem.traj_succ]
      refine Continuous.add ((continuous_mulVecC S.errLQ.A).comp ih) ?_
      refine (continuous_mulVecC S.errLQ.B).comp ?_
      by_cases hk : k < T
      · have hpad_at_k : (fun z : ((S.hSig0.1.SuppIdx → ℝ)
            × (Fin T × Fin m → ℝ)) => padCtrl z.2 k)
            = fun z => (fun i => z.2 (⟨k, hk⟩, i)) := by
          funext z
          rw [padCtrl_lt z.2 hk]
        rw [hpad_at_k]
        exact continuous_pi fun i =>
          (continuous_apply ((⟨k, hk⟩ : Fin T), i)).comp continuous_snd
      · have hpad_at_k : (fun z : ((S.hSig0.1.SuppIdx → ℝ)
            × (Fin T × Fin m → ℝ)) => padCtrl z.2 k)
            = fun _ => 0 := by
          funext z
          unfold padCtrl
          rw [dif_neg hk]
        rw [hpad_at_k]
        exact continuous_const
  -- stage: assemble the prior contribution and the stage sum
  unfold cost priorPenalty
  refine Continuous.add (continuous_const.mul ?_) (continuous_const.mul ?_)
  · have hshift : (fun z : ((S.hSig0.1.SuppIdx → ℝ)
        × (Fin T × Fin m → ℝ)) =>
        quadForm (symmPinv S.hSig0.1) (a + S.hSig0.1.suppEigenvectors *ᵥ z.1 - a))
        = fun z => quadForm (symmPinv S.hSig0.1) (S.hSig0.1.suppEigenvectors *ᵥ z.1) := by
      funext z
      congr 1
      abel
    rw [hshift]
    exact (continuous_quadFormC _).comp
      ((continuous_mulVecC (S.hSig0.1.suppEigenvectors)).comp continuous_fst)
  · unfold LQSystem.cost
    refine continuous_finsetSum _ fun k _ => ?_
    refine Continuous.add ?_ ?_
    · exact (continuous_quadFormC _).comp (htraj k)
    · by_cases hk : k < T
      · have hpad_at_k : (fun z : ((S.hSig0.1.SuppIdx → ℝ)
            × (Fin T × Fin m → ℝ)) =>
            quadForm S.errLQ.Ru (padCtrl z.2 k))
            = fun z => quadForm S.errLQ.Ru (fun i => z.2 (⟨k, hk⟩, i))
            := by
          funext z
          rw [padCtrl_lt z.2 hk]
        rw [hpad_at_k]
        exact (continuous_quadFormC _).comp (continuous_pi fun i =>
          (continuous_apply ((⟨k, hk⟩ : Fin T), i)).comp continuous_snd)
      · have hpad_at_k : (fun z : ((S.hSig0.1.SuppIdx → ℝ)
            × (Fin T × Fin m → ℝ)) =>
            quadForm S.errLQ.Ru (padCtrl z.2 k)) = fun _ => 0 := by
          funext z
          unfold padCtrl
          rw [dif_neg hk]
          simp [quadForm]
        rw [hpad_at_k]
        exact continuous_const

/-- Coercivity of the noise block through the stage cost: pick the
sup-norm-attaining coordinate `q`, note that the `q.1`-th padded control
dominates `|z.2 q|`, and dominate that single stage of the sum. -/
private lemma glq_cost_ctrl_lower_bound (a : Fin n → ℝ) (T : ℕ)
    {cR : ℝ} (hcR : 0 < cR)
    (hbR : ∀ v : Fin m → ℝ, cR * ‖v‖ ^ 2 ≤ quadForm S.errLQ.Ru v)
    (z : (S.hSig0.1.SuppIdx → ℝ) × (Fin T × Fin m → ℝ)) :
    cR * ‖z.2‖ ^ 2 ≤ S.errLQ.cost (a + S.hSig0.1.suppEigenvectors *ᵥ z.1) (padCtrl z.2) T := by
  rcases isEmpty_or_nonempty (Fin T × Fin m) with _ | _
  · -- stage: empty horizon — both sides vanish
    have hz2_zero : z.2 = 0 := funext fun q => isEmptyElim q
    rw [hz2_zero, norm_zero]
    rw [show (0:ℝ) ^ 2 = 0 from by ring, mul_zero]
    exact Finset.sum_nonneg fun k _ => S.errLQ.stage_nonneg _ _
  · -- stage: pick a coordinate `q` attaining the sup-norm of the noise block
    obtain ⟨q, hnorm_at_q⟩ : ∃ q : Fin T × Fin m, ‖z.2‖ = |z.2 q| := by
      obtain ⟨q, hq_max⟩ := Finite.exists_max (fun q => |z.2 q|)
      refine ⟨q, le_antisymm ?_ ?_⟩
      · rw [show |z.2 q| = ‖z.2 q‖ from rfl]
        refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_
        intro i
        rw [show ‖z.2 i‖ = |z.2 i| from rfl,
          show ‖z.2 q‖ = |z.2 q| from rfl]
        exact hq_max i
      · rw [show |z.2 q| = ‖z.2 q‖ from rfl]
        exact norm_le_pi_norm z.2 q
    set k0 := q.1
    have hkT : (k0 : ℕ) < T := k0.2
    -- stage: the `k0`-th padded control dominates `|z.2 q|`
    have hpad_ge_q : |z.2 q| ≤ ‖padCtrl z.2 (k0 : ℕ)‖ := by
      rw [padCtrl_lt z.2 hkT]
      have hcoord : z.2 q = z.2 (⟨(k0 : ℕ), hkT⟩, q.2) := by congr 1
      rw [show |z.2 q| = ‖z.2 q‖ from rfl, hcoord]
      exact norm_le_pi_norm (fun i => z.2 (⟨(k0 : ℕ), hkT⟩, i)) q.2
    -- stage: `Q⁻¹` lower bound at stage `k0`, and stage sum ≥ single stage
    have hRu_lower : cR * ‖padCtrl z.2 (k0 : ℕ)‖ ^ 2
        ≤ quadForm S.errLQ.Ru (padCtrl z.2 (k0 : ℕ)) := hbR _
    have hstage_le_cost : quadForm S.errLQ.Ru (padCtrl z.2 (k0 : ℕ))
        ≤ S.errLQ.cost (a + S.hSig0.1.suppEigenvectors *ᵥ z.1) (padCtrl z.2) T := by
      unfold LQSystem.cost
      have hRu_le_stage : quadForm S.errLQ.Ru (padCtrl z.2 (k0 : ℕ))
          ≤ quadForm S.errLQ.Qs (S.errLQ.traj (a + S.hSig0.1.suppEigenvectors *ᵥ z.1)
              (padCtrl z.2) (k0 : ℕ))
            + quadForm S.errLQ.Ru (padCtrl z.2 (k0 : ℕ)) := by
        have := S.errLQ.hQs.quadForm_nonneg
          (S.errLQ.traj (a + S.hSig0.1.suppEigenvectors *ᵥ z.1) (padCtrl z.2) (k0 : ℕ))
        linarith
      refine le_trans hRu_le_stage ?_
      refine Finset.single_le_sum (f := fun k =>
        quadForm S.errLQ.Qs (S.errLQ.traj (a + S.hSig0.1.suppEigenvectors *ᵥ z.1)
          (padCtrl z.2) k)
        + quadForm S.errLQ.Ru (padCtrl z.2 k))
        (fun k _ => S.errLQ.stage_nonneg _ _)
        (Finset.mem_range.mpr hkT)
    have hnorm_sq_le : ‖z.2‖ ^ 2 ≤ ‖padCtrl z.2 (k0 : ℕ)‖ ^ 2 := by
      rw [hnorm_at_q]
      have := abs_nonneg (z.2 q)
      nlinarith [hpad_ge_q]
    nlinarith [hRu_lower, hstage_le_cost, hcR]

/-- `U₁`-parameterized points satisfy the prior feasibility constraint:
`U₁α₁ ⟂ ker Σ₀` because `U₁ᵀU₂ = 0`. -/
private lemma feasible_U₁_param (a : Fin n → ℝ) (v : S.hSig0.1.SuppIdx → ℝ) :
    S.Feasible a (a + S.hSig0.1.suppEigenvectors *ᵥ v) := by
  intro u hu
  obtain ⟨w, rfl⟩ := (IsHermitian.mulVec_eq_zero_iff_exists_kerEigenvectors S.hSig0.1 u).mp hu
  have hshift : a + S.hSig0.1.suppEigenvectors *ᵥ v - a = S.hSig0.1.suppEigenvectors *ᵥ v := by abel
  rw [hshift, dotProduct_mulVec_eq, Matrix.mulVec_mulVec,
    IsHermitian.suppEigenvectors_transpose_mul_kerEigenvectors,
    Matrix.zero_mulVec, zero_dotProduct]

/-- **Existence of the joint minimum**: the cost is continuous and
radially unbounded in the `(α₁, ω̄_T)` coordinates, so Weierstrass
applies. -/
theorem exists_isMinOn_cost (a : Fin n → ℝ) (T : ℕ) :
    ∃ q : (Fin n → ℝ) × (ℕ → Fin m → ℝ), S.Feasible a q.1 ∧
      ∀ (e₀ : Fin n → ℝ) (ω : ℕ → Fin m → ℝ), S.Feasible a e₀ →
        S.cost a q.1 q.2 T ≤ S.cost a e₀ ω T := by
  classical
  set U1 := S.hSig0.1.suppEigenvectors with hU1
  -- the finite-coordinate joint cost
  set jc : ((S.hSig0.1.SuppIdx → ℝ) × (Fin T × Fin m → ℝ)) → ℝ :=
    fun z => S.cost a (a + U1 *ᵥ z.1) (padCtrl z.2) T with hjc
  -- feasibility of every parameterized point
  have hfeasParam := S.feasible_U₁_param a
  -- stage: continuity of the joint cost
  have hcont : Continuous jc := by
    rw [hjc]; exact S.jc_continuous a T
  -- stage: coercivity in the joint coordinates
  obtain ⟨cS, hcS, hbS⟩ :=
    (PosSemidef.posDef_suppEigenvalueMatrixInv S.hSig0).exists_le_quadForm
  obtain ⟨cR, hcR, hbR⟩ := S.hQi.exists_le_quadForm
  set cmin := min cS cR / 2 with hcmin
  have hcmin0 : 0 < cmin := div_pos (lt_min hcS hcR) two_pos
  have hprior : ∀ z : ((S.hSig0.1.SuppIdx → ℝ)
      × (Fin T × Fin m → ℝ)),
      cS / 2 * ‖z.1‖ ^ 2 ≤ S.priorPenalty a (a + U1 *ᵥ z.1) := by
    intro z
    unfold priorPenalty
    have hshift : a + U1 *ᵥ z.1 - a = U1 *ᵥ z.1 := by abel
    rw [hshift, hU1, IsHermitian.quadForm_symmPinv_suppEigenvectors_mulVec]
    linarith [hbS z.1]
  have hctrl : ∀ z : ((S.hSig0.1.SuppIdx → ℝ)
      × (Fin T × Fin m → ℝ)),
      cR * ‖z.2‖ ^ 2 ≤ S.errLQ.cost (a + U1 *ᵥ z.1) (padCtrl z.2) T :=
    fun z => S.glq_cost_ctrl_lower_bound a T hcR hbR z
  have hcoerc : ∀ z : ((S.hSig0.1.SuppIdx → ℝ)
      × (Fin T × Fin m → ℝ)), cmin * ‖z‖ ^ 2 ≤ jc z := by
    intro z
    -- Combine the prior and control lower bounds; use the larger coordinate.
    have hprior_z := hprior z
    have hctrl_z := hctrl z
    have hjc_expand : jc z = S.priorPenalty a (a + U1 *ᵥ z.1)
        + (1 / 2) * S.errLQ.cost (a + U1 *ᵥ z.1) (padCtrl z.2) T := rfl
    have hcost_nonneg : (0:ℝ) ≤ S.errLQ.cost (a + U1 *ᵥ z.1)
        (padCtrl z.2) T :=
      Finset.sum_nonneg fun k _ => S.errLQ.stage_nonneg _ _
    have hpen_nonneg : (0:ℝ) ≤ S.priorPenalty a (a + U1 *ᵥ z.1) :=
      S.priorPenalty_nonneg _ _
    have hznorm : ‖z‖ = max ‖z.1‖ ‖z.2‖ := rfl
    rcases le_total ‖z.1‖ ‖z.2‖ with hle | hle
    · -- Noise dominates; use `cR/2` on the control block.
      have hznorm_eq : ‖z‖ = ‖z.2‖ := by rw [hznorm, max_eq_right hle]
      rw [hznorm_eq, hjc_expand]
      have hcmin_le : cmin * ‖z.2‖ ^ 2 ≤ cR / 2 * ‖z.2‖ ^ 2 := by
        have := min_le_right cS cR
        rw [hcmin]
        nlinarith [sq_nonneg ‖z.2‖]
      linarith
    · -- Prior dominates; use `cS/2` on the `α₁` block.
      have hznorm_eq : ‖z‖ = ‖z.1‖ := by rw [hznorm, max_eq_left hle]
      rw [hznorm_eq, hjc_expand]
      have hcmin_le : cmin * ‖z.1‖ ^ 2 ≤ cS / 2 * ‖z.1‖ ^ 2 := by
        have := min_le_left cS cR
        rw [hcmin]
        nlinarith [sq_nonneg ‖z.1‖]
      linarith
  -- Weierstrass: `jc → ∞` outside compacts, so a minimizer exists.
  have hcoco : Tendsto jc (cocompact _) atTop := by
    have hquad_cocompact : Tendsto (fun z : ((S.hSig0.1.SuppIdx → ℝ)
        × (Fin T × Fin m → ℝ)) => cmin * ‖z‖ ^ 2) (cocompact _)
        atTop := by
      have hnorm_cocompact := tendsto_norm_cocompact_atTop
        (E := (S.hSig0.1.SuppIdx → ℝ) × (Fin T × Fin m → ℝ))
      have hsq := (tendsto_pow_atTop (n := 2) (by norm_num)).comp hnorm_cocompact
      exact hsq.const_mul_atTop hcmin0
    exact tendsto_atTop_mono hcoerc hquad_cocompact
  obtain ⟨z0, hz0⟩ := hcont.exists_forall_le hcoco
  refine ⟨(a + U1 *ᵥ z0.1, padCtrl z0.2), hfeasParam z0.1, ?_⟩
  intro e₀ ω hfeas
  -- Parameterize the competitor: `α = U₁'(e₀ − a)` recovers `e₀ − a` (feasibility).
  have hrange : ∃ z, e₀ - a = S.Sig0 *ᵥ z :=
    (S.feasible_iff_range a e₀).mp hfeas
  set α : S.hSig0.1.SuppIdx → ℝ := (U1)ᵀ *ᵥ (e₀ - a) with hα
  have hU1α_eq : U1 *ᵥ α = e₀ - a := by
    rw [hα, hU1]
    exact IsHermitian.suppEigenvectors_mulVec_transpose_mulVec_of_mem_range S.hSig0.1 hrange
  have he₀ : e₀ = a + U1 *ᵥ α := by rw [hU1α_eq]; abel
  -- Restrict the competitor noise to the horizon; `padCtrl` re-extends it.
  set w : Fin T × Fin m → ℝ := fun q => ω (q.1 : ℕ) q.2 with hw
  have hωagree : ∀ k < T, padCtrl w k = ω k := by
    intro k hk; rw [padCtrl_lt w hk]
  have hcost_pad_eq : S.cost a e₀ (padCtrl w) T = S.cost a e₀ ω T := by
    unfold cost
    congr 2
    exact S.errLQ.cost_congr e₀ fun j hj => hωagree j hj
  have hjc_at_αw : jc (α, w) = S.cost a e₀ (padCtrl w) T := by
    rw [hjc]; simp only; rw [← he₀]
  calc S.cost a (a + U1 *ᵥ z0.1) (padCtrl z0.2) T
      = jc z0 := rfl
    _ ≤ jc (α, w) := hz0 (α, w)
    _ = S.cost a e₀ ω T := by rw [hjc_at_αw, hcost_pad_eq]

/-! ### The value and the optimizer: the minimum and its (unique)
argmin. -/

/-- The optimal decision pair (choice from `exists_isMinOn_cost`). -/
private noncomputable def optSol (a : Fin n → ℝ) (T : ℕ) :
    (Fin n → ℝ) × (ℕ → Fin m → ℝ) :=
  Classical.choose (S.exists_isMinOn_cost a T)

/-- The optimal initial error `x(0) − x̂(0|T)`. -/
noncomputable def optInit (a : Fin n → ℝ) (T : ℕ) : Fin n → ℝ :=
  (S.optSol a T).1

/-- The optimal noise `ŵ(·|T)`, normalized to `0` beyond the
horizon. -/
noncomputable def optNoise (a : Fin n → ℝ) (T : ℕ) :
    ℕ → Fin m → ℝ :=
  fun k => if k < T then (S.optSol a T).2 k else 0

/-- The optimal initial error is feasible. -/
lemma optInit_feasible (a : Fin n → ℝ) (T : ℕ) :
    S.Feasible a (S.optInit a T) :=
  (Classical.choose_spec (S.exists_isMinOn_cost a T)).1

/-- **The value `V⁰_T`**: the minimum of the problem. -/
noncomputable def value (a : Fin n → ℝ) (T : ℕ) : ℝ :=
  S.cost a (S.optInit a T) (S.optNoise a T) T

/-- Joint optimality: the value is at most the cost of any feasible
pair. -/
theorem value_le_cost {a e₀ : Fin n → ℝ} (hfeas : S.Feasible a e₀)
    (ω : ℕ → Fin m → ℝ) (T : ℕ) :
    S.value a T ≤ S.cost a e₀ ω T := by
  -- Reduce the value to the raw `optSol` pair, then invoke the `Classical.choose_spec` minimum.
  unfold value
  have hoptNoise_eq :
      S.cost a (S.optInit a T) (S.optNoise a T) T
        = S.cost a (S.optSol a T).1 (S.optSol a T).2 T := by
    unfold cost
    congr 2
    refine S.errLQ.cost_congr _ fun j hj => ?_
    unfold optNoise
    rw [if_pos hj]
  rw [hoptNoise_eq]
  exact (Classical.choose_spec (S.exists_isMinOn_cost a T)).2 e₀ ω hfeas

/-- The value is attained by the optimal pair — definitional. -/
theorem cost_optInit_optNoise (a : Fin n → ℝ) (T : ℕ) :
    S.cost a (S.optInit a T) (S.optNoise a T) T = S.value a T := rfl

/-- The optimal value is nonnegative. -/
lemma value_nonneg (a : Fin n → ℝ) (T : ℕ) : 0 ≤ S.value a T :=
  S.cost_nonneg _ _ _ _

/-- Feasibility is closed under adding a feasible direction: `a`-feasibility
of `e₀` and `0`-feasibility of `d` give `a`-feasibility of `e₀ + t • d`. -/
private lemma feasible_add_smul {a e₀ d : Fin n → ℝ} (h : S.Feasible a e₀)
    (hd : S.Feasible 0 d) (t : ℝ) : S.Feasible a (e₀ + t • d) := by
  intro u hu
  have hdot_e₀ := h u hu
  have hdot_d := hd u hu
  rw [sub_zero] at hdot_d
  have hshift : e₀ + t • d - a = (e₀ - a) + t • d := by abel
  rw [hshift, dotProduct_add, hdot_e₀, dotProduct_smul, hdot_d, smul_zero, add_zero]

/-- **First-order optimality**: a feasible minimizer is critical. Along
any feasible direction `(d, δ)`, the quadratic expansion at `t = 0` is
nonnegative, so `cross_eq_zero_of_nonneg` forces the cross term to
vanish. -/
private lemma isCritical_of_isMin {a e₀ : Fin n → ℝ} {ω : ℕ → Fin m → ℝ}
    {T : ℕ} (hfeas : S.Feasible a e₀)
    (hmin : ∀ e₀' (ω' : ℕ → Fin m → ℝ),
      S.Feasible a e₀' → S.cost a e₀ ω T ≤ S.cost a e₀' ω' T) :
    S.IsCritical a e₀ ω T := by
  refine ⟨hfeas, fun d δ hd => ?_⟩
  refine cross_eq_zero_of_nonneg (S.cost_nonneg 0 d δ T) fun t => ?_
  have hcost_le := hmin (e₀ + t • d) (fun j => ω j + t • δ j)
    (S.feasible_add_smul hfeas hd t)
  rw [S.cost_add_smul a e₀ d ω δ T t] at hcost_le
  linarith

/-- The optimal pair is critical: joint optimality gives minimality,
which forces first-order optimality. -/
private theorem opt_isCritical (a : Fin n → ℝ) (T : ℕ) :
    S.IsCritical a (S.optInit a T) (S.optNoise a T) T := by
  refine S.isCritical_of_isMin (S.optInit_feasible a T) ?_
  intro e₀' ω' hfeas'
  rw [S.cost_optInit_optNoise]
  exact S.value_le_cost hfeas' ω' T

/-! ### Linearity of the optimizer in the prior mismatch, from the
linearity of the first-order conditions. -/

private lemma crossTerm_smul (c : ℝ) (a e₀ : Fin n → ℝ) (ω : ℕ → Fin m → ℝ)
    (d : Fin n → ℝ) (δ : ℕ → Fin m → ℝ) (T : ℕ) :
    S.crossTerm (c • a) (c • e₀) (fun j => c • ω j) d δ T
      = c * S.crossTerm a e₀ ω d δ T := by
  unfold crossTerm LQSystem.costCross
  have hshift : c • e₀ - c • a = c • (e₀ - a) := (smul_sub c e₀ a).symm
  rw [hshift, smul_dotProduct]
  have htraj_smul : ∀ k, S.errLQ.traj (c • e₀) (fun j => c • ω j) k
      = c • S.errLQ.traj e₀ ω k :=
    fun k => S.errLQ.traj_smul c e₀ ω k
  have hstage_pointwise : ∀ k ∈ Finset.range T,
      S.errLQ.traj (c • e₀) (fun j => c • ω j) k
          ⬝ᵥ (S.errLQ.Qs *ᵥ S.errLQ.traj d δ k)
        + (c • ω k) ⬝ᵥ (S.errLQ.Ru *ᵥ δ k)
      = c * (S.errLQ.traj e₀ ω k ⬝ᵥ (S.errLQ.Qs *ᵥ S.errLQ.traj d δ k)
          + ω k ⬝ᵥ (S.errLQ.Ru *ᵥ δ k)) := by
    intro k _
    rw [htraj_smul k, smul_dotProduct, smul_dotProduct]
    simp only [smul_eq_mul]
    ring
  rw [Finset.sum_congr rfl hstage_pointwise, ← Finset.mul_sum]
  simp only [smul_eq_mul]
  ring

/-- Additivity of `crossTerm` in the base decision `(a, e₀, ω)`. -/
private lemma crossTerm_add (a a' e₀ e₀' : Fin n → ℝ) (ω ω' : ℕ → Fin m → ℝ)
    (d : Fin n → ℝ) (δ : ℕ → Fin m → ℝ) (T : ℕ) :
    S.crossTerm (a + a') (e₀ + e₀') (fun j => ω j + ω' j) d δ T
      = S.crossTerm a e₀ ω d δ T + S.crossTerm a' e₀' ω' d δ T := by
  unfold crossTerm LQSystem.costCross
  have hshift : e₀ + e₀' - (a + a') = (e₀ - a) + (e₀' - a') := by abel
  rw [hshift, add_dotProduct]
  have htraj_add : ∀ k, S.errLQ.traj (e₀ + e₀') (fun j => ω j + ω' j) k
      = S.errLQ.traj e₀ ω k + S.errLQ.traj e₀' ω' k :=
    fun k => S.errLQ.traj_add e₀ e₀' ω ω' k
  have hstage_pointwise : ∀ k ∈ Finset.range T,
      S.errLQ.traj (e₀ + e₀') (fun j => ω j + ω' j) k
          ⬝ᵥ (S.errLQ.Qs *ᵥ S.errLQ.traj d δ k)
        + (ω k + ω' k) ⬝ᵥ (S.errLQ.Ru *ᵥ δ k)
      = (S.errLQ.traj e₀ ω k ⬝ᵥ (S.errLQ.Qs *ᵥ S.errLQ.traj d δ k)
          + ω k ⬝ᵥ (S.errLQ.Ru *ᵥ δ k))
        + (S.errLQ.traj e₀' ω' k ⬝ᵥ (S.errLQ.Qs *ᵥ S.errLQ.traj d δ k)
          + ω' k ⬝ᵥ (S.errLQ.Ru *ᵥ δ k)) := by
    intro k _
    rw [htraj_add k, add_dotProduct, add_dotProduct]
    ring
  rw [Finset.sum_congr rfl hstage_pointwise, Finset.sum_add_distrib]
  ring

/-- Additivity of `crossTerm` in the direction `(d, δ)`. -/
private lemma crossTerm_add_right (a e₀ : Fin n → ℝ) (ω : ℕ → Fin m → ℝ)
    (d d' : Fin n → ℝ) (δ δ' : ℕ → Fin m → ℝ) (T : ℕ) :
    S.crossTerm a e₀ ω (d + d') (fun j => δ j + δ' j) T
      = S.crossTerm a e₀ ω d δ T + S.crossTerm a e₀ ω d' δ' T := by
  unfold crossTerm LQSystem.costCross
  rw [Matrix.mulVec_add, dotProduct_add]
  have hstage_pointwise : ∀ k ∈ Finset.range T,
      S.errLQ.traj e₀ ω k ⬝ᵥ (S.errLQ.Qs *ᵥ S.errLQ.traj (d + d') (fun j => δ j + δ' j) k)
        + ω k ⬝ᵥ (S.errLQ.Ru *ᵥ (δ k + δ' k))
      = (S.errLQ.traj e₀ ω k ⬝ᵥ (S.errLQ.Qs *ᵥ S.errLQ.traj d δ k)
          + ω k ⬝ᵥ (S.errLQ.Ru *ᵥ δ k))
        + (S.errLQ.traj e₀ ω k ⬝ᵥ (S.errLQ.Qs *ᵥ S.errLQ.traj d' δ' k)
          + ω k ⬝ᵥ (S.errLQ.Ru *ᵥ δ' k)) := by
    intro k _
    rw [S.errLQ.traj_add d d' δ δ' k, Matrix.mulVec_add, dotProduct_add,
      Matrix.mulVec_add, dotProduct_add]
    ring
  rw [Finset.sum_congr rfl hstage_pointwise, Finset.sum_add_distrib]
  ring

/-- Scalar homogeneity of `crossTerm` in the direction `(d, δ)`. -/
private lemma crossTerm_smul_right (c : ℝ) (a e₀ : Fin n → ℝ)
    (ω : ℕ → Fin m → ℝ) (d : Fin n → ℝ) (δ : ℕ → Fin m → ℝ) (T : ℕ) :
    S.crossTerm a e₀ ω (c • d) (fun j => c • δ j) T = c * S.crossTerm a e₀ ω d δ T := by
  unfold crossTerm LQSystem.costCross
  rw [Matrix.mulVec_smul, dotProduct_smul]
  have hstage_pointwise : ∀ k ∈ Finset.range T,
      S.errLQ.traj e₀ ω k ⬝ᵥ (S.errLQ.Qs *ᵥ S.errLQ.traj (c • d) (fun j => c • δ j) k)
        + ω k ⬝ᵥ (S.errLQ.Ru *ᵥ (c • δ k))
      = c * (S.errLQ.traj e₀ ω k ⬝ᵥ (S.errLQ.Qs *ᵥ S.errLQ.traj d δ k)
          + ω k ⬝ᵥ (S.errLQ.Ru *ᵥ δ k)) := by
    intro k _
    rw [S.errLQ.traj_smul c d δ k, Matrix.mulVec_smul, dotProduct_smul,
      Matrix.mulVec_smul, dotProduct_smul]
    simp only [smul_eq_mul]
    ring
  rw [Finset.sum_congr rfl hstage_pointwise, ← Finset.mul_sum]
  simp only [smul_eq_mul]
  ring

/-! ### The stacked decision `z = (α₁, ω̄_T)` and the Hessian `H_T`

With `e(0) − a = U₁α₁` (feasibility kills the kernel coordinates) and
`z = (α₁, ω̄_T)`, the cost is `V_T(z) = ½z'H_Tz + d_T'z + f_T` with `H_T ≻ 0`;
the minimum of a positive definite quadratic then gives the exact gap
`V_T(z) = V_T(ẑ_T) + ½‖z − ẑ_T‖²_{H_T}` and the uniqueness of the minimizer.
Here `H_T` is obtained by polarizing the second-order part of `V_T`, the
zero-prior deviation cost: a block-diagonal `diag(Σ̃₀⁻¹, Q⁻¹, …)` part, which
is positive definite, plus a positive semidefinite output part. -/

section Stacked



/-- The stacked decision index: the `α₁` coordinates and the horizon-`T`
noise block. -/
abbrev StackIdx (T : ℕ) : Type := S.hSig0.1.SuppIdx ⊕ (Fin T × Fin m)

variable (T : ℕ)

/-- The initial-error deviation `U₁α₁` a stacked decision encodes. -/
noncomputable def stackE (z : S.StackIdx T → ℝ) : Fin n → ℝ :=
  S.hSig0.1.suppEigenvectors *ᵥ fun i => z (Sum.inl i)

/-- The noise sequence a stacked decision encodes (zero beyond the horizon). -/
noncomputable def stackW (z : S.StackIdx T → ℝ) : ℕ → Fin m → ℝ :=
  padCtrl fun q => z (Sum.inr q)

private lemma stackE_add (z z' : S.StackIdx T → ℝ) :
    S.stackE T (z + z') = S.stackE T z + S.stackE T z' := by
  unfold stackE
  rw [← Matrix.mulVec_add]
  rfl

private lemma stackE_smul (c : ℝ) (z : S.StackIdx T → ℝ) :
    S.stackE T (c • z) = c • S.stackE T z := by
  unfold stackE
  rw [← Matrix.mulVec_smul]
  rfl

private lemma stackW_add (z z' : S.StackIdx T → ℝ) (k : ℕ) :
    S.stackW T (z + z') k = S.stackW T z k + S.stackW T z' k := by
  unfold stackW padCtrl
  split_ifs
  · rfl
  · simp

private lemma stackW_smul (c : ℝ) (z : S.StackIdx T → ℝ) (k : ℕ) :
    S.stackW T (c • z) k = c • S.stackW T z k := by
  unfold stackW padCtrl
  split_ifs
  · rfl
  · simp

/-- Every feasible pair is a stacked decision on the horizon:
`α₁ = U₁'(χ(0) − x̄₀)`, `ω̄_T` the horizon block of `ω`. -/
lemma exists_stack_of_feasible {a e₀ : Fin n → ℝ} (hfeas : S.Feasible a e₀)
    (ω : ℕ → Fin m → ℝ) :
    ∃ z : S.StackIdx T → ℝ, e₀ = a + S.stackE T z ∧ ∀ k < T, S.stackW T z k = ω k := by
  refine ⟨Sum.elim ((S.hSig0.1.suppEigenvectors)ᵀ *ᵥ (e₀ - a)) (fun q => ω (q.1 : ℕ) q.2), ?_, ?_⟩
  · have hrange := (S.feasible_iff_range a e₀).mp hfeas
    have hback :
        S.hSig0.1.suppEigenvectors *ᵥ ((S.hSig0.1.suppEigenvectors)ᵀ *ᵥ (e₀ - a)) = e₀ - a :=
      IsHermitian.suppEigenvectors_mulVec_transpose_mulVec_of_mem_range S.hSig0.1 hrange
    unfold stackE
    rw [show (fun i => Sum.elim ((S.hSig0.1.suppEigenvectors)ᵀ *ᵥ (e₀ - a))
        (fun q : Fin T × Fin m => ω (q.1 : ℕ) q.2) (Sum.inl i))
        = (S.hSig0.1.suppEigenvectors)ᵀ *ᵥ (e₀ - a) from rfl, hback]
    abel
  · intro k hk
    unfold stackW
    rw [padCtrl_lt _ hk]
    rfl

/-! #### The second-order part and its polarization -/

/-- The second-order part of the cost: the zero-prior cost of the deviation
`z` encodes — `‖α₁‖²_{Σ̃₀⁻¹} + Σ(‖ω‖²_{Q⁻¹} + ‖ν‖²_{R⁻¹})`. -/
noncomputable def stackQ (z : S.StackIdx T → ℝ) : ℝ :=
  S.cost 0 (S.stackE T z) (S.stackW T z) T

/-- The cost's symmetric bilinear form (the polarization of `stackQ`). -/
private noncomputable def stackB (z z' : S.StackIdx T → ℝ) : ℝ :=
  S.crossTerm 0 (S.stackE T z) (S.stackW T z) (S.stackE T z') (S.stackW T z') T

private lemma stackB_smul_left (c : ℝ) (z z' : S.StackIdx T → ℝ) :
    S.stackB T (c • z) z' = c * S.stackB T z z' := by
  unfold stackB
  rw [S.stackE_smul]
  have hw : S.stackW T (c • z) = fun j => c • S.stackW T z j :=
    funext fun j => S.stackW_smul T c z j
  rw [hw]
  have h := S.crossTerm_smul c 0 (S.stackE T z) (S.stackW T z) (S.stackE T z')
    (S.stackW T z') T
  rwa [smul_zero] at h

private lemma stackB_comm (z z' : S.StackIdx T → ℝ) : S.stackB T z z' = S.stackB T z' z := by
  unfold stackB crossTerm LQSystem.costCross
  simp only [sub_zero]
  rw [IsHermitian.dotProduct_mulVec_comm (symmPinv_isHermitian S.hSig0.1)]
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [IsHermitian.dotProduct_mulVec_comm S.errLQ.hQs.1,
    IsHermitian.dotProduct_mulVec_comm S.errLQ.hRu.1]

private lemma stackB_zero_left (z' : S.StackIdx T → ℝ) : S.stackB T 0 z' = 0 := by
  have h := S.stackB_smul_left T (0:ℝ) (0 : S.StackIdx T → ℝ) z'
  simpa using h

private lemma stackB_add_left (z₁ z₂ z' : S.StackIdx T → ℝ) :
    S.stackB T (z₁ + z₂) z' = S.stackB T z₁ z' + S.stackB T z₂ z' := by
  unfold stackB
  rw [S.stackE_add]
  have hw : S.stackW T (z₁ + z₂) = fun j => S.stackW T z₁ j + S.stackW T z₂ j :=
    funext fun j => S.stackW_add T z₁ z₂ j
  rw [hw]
  have h := S.crossTerm_add 0 0 (S.stackE T z₁) (S.stackE T z₂) (S.stackW T z₁)
    (S.stackW T z₂) (S.stackE T z') (S.stackW T z') T
  rwa [add_zero] at h

private lemma stackB_sum_left {ι' : Type*} (s : Finset ι') (f : ι' → S.StackIdx T → ℝ)
    (z' : S.StackIdx T → ℝ) :
    S.stackB T (∑ i ∈ s, f i) z' = ∑ i ∈ s, S.stackB T (f i) z' := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [S.stackB_zero_left]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, S.stackB_add_left, ih]

/-- Scalar homogeneity of `stackB` in the second slot, via commutativity. -/
private lemma stackB_smul_right (c : ℝ) (z z' : S.StackIdx T → ℝ) :
    S.stackB T z (c • z') = c * S.stackB T z z' := by
  rw [S.stackB_comm T z (c • z'), S.stackB_smul_left, S.stackB_comm T z' z]

/-- The diagonal of `stackB` is the second-order part `stackQ`. -/
private lemma stackB_self (z : S.StackIdx T → ℝ) : S.stackB T z z = S.stackQ T z := by
  unfold stackB stackQ crossTerm cost priorPenalty LQSystem.costCross LQSystem.cost quadForm
  simp only [sub_zero]
  ring

/-- Additivity of `stackB` in the second slot over finite sums, via commutativity. -/
private lemma stackB_sum_right (s : Finset (S.StackIdx T)) (z : S.StackIdx T → ℝ)
    (f : S.StackIdx T → S.StackIdx T → ℝ) :
    S.stackB T z (∑ i ∈ s, f i) = ∑ i ∈ s, S.stackB T z (f i) := by
  rw [S.stackB_comm, S.stackB_sum_left]
  exact Finset.sum_congr rfl fun i _ => S.stackB_comm T (f i) z

/-- A stacked decision is its coordinate expansion in the standard basis. -/
private lemma single_expand (z : S.StackIdx T → ℝ) :
    z = ∑ i, z i • (Pi.single i (1:ℝ) : S.StackIdx T → ℝ) := by
  conv_lhs => rw [← Finset.univ_sum_single z]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Pi.single_smul, smul_eq_mul, mul_one]

/-! #### The Hessian `H_T`, gradient `d_T` and constant `f_T` -/

/-- **The Hessian `H_T`** of the stacked cost, by polarization:
`(H_T)ᵢⱼ = 2B(eᵢ, eⱼ)`. -/
noncomputable def stackHess : Matrix (S.StackIdx T) (S.StackIdx T) ℝ :=
  Matrix.of fun i j => 2 * S.stackB T (Pi.single i 1) (Pi.single j 1)

/-- `z'H_Tz = 2·Q(z)`: the Hessian's quadratic form is twice the second-order
part, i.e. `½z'H_Tz` is the zero-prior deviation cost.  Polarize `stackQ`
via bilinearity of `stackB` in each slot. -/
private lemma quadForm_stackHess (z : S.StackIdx T → ℝ) :
    quadForm (S.stackHess T) z = 2 * S.stackQ T z := by
  rw [← S.stackB_self]
  conv_rhs => rw [S.single_expand T z]
  rw [S.stackB_sum_left, Finset.mul_sum]
  unfold quadForm
  simp only [dotProduct, Matrix.mulVec, stackHess, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [S.stackB_smul_left, S.stackB_sum_right]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [S.stackB_smul_right]
  ring

private lemma stackQ_nonneg (z : S.StackIdx T → ℝ) : 0 ≤ S.stackQ T z :=
  S.cost_nonneg _ _ _ _

/-- **`H_T ≻ 0`**: since `Σ̃₀ ≻ 0` and `Q ≻ 0` the block-diagonal part is
positive definite, and the output part is positive semidefinite. -/
theorem stackHess_posDef : (S.stackHess T).PosDef := by
  have stackHess_isHermitian : (S.stackHess T).IsHermitian := by
    refine Matrix.IsHermitian.ext fun i j => ?_
    rw [star_trivial]
    simp only [stackHess, Matrix.of_apply]
    rw [S.stackB_comm]
  -- The zero-prior deviation cost vanishes only at `z = 0`.
  have stackQ_eq_zero : ∀ (z : S.StackIdx T → ℝ) (h : S.stackQ T z = 0), z = 0 := by
    intro z h
    unfold stackQ cost at h
    have hpen_nonneg := S.priorPenalty_nonneg 0 (S.stackE T z)
    have hcost_nonneg : (0:ℝ) ≤ S.errLQ.cost (S.stackE T z) (S.stackW T z) T :=
      Finset.sum_nonneg fun k _ => S.errLQ.stage_nonneg _ _
    -- Both summands vanish separately.
    have hpen0 : S.priorPenalty 0 (S.stackE T z) = 0 := by linarith
    have hcost0 : S.errLQ.cost (S.stackE T z) (S.stackW T z) T = 0 := by linarith
    -- The `α₁` block: `‖α₁‖²_{Σ̃₀⁻¹} = 0` and `Σ̃₀⁻¹ > 0` ⇒ `α₁ = 0`.
    have hα : (fun i => z (Sum.inl i)) = 0 := by
      unfold priorPenalty stackE at hpen0
      rw [sub_zero, IsHermitian.quadForm_symmPinv_suppEigenvectors_mulVec] at hpen0
      have hα_quad_zero :
          quadForm (S.hSig0.1.suppEigenvalueMatrixInv) (fun i => z (Sum.inl i)) = 0 := by
        linarith
      by_contra hne
      exact absurd hα_quad_zero
        (ne_of_gt ((PosSemidef.posDef_suppEigenvalueMatrixInv S.hSig0).quadForm_pos hne))
    -- The noise block: each stage's `Q⁻¹`-energy vanishes and `Q⁻¹ > 0` ⇒ `ω(k) = 0`.
    have hω : ∀ k < T, S.stackW T z k = 0 := by
      intro k hk
      have hstage_nonneg : ∀ j ∈ Finset.range T, (0:ℝ)
          ≤ quadForm S.errLQ.Qs (S.errLQ.traj (S.stackE T z) (S.stackW T z) j)
            + quadForm S.errLQ.Ru (S.stackW T z j) :=
        fun j _ => S.errLQ.stage_nonneg _ _
      have hstage_zero := (Finset.sum_eq_zero_iff_of_nonneg hstage_nonneg).mp hcost0 k
        (Finset.mem_range.mpr hk)
      have hQs_nonneg := S.errLQ.hQs.quadForm_nonneg
        (S.errLQ.traj (S.stackE T z) (S.stackW T z) k)
      have hRu_nonneg := S.errLQ.hRu.posSemidef.quadForm_nonneg (S.stackW T z k)
      have hRu_zero : quadForm S.errLQ.Ru (S.stackW T z k) = 0 := by linarith
      by_contra hne
      exact absurd hRu_zero (ne_of_gt (S.errLQ.hRu.quadForm_pos hne))
    -- Assemble the coordinates: the `α₁` block from `hα`, the noise block from `hω`.
    funext i
    cases i with
    | inl i => exact congrFun hα i
    | inr q =>
      have hcoord := congrFun (hω q.1 q.1.2) q.2
      unfold stackW at hcoord
      rw [padCtrl_lt _ q.1.2] at hcoord
      simpa using hcoord
  refine Matrix.PosDef.of_dotProduct_mulVec_pos stackHess_isHermitian fun z hz => ?_
  rw [star_trivial]
  change 0 < quadForm (S.stackHess T) z
  rw [S.quadForm_stackHess]
  -- `z ≠ 0` and `stackQ ≥ 0` with equality only at 0 give `stackQ z > 0`.
  have hQ_nonneg := S.stackQ_nonneg T z
  have hQ_pos : 0 < S.stackQ T z :=
    lt_of_le_of_ne hQ_nonneg (Ne.symm fun h => hz (stackQ_eq_zero z h))
  linarith

/-- The first-order part of the cost at the base decision `(a, 0)`, as a
function of the stacked direction. -/
private noncomputable def stackL (a : Fin n → ℝ) (z : S.StackIdx T → ℝ) : ℝ :=
  S.crossTerm a a 0 (S.stackE T z) (S.stackW T z) T

private lemma stackL_smul (a : Fin n → ℝ) (c : ℝ) (z : S.StackIdx T → ℝ) :
    S.stackL T a (c • z) = c * S.stackL T a z := by
  unfold stackL
  rw [S.stackE_smul]
  have hw : S.stackW T (c • z) = fun j => c • S.stackW T z j :=
    funext fun j => S.stackW_smul T c z j
  rw [hw]
  exact S.crossTerm_smul_right c a a 0 _ _ T

private lemma stackL_zero (a : Fin n → ℝ) : S.stackL T a 0 = 0 := by
  have h := S.stackL_smul T a (0:ℝ) (0 : S.StackIdx T → ℝ)
  simpa using h

private lemma stackL_add (a : Fin n → ℝ) (z z' : S.StackIdx T → ℝ) :
    S.stackL T a (z + z') = S.stackL T a z + S.stackL T a z' := by
  unfold stackL
  rw [S.stackE_add]
  have hw : S.stackW T (z + z') = fun j => S.stackW T z j + S.stackW T z' j :=
    funext fun j => S.stackW_add T z z' j
  rw [hw]
  exact S.crossTerm_add_right a a 0 _ _ _ _ T

private lemma stackL_sum (a : Fin n → ℝ) (s : Finset (S.StackIdx T))
    (f : S.StackIdx T → S.StackIdx T → ℝ) :
    S.stackL T a (∑ i ∈ s, f i) = ∑ i ∈ s, S.stackL T a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [S.stackL_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, S.stackL_add, ih]

/-- **The gradient `d_T`** of `V_T` at the base decision
`(a, 0)`, `(d_T)ᵢ = 2·crossTerm(a, a, 0; eᵢ)`. -/
noncomputable def stackGrad (a : Fin n → ℝ) : S.StackIdx T → ℝ :=
  fun i => 2 * S.stackL T a (Pi.single i 1)

/-- **The constant `f_T`**: the cost of the base decision `(a, 0)`. -/
noncomputable def stackConst (a : Fin n → ℝ) : ℝ := S.cost a a 0 T

/-- **The cost is a quadratic in the stacked decision**:
`V_T(z) = ½z'H_Tz + d_T'z + f_T`.
Read as the quadratic expansion of `cost` along `(stackE z, stackW z)` at
`t = 1`, with the linear part `d_T ⬝ z = 2·stackL(z)` polarizing over the
standard basis. -/
theorem stackCost_eq (a : Fin n → ℝ) (z : S.StackIdx T → ℝ) :
    S.cost a (a + S.stackE T z) (S.stackW T z) T
      = quadForm (S.stackHess T) z / 2 + S.stackGrad T a ⬝ᵥ z + S.stackConst T a := by
  have stackGrad_dotProduct : S.stackGrad T a ⬝ᵥ z = 2 * S.stackL T a z := by
    conv_rhs => rw [S.single_expand T z]
    rw [S.stackL_sum, Finset.mul_sum]
    unfold dotProduct stackGrad
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [S.stackL_smul]
    ring
  have hexpand := S.cost_add_smul a a (S.stackE T z) 0 (S.stackW T z) T 1
  simp only [one_smul, one_pow, mul_one, one_mul] at hexpand
  have hfun : (fun j => (0 : ℕ → Fin m → ℝ) j + S.stackW T z j) = S.stackW T z := by
    funext j
    simp
  rw [hfun] at hexpand
  rw [hexpand, S.quadForm_stackHess, stackGrad_dotProduct]
  unfold stackConst stackQ stackL
  ring

/-- **The stacked minimizer `ẑ_T = −H_T⁻¹d_T`.** -/
noncomputable def stackOpt (a : Fin n → ℝ) : S.StackIdx T → ℝ :=
  -((S.stackHess T)⁻¹ *ᵥ S.stackGrad T a)

/-- **The exact gap on the stacked decision**:
`V_T(z) = V_T(ẑ_T) + ½‖z − ẑ_T‖²_{H_T}`, and `½‖δz‖²_{H_T}` expanded along the
two contributions to `H_T` is the zero-prior deviation cost
`‖δα₁‖²_{Σ̃₀⁻¹} + Σ(‖δω‖²_{Q⁻¹} + ‖δν‖²_{R⁻¹})` (`stackQ`). -/
theorem stackCost_expand (a : Fin n → ℝ) (z : S.StackIdx T → ℝ) :
    S.cost a (a + S.stackE T z) (S.stackW T z) T
      = S.cost a (a + S.stackE T (S.stackOpt T a)) (S.stackW T (S.stackOpt T a)) T
        + S.stackQ T (z - S.stackOpt T a) := by
  rw [S.stackCost_eq, S.stackCost_eq]
  unfold stackOpt
  rw [PosDef.quadratic_eq_min_add (S.stackHess_posDef T) (S.stackGrad T a) (S.stackConst T a) z,
    S.quadForm_stackHess, S.quadForm_stackHess]
  ring

/-- The value is attained at `ẑ_T` (minimality of `ẑ_T` against joint
optimality of the value). -/
theorem value_eq_cost_stackOpt (a : Fin n → ℝ) :
    S.value a T = S.cost a (a + S.stackE T (S.stackOpt T a)) (S.stackW T (S.stackOpt T a)) T := by
  -- Any stacked decision `(a + U₁α₁, padCtrl w)` is feasible: `U₁α₁ ⟂ ker Σ₀`.
  have stack_feasible : ∀ (a : Fin n → ℝ) (z : S.StackIdx T → ℝ),
      S.Feasible a (a + S.stackE T z) :=
    fun a z => S.feasible_U₁_param a _
  -- Stack the value's optimal pair, then use `PosDef.quadratic_min_le_and_eq_iff`:
  -- `V_T(z) = V_T(ẑ) + stackQ(z − ẑ) ≥ V_T(ẑ)`.
  obtain ⟨z, hz, hzω⟩ := S.exists_stack_of_feasible T (S.optInit_feasible a T)
    (S.optNoise a T)
  have hopt_eq : S.cost a (a + S.stackE T z) (S.stackW T z) T = S.value a T := by
    rw [← S.cost_optInit_optNoise a T, ← hz]
    unfold cost
    congr 2
    exact S.errLQ.cost_congr _ fun j hj => hzω j hj
  have hzhat_le : S.cost a (a + S.stackE T (S.stackOpt T a)) (S.stackW T (S.stackOpt T a)) T
      ≤ S.cost a (a + S.stackE T z) (S.stackW T z) T := by
    rw [S.stackCost_expand T a z]
    linarith [S.stackQ_nonneg T (z - S.stackOpt T a)]
  have hvalue_le := S.value_le_cost (stack_feasible a (S.stackOpt T a))
    (S.stackW T (S.stackOpt T a)) T
  linarith

/-- **The unique minimizer is `ẑ_T`**: since `H_T ≻ 0`, a stacked decision
attaining the value is `ẑ_T`. -/
theorem stack_eq_stackOpt_of_min (a : Fin n → ℝ) (z : S.StackIdx T → ℝ)
    (h : S.cost a (a + S.stackE T z) (S.stackW T z) T = S.value a T) :
    z = S.stackOpt T a := by
  rw [S.value_eq_cost_stackOpt, S.stackCost_eq, S.stackCost_eq] at h
  unfold stackOpt at h ⊢
  exact ((PosDef.quadratic_min_le_and_eq_iff (S.stackHess_posDef T) (S.stackGrad T a)
    (S.stackConst T a) z).2).mp h

/-- Any feasible pair attaining the value has stacked coordinates equal to
`ẑ_T`: `e₀ = a + U₁α̂₁,T` and the horizon noise agrees with `ẑ_T`'s noise
block.  Stack the pair via `exists_stack_of_feasible`, then invoke
`stack_eq_stackOpt_of_min`. -/
private lemma stack_eq_stackOpt_of_value {a e₀ : Fin n → ℝ} {ω : ℕ → Fin m → ℝ}
    (hfeas : S.Feasible a e₀) (hval : S.cost a e₀ ω T = S.value a T) :
    e₀ = a + S.stackE T (S.stackOpt T a) ∧ ∀ k < T, ω k = S.stackW T (S.stackOpt T a) k := by
  obtain ⟨z, hz, hzω⟩ := S.exists_stack_of_feasible T hfeas ω
  have hstack_min : S.cost a (a + S.stackE T z) (S.stackW T z) T = S.value a T := by
    rw [← hval, ← hz]
    unfold cost
    congr 2
    exact S.errLQ.cost_congr _ fun j hj => hzω j hj
  have hz_eq_zhat := S.stack_eq_stackOpt_of_min T a z hstack_min
  refine ⟨?_, fun k hk => ?_⟩
  · rw [hz, hz_eq_zhat]
  · rw [← hzω k hk, hz_eq_zhat]

/-- The optimizer's coordinates are `ẑ_T`: `x̂(0|T) = x̄₀ + U₁α̂₁,T`. -/
theorem optInit_eq_stackOpt (a : Fin n → ℝ) :
    S.optInit a T = a + S.stackE T (S.stackOpt T a) :=
  (S.stack_eq_stackOpt_of_value T (S.optInit_feasible a T) (S.cost_optInit_optNoise a T)).1

/-- The optimizer's noise on the horizon is the noise block of `ẑ_T`. -/
theorem optNoise_eq_stackOpt (a : Fin n → ℝ) (k : ℕ) (hk : k < T) :
    S.optNoise a T k = S.stackW T (S.stackOpt T a) k :=
  (S.stack_eq_stackOpt_of_value T (S.optInit_feasible a T) (S.cost_optInit_optNoise a T)).2 k hk

end Stacked

/-! ### Uniqueness: strict convexity of the stacked quadratic, `H_T ≻ 0`. -/

/-- A feasible pair attaining the value agrees with the optimizer in
both components (noise on the horizon) — its stacked coordinates are the
unique minimizer `ẑ_T`. -/
theorem eq_opt_of_cost_eq_value {a e₀ : Fin n → ℝ} {ω : ℕ → Fin m → ℝ}
    {T : ℕ} (hfeas : S.Feasible a e₀)
    (hmin : S.cost a e₀ ω T = S.value a T) :
    e₀ = S.optInit a T ∧ ∀ k < T, ω k = S.optNoise a T k := by
  obtain ⟨he₀, hω⟩ := S.stack_eq_stackOpt_of_value T hfeas hmin
  refine ⟨he₀.trans (S.optInit_eq_stackOpt T a).symm, fun k hk => ?_⟩
  rw [hω k hk, ← S.optNoise_eq_stackOpt T a k hk]

/-- The optimizer is homogeneous in the prior mismatch: both the optimal
initial error and the

optimal noise scale with `a`. -/
private lemma opt_smul (c : ℝ) (a : Fin n → ℝ) (T : ℕ) :
    S.optInit (c • a) T = c • S.optInit a T ∧
      ∀ k, S.optNoise (c • a) T k = c • S.optNoise a T k := by
  -- The scaled optimizer is critical: the cross term is `c`-linear and vanishes at the base.
  have hcrit : S.IsCritical (c • a) (c • S.optInit a T)
      (fun j => c • S.optNoise a T j) T := by
    refine ⟨S.feasible_smul c (S.optInit_feasible a T),
      fun d δ hd => ?_⟩
    rw [S.crossTerm_smul c a _ _ d δ T,
      (S.opt_isCritical a T).2 d δ hd, mul_zero]
  -- Criticality ⇒ global minimum, so the scaled pair attains `value (c • a) T`.
  have hmin : S.cost (c • a) (c • S.optInit a T)
      (fun j => c • S.optNoise a T j) T = S.value (c • a) T := by
    refine le_antisymm ?_ (S.value_le_cost hcrit.1 _ T)
    have hle := S.isMin_of_isCritical hcrit
      (S.optInit_feasible (c • a) T) (S.optNoise (c • a) T)
    rw [S.cost_optInit_optNoise (c • a) T] at hle
    exact hle
  -- Uniqueness at the value identifies the scaled pair with the actual optimizer.
  have huniq := S.eq_opt_of_cost_eq_value hcrit.1 hmin
  refine ⟨huniq.1.symm, fun k => ?_⟩
  by_cases hk : k < T
  · exact (huniq.2 k hk).symm
  · unfold optNoise
    rw [if_neg hk, if_neg hk, smul_zero]

/-- The optimal terminal error `x(T) − x̂(T|T)`: the trajectory of the
optimal pair. -/
noncomputable def optTerm (a : Fin n → ℝ) (T : ℕ) : Fin n → ℝ :=
  S.errLQ.traj (S.optInit a T) (S.optNoise a T) T

/-- The optimal terminal error is homogeneous in the prior mismatch. -/
lemma optTerm_smul (c : ℝ) (a : Fin n → ℝ) (T : ℕ) :
    S.optTerm (c • a) T = c • S.optTerm a T := by
  unfold optTerm
  rw [(S.opt_smul c a T).1]
  have hnoise_smul : S.optNoise (c • a) T = fun j => c • S.optNoise a T j :=
    funext fun k => (S.opt_smul c a T).2 k
  rw [hnoise_smul]
  exact S.errLQ.traj_smul c _ _ T

/-- The optimal terminal error is the trajectory endpoint of the
optimal pair. -/
lemma optTerm_eq_traj (a : Fin n → ℝ) (T : ℕ) :
    S.optTerm a T = S.errLQ.traj (S.optInit a T)
      (S.optNoise a T) T := rfl

/-! ### The invariant standing conditions -/

/-- The scalar system `A = 2`, `G = C = Σ₀ = 1` with unit weights, an
unstable system that meets every standing condition below. -/
private noncomputable def scalarSystem : GeneralSystem 1 1 1 where
  A := (2 : ℝ) • 1
  G := 1
  C := 1
  Sig0 := 1
  Qi := 1
  Ri := 1
  hSig0 := Matrix.PosSemidef.one
  hQi := Matrix.PosDef.one
  hRi := Matrix.PosDef.one

/-- The reachable subspace of `(A, G)`. -/
noncomputable abbrev reachableSubspace : Submodule ℝ (Fin n → ℝ) :=
  LinearSystems.reachableSubspace S.A S.G

/-- The stabilizable subspace of `(A, G)`: reachable plus stable. -/
noncomputable abbrev stabilizableSubspace : Submodule ℝ (Fin n → ℝ) :=
  LinearSystems.stabilizableSubspace S.A S.G

/-- The unstable, uncontrollable subspace of `(A, G)`: the dot-product
annihilator of the stabilizable subspace. -/
noncomputable abbrev unstableUncontrollableSubspace : Submodule ℝ (Fin n → ℝ) :=
  LinearSystems.unstableUncontrollableSubspace S.A S.G

/-- `(A, G)` has no uncontrollable eigenvalue on the unit circle. -/
abbrev NoUnitCircleUncontrollable : Prop :=
  LinearSystems.NoUnitCircleUncontrollable S.A S.G

/-- `NoUnitCircleUncontrollable` is satisfiable: `G = 1` excites every mode. -/
example : scalarSystem.NoUnitCircleUncontrollable := fun _ v _ _ hG => by
  simpa [scalarSystem, complexify_one] using hG

/-- `(A, C)` is detectable. -/
def IsDetectable : Prop := LinearSystems.IsDetectable (complexify S.A) (complexify S.C)

/-- `IsDetectable` is satisfiable: `C = 1` observes every mode. -/
example : scalarSystem.IsDetectable := fun _ v _ _ hC => by
  simpa [scalarSystem, complexify_one] using hC

/-- The kernel of the prior `Σ₀` meets the unstable, uncontrollable
subspace of `(A, G)` only at the origin. -/
def PriorKerDisjointUUC : Prop :=
  ∀ v : Fin n → ℝ, S.Sig0 *ᵥ v = 0 → v ∈ S.unstableUncontrollableSubspace → v = 0

/-- `PriorKerDisjointUUC` is satisfiable: `Σ₀ = 1` has trivial kernel. -/
example : scalarSystem.PriorKerDisjointUUC := fun v hv _ => by
  simpa [scalarSystem] using hv

/-- The antistable, uncontrollable subspace of `(A, G)`. -/
noncomputable abbrev antistableUncontrollableSubspace : Submodule ℝ (Fin n → ℝ) :=
  LinearSystems.antistableUncontrollableSubspace S.A S.G

/-- The kernel of the prior `Σ₀` meets the antistable, uncontrollable
subspace of `(A, G)` only at the origin. -/
def PriorKerDisjointAUC : Prop :=
  ∀ v : Fin n → ℝ, S.Sig0 *ᵥ v = 0 → v ∈ S.antistableUncontrollableSubspace → v = 0

/-- `PriorKerDisjointAUC` is satisfiable: `Σ₀ = 1` has trivial kernel. -/
example : scalarSystem.PriorKerDisjointAUC := fun v hv _ => by
  simpa [scalarSystem] using hv

variable {S} in
/-- The kernel condition on the unstable, uncontrollable subspace implies the
one on the antistable, uncontrollable subspace, which is smaller. -/
lemma PriorKerDisjointUUC.priorKerDisjointAUC (h : S.PriorKerDisjointUUC) :
    S.PriorKerDisjointAUC := fun v hv hvX =>
  h v hv (antistableUncontrollableSubspace_le_unstableUncontrollableSubspace S.A S.G hvX)

/-- **The problem in new state coordinates** `x̃ = T x`, for a matrix `T` with
two-sided inverse `T⁺`: `(A, G, C, Σ₀) ↦ (T A T⁺, T G, C T⁺, T Σ₀ Tᵀ)`; the
noise weights are unchanged. -/
@[simps]
def conj (T Tinv : Matrix (Fin n) (Fin n) ℝ) : GeneralSystem n m p where
  A := T * S.A * Tinv
  G := T * S.G
  C := S.C * Tinv
  Sig0 := T * S.Sig0 * Tᵀ
  Qi := S.Qi
  Ri := S.Ri
  hSig0 := by
    have h := S.hSig0.mul_mul_conjTranspose_same T
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  hQi := S.hQi
  hRi := S.hRi

variable {T Tinv : Matrix (Fin n) (Fin n) ℝ}

/-- Detectability does not depend on the coordinates. -/
theorem conj_isDetectable_iff (hT : Tinv * T = 1) (hT' : T * Tinv = 1) :
    (S.conj T Tinv).IsDetectable ↔ S.IsDetectable :=
  isDetectable_conj_iff hT hT' S.A

/-- "No uncontrollable eigenvalue on the unit circle" does not depend on the
coordinates. -/
theorem conj_noUnitCircleUncontrollable_iff (hT : Tinv * T = 1) (hT' : T * Tinv = 1) :
    (S.conj T Tinv).NoUnitCircleUncontrollable ↔ S.NoUnitCircleUncontrollable :=
  noUnitCircleUncontrollable_conj_iff hT hT' S.A

/-- The kernel condition on the unstable, uncontrollable subspace does not
depend on the coordinates. -/
theorem conj_priorKerDisjointUUC_iff (hT : Tinv * T = 1) (hT' : T * Tinv = 1) :
    (S.conj T Tinv).PriorKerDisjointUUC ↔ S.PriorKerDisjointUUC :=
  kerDisjoint_conj_iff hT hT' S.Sig0 (mem_unstableUncontrollableSubspace_conj_iff hT hT' S.A S.G)

/-- The kernel condition on the antistable, uncontrollable subspace does not
depend on the coordinates. -/
theorem conj_priorKerDisjointAUC_iff (hT : Tinv * T = 1) (hT' : T * Tinv = 1) :
    (S.conj T Tinv).PriorKerDisjointAUC ↔ S.PriorKerDisjointAUC :=
  kerDisjoint_conj_iff hT hT' S.Sig0
    (mem_antistableUncontrollableSubspace_conj_iff hT hT' S.A S.G)

/-- The uncontrollable unit-circle modes of `(A, G)` are semisimple. -/
abbrev UnitCircleUncontrollableSemisimple : Prop :=
  LinearSystems.UnitCircleUncontrollableSemisimple S.A S.G

/-- Semisimplicity of the uncontrollable unit-circle modes does not depend on the
coordinates. -/
theorem conj_unitCircleUncontrollableSemisimple_iff (hT : Tinv * T = 1) (hT' : T * Tinv = 1) :
    (S.conj T Tinv).UnitCircleUncontrollableSemisimple ↔ S.UnitCircleUncontrollableSemisimple :=
  unitCircleUncontrollableSemisimple_conj_iff hT hT' S.A

/-- **The problem with another prior** `Σ₀' ⪰ 0`; the dynamics, the output map
and the noise weights are unchanged. -/
@[simps]
def withPrior (Sig0' : Matrix (Fin n) (Fin n) ℝ) (hSig0' : Sig0'.PosSemidef) :
    GeneralSystem n m p where
  A := S.A
  G := S.G
  C := S.C
  Sig0 := Sig0'
  Qi := S.Qi
  Ri := S.Ri
  hSig0 := hSig0'
  hQi := S.hQi
  hRi := S.hRi

/-- `withPrior` accepts any PSD prior, e.g. the zero prior for the scalar
system. -/
noncomputable example : GeneralSystem 1 1 1 :=
  scalarSystem.withPrior 0 Matrix.PosSemidef.zero

end GeneralSystem

/-- The hypotheses of `GeneralSystem` are satisfiable: the scalar system
`A = 2`, `G = C = Σ₀ = 1` with unit weights. -/
example : GeneralSystem 1 1 1 where
  A := (2 : ℝ) • 1
  G := 1
  C := 1
  Sig0 := 1
  Qi := 1
  Ri := 1
  hSig0 := Matrix.PosSemidef.one
  hQi := Matrix.PosDef.one
  hRi := Matrix.PosDef.one

end Estimation
