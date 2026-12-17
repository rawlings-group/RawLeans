import RawLeans.LinearSystems.LQ.Basic
import RawLeans.LinearSystems.Stability.Lyapunov
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The cost of a stabilizing feedback

Two horizon-uniform bounds on the LQ cost of the closed-loop rollout
`u = Kx` of a stabilizing feedback:

* `LQSystem.exists_cost_feedback_bound`: a geometrically decaying closed
  loop gives a quadratic bound `cost ≤ c‖x₀‖²` (sup norm);
* `LQSystem.cost_feedback_le_quadForm_lyapunovSum`: for a Schur closed loop
  `F = A + BK`, the cost is at most `x₀' S x₀` with `S` the solution of the
  Lyapunov equation `S − FᵀSF = Qs + KᵀRuK`.
-/

namespace LinearSystems

open Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

namespace LQSystem

variable (S : LQSystem ι κ)

/-! ### Cost of an arbitrary geometrically stable feedback rollout

Unlike `cost_fixedGain`, no Riccati fixed point (hence no detectability)
is needed: any feedback whose closed loop decays geometrically gives a
horizon-uniform quadratic cost bound. -/


section FeedbackRollout

open scoped Matrix.Norms.Operator

/-- A partial geometric sum is bounded by the full series: `∑_{k<T} qᵏ ≤ (1 - q)⁻¹` for
`0 ≤ q < 1`. -/
private lemma sum_pow_le_inv_one_sub {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (T : ℕ) : ∑ k ∈ Finset.range T, q ^ k ≤ (1 - q)⁻¹ := by
  have hpos : 0 < 1 - q := by linarith
  have hgs := geom_sum_eq (ne_of_lt hq1) T
  have heq : (q ^ T - 1) / (q - 1) = (1 - q ^ T) / (1 - q) := by
    rw [show (1 - q ^ T) = -(q ^ T - 1) from by ring,
      show (1 - q) = -(q - 1) from by ring, neg_div_neg_eq]
  rw [hgs, heq, div_le_iff₀ hpos, inv_mul_cancel₀ (ne_of_gt hpos)]
  nlinarith [pow_nonneg hq0 T]

omit [DecidableEq κ] in
/-- **Feedback-rollout cost bound**: a geometrically stable closed loop
gives a horizon-uniform quadratic bound on the rollout cost. -/
theorem exists_cost_feedback_bound (K : Matrix κ ι ℝ) {c ρ : ℝ}
    (hc : 0 < c) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hpow : ∀ k : ℕ, ‖(S.A + S.B * K) ^ k‖ ≤ c * ρ ^ k) :
    ∃ cb : ℝ, 0 < cb ∧ ∀ (x₀ : ι → ℝ) (T : ℕ),
      S.cost x₀ (fun j => K *ᵥ ((S.A + S.B * K) ^ j *ᵥ x₀)) T
        ≤ cb * ‖x₀‖ ^ 2 := by
  classical
  obtain ⟨cQ, hcQ, hbQ⟩ := exists_quadForm_le S.Qs
  obtain ⟨cR, hcR, hbR⟩ := exists_quadForm_le S.Ru
  have hq0 : (0:ℝ) ≤ ρ ^ 2 := by positivity
  have hq1 : ρ ^ 2 < 1 := by nlinarith
  have hinv : 0 < (1 - ρ ^ 2)⁻¹ := by
    rw [inv_pos]
    linarith
  set cb := (cQ + cR * (‖K‖ + 1) ^ 2) * c ^ 2 * (1 - ρ ^ 2)⁻¹ + 1
    with hcb
  have hKpos : 0 < ‖K‖ + 1 := by
    have := norm_nonneg K
    linarith
  refine ⟨cb, by positivity, fun x₀ T => ?_⟩
  have hstate : ∀ k : ℕ, ‖(S.A + S.B * K) ^ k *ᵥ x₀‖ ≤ c * ρ ^ k * ‖x₀‖ := by
    intro k
    refine (Matrix.linfty_opNorm_mulVec _ _).trans ?_
    exact mul_le_mul_of_nonneg_right (hpow k) (norm_nonneg _)
  have hstage : ∀ k : ℕ,
      quadForm S.Qs (S.traj x₀
          (fun j => K *ᵥ ((S.A + S.B * K) ^ j *ᵥ x₀)) k)
        + quadForm S.Ru (K *ᵥ ((S.A + S.B * K) ^ k *ᵥ x₀))
      ≤ (cQ + cR * (‖K‖ + 1) ^ 2) * c ^ 2 * (ρ ^ 2) ^ k * ‖x₀‖ ^ 2 := by
    intro k
    rw [S.traj_feedback K x₀ k]
    set v := (S.A + S.B * K) ^ k *ᵥ x₀ with hv
    set X := c * ρ ^ k * ‖x₀‖ with hX
    have hX0 : (0:ℝ) ≤ X := by
      rw [hX]
      positivity
    have h2 : ‖v‖ ≤ X := hstate k
    have hv2 : ‖v‖ ^ 2 ≤ X ^ 2 := by
      have h0 := norm_nonneg v
      nlinarith
    have h1 : quadForm S.Qs v ≤ cQ * X ^ 2 :=
      (hbQ v).trans (mul_le_mul_of_nonneg_left hv2 hcQ.le)
    have h4 : ‖K *ᵥ v‖ ≤ (‖K‖ + 1) * X := by
      refine (Matrix.linfty_opNorm_mulVec _ _).trans ?_
      have h8 : ‖K‖ ≤ ‖K‖ + 1 := by linarith
      calc ‖K‖ * ‖v‖
          ≤ ‖K‖ * X := mul_le_mul_of_nonneg_left h2 (norm_nonneg K)
        _ ≤ (‖K‖ + 1) * X := mul_le_mul_of_nonneg_right h8 hX0
    have hu2 : ‖K *ᵥ v‖ ^ 2 ≤ ((‖K‖ + 1) * X) ^ 2 := by
      have h0 := norm_nonneg (K *ᵥ v)
      nlinarith
    have h5 : quadForm S.Ru (K *ᵥ v) ≤ cR * ((‖K‖ + 1) * X) ^ 2 :=
      (hbR _).trans (mul_le_mul_of_nonneg_left hu2 hcR.le)
    have hXsq : X ^ 2 = c ^ 2 * (ρ ^ 2) ^ k * ‖x₀‖ ^ 2 := by
      rw [hX]
      ring
    calc quadForm S.Qs v + quadForm S.Ru (K *ᵥ v)
        ≤ cQ * X ^ 2 + cR * ((‖K‖ + 1) * X) ^ 2 := by linarith
      _ = (cQ + cR * (‖K‖ + 1) ^ 2) * X ^ 2 := by ring
      _ = (cQ + cR * (‖K‖ + 1) ^ 2) * c ^ 2 * (ρ ^ 2) ^ k
          * ‖x₀‖ ^ 2 := by
          rw [hXsq]
          ring
  unfold cost
  calc ∑ k ∈ Finset.range T,
        (quadForm S.Qs (S.traj x₀
            (fun j => K *ᵥ ((S.A + S.B * K) ^ j *ᵥ x₀)) k)
          + quadForm S.Ru (K *ᵥ ((S.A + S.B * K) ^ k *ᵥ x₀)))
      ≤ ∑ k ∈ Finset.range T,
        (cQ + cR * (‖K‖ + 1) ^ 2) * c ^ 2 * (ρ ^ 2) ^ k * ‖x₀‖ ^ 2 :=
        Finset.sum_le_sum fun k _ => hstage k
    _ = (cQ + cR * (‖K‖ + 1) ^ 2) * c ^ 2 * ‖x₀‖ ^ 2
        * ∑ k ∈ Finset.range T, (ρ ^ 2) ^ k := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ (cQ + cR * (‖K‖ + 1) ^ 2) * c ^ 2 * ‖x₀‖ ^ 2
        * (1 - ρ ^ 2)⁻¹ := by
        refine mul_le_mul_of_nonneg_left
          (sum_pow_le_inv_one_sub hq0 hq1 T) ?_
        positivity
    _ ≤ cb * ‖x₀‖ ^ 2 := by
        rw [hcb]
        nlinarith [sq_nonneg ‖x₀‖]

end FeedbackRollout

end LQSystem

/-! ### The cost of a stabilizing feedback is the Lyapunov quadratic -/

omit [DecidableEq ι] [DecidableEq κ] in
/-- The Lyapunov weight `Qs + KᵀRuK` for a feedback `K` is psd:
`Qs` is psd and `KᵀRuK` is a conjugation of the psd `Ru`. -/
lemma LQSystem.posSemidef_Qs_add_transpose_mul_Ru_mul (Sys : LQSystem ι κ) (K : Matrix κ ι ℝ) :
    (Sys.Qs + Kᵀ * Sys.Ru * K).PosSemidef := by
  refine Sys.hQs.add ?_
  have hRu_conj := Sys.hRu.posSemidef.mul_mul_conjTranspose_same Kᵀ
  rwa [show (Kᵀ)ᴴ = K from by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose]]
    at hRu_conj

omit [DecidableEq κ] in
/-- For a stabilizing feedback `u = Kx` (closed loop `F = A + BK` Schur), the
finite-horizon cost of the closed-loop rollout is bounded by the Lyapunov
quadratic `x₀' S x₀`, with `S = lyapunovSum F (Qs + KᵀRuK)` the unique solution
of the discrete Lyapunov equation `S − FᵀSF = Qs + KᵀRuK`
(`lyapunovSum_sub_transpose_mul_mul`). -/
theorem LQSystem.cost_feedback_le_quadForm_lyapunovSum (Sys : LQSystem ι κ) (K : Matrix κ ι ℝ)
    (hSchur : IsSchurStable (Sys.A + Sys.B * K)) (x₀ : ι → ℝ) (T : ℕ) :
    Sys.cost x₀ (fun j => K *ᵥ ((Sys.A + Sys.B * K) ^ j *ᵥ x₀)) T
      ≤ quadForm (lyapunovSum (Sys.A + Sys.B * K)
          (Sys.Qs + Kᵀ * Sys.Ru * K)) x₀ := by
  set F := Sys.A + Sys.B * K
  set W := Sys.Qs + Kᵀ * Sys.Ru * K with hW
  -- stage: each stage cost `‖x‖²_Qs + ‖Kx‖²_Ru` is the W-energy of the state
  have hstage_cost : ∀ k,
      quadForm Sys.Qs (Sys.traj x₀
          (fun j => K *ᵥ (F ^ j *ᵥ x₀)) k)
        + quadForm Sys.Ru (K *ᵥ (F ^ k *ᵥ x₀))
      = quadForm W (F ^ k *ᵥ x₀) := by
    intro k
    rw [Sys.traj_feedback K x₀ k,
      show quadForm Sys.Ru (K *ᵥ (F ^ k *ᵥ x₀))
          = quadForm (Kᵀ * Sys.Ru * K) (F ^ k *ᵥ x₀) from
        quadForm_mulVec _ _ _,
      hW, quadForm_add_left]
  have hcost_as_orbit_sum : Sys.cost x₀ (fun j => K *ᵥ (F ^ j *ᵥ x₀)) T
      = ∑ k ∈ Finset.range T, quadForm W (F ^ k *ᵥ x₀) := by
    unfold LQSystem.cost
    exact Finset.sum_congr rfl fun k _ => hstage_cost k
  have hW_psd : W.PosSemidef := LQSystem.posSemidef_Qs_add_transpose_mul_Ru_mul Sys K
  rw [hcost_as_orbit_sum, quadForm_lyapunovSum hSchur W x₀]
  -- stage: the finite prefix is bounded by the full nonneg series
  refine (Summable.sum_le_tsum (Finset.range T) (fun k _ => ?_) ?_)
  · exact hW_psd.quadForm_nonneg _
  · -- summability transferred from `summable_lyapunovTerm` via the CLM x₀ · (·) x₀
    have hsum_matrix := summable_lyapunovTerm hSchur W
    have hquad_lin : IsLinearMap ℝ (fun M : Matrix ι ι ℝ => x₀ ⬝ᵥ (M *ᵥ x₀)) :=
      ⟨fun M N => by rw [Matrix.add_mulVec, dotProduct_add],
        fun c M => by rw [Matrix.smul_mulVec, dotProduct_smul,
          smul_eq_mul]⟩
    have hsum_lifted :=
      (LinearMap.toContinuousLinearMap (hquad_lin.mk' _)).summable hsum_matrix
    simp only [LinearMap.coe_toContinuousLinearMap',
      IsLinearMap.mk'_apply] at hsum_lifted
    refine hsum_lifted.congr fun k => ?_
    show x₀ ⬝ᵥ (((F ^ k)ᵀ * W * F ^ k) *ᵥ x₀) = quadForm W (F ^ k *ᵥ x₀)
    rw [quadForm, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      dotProduct_mulVec_eq, Matrix.transpose_transpose]

end LinearSystems
