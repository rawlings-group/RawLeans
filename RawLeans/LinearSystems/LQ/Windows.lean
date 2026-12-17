import RawLeans.LinearSystems.LQ.Basic

/-!
# LQ costs over windows and fixed-gain rollouts

The horizon-splitting and restart identities of the LQ cost, and the
telescoped closed-loop cost at a Riccati fixed point.
-/

namespace LinearSystems

open Matrix


variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

namespace LQSystem

variable (S : LQSystem ι κ)

section FixedPoint

variable {P : Matrix ι ι ℝ}

/-- At a Riccati fixed point, one closed-loop step pays exactly the drop of
the value function. -/
lemma stage_closed_loop_eq (hP : P.PosSemidef) (hfix : S.step P = P)
    (x : ι → ℝ) :
    quadForm S.Qs x + quadForm S.Ru (-(S.gainK P *ᵥ x))
      = quadForm P x - quadForm P (S.Acl P *ᵥ x) := by
  have hb := S.bellman_step hP x (-(S.gainK P *ᵥ x))
  rw [hfix] at hb
  have h1 : S.A *ᵥ x + S.B *ᵥ (-(S.gainK P *ᵥ x)) = S.Acl P *ᵥ x := by
    rw [Matrix.mulVec_neg, Acl, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec]
    abel
  have h2 : (-(S.gainK P *ᵥ x)) + S.gainK P *ᵥ x = 0 := by abel
  rw [h1, h2, quadForm_zero_right] at hb
  linarith

/-- The trajectory under the frozen optimal gain is the closed-loop power
rollout. -/
lemma traj_fixedGain [DecidableEq ι] (x₀ : ι → ℝ) : ∀ k,
    S.traj x₀ (fun j => -(S.gainK P *ᵥ (S.Acl P ^ j *ᵥ x₀))) k
      = S.Acl P ^ k *ᵥ x₀
  | 0 => by simp
  | k + 1 => by
    rw [traj_succ, traj_fixedGain x₀ k]
    have hstep : S.Acl P ^ (k + 1) *ᵥ x₀ = S.Acl P *ᵥ (S.Acl P ^ k *ᵥ x₀) := by
      rw [Matrix.mulVec_mulVec, ← pow_succ']
    rw [hstep, Acl, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_neg]
    abel

/-- **Telescoped closed-loop cost**: rolling out the frozen
optimal gain from a Riccati fixed point costs exactly the drop of the
value function over the horizon. -/
theorem cost_fixedGain [DecidableEq ι] (hP : P.PosSemidef) (hfix : S.step P = P)
    (x₀ : ι → ℝ) (T : ℕ) :
    S.cost x₀ (fun j => -(S.gainK P *ᵥ (S.Acl P ^ j *ᵥ x₀))) T
      = quadForm P x₀ - quadForm P (S.Acl P ^ T *ᵥ x₀) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [cost, Finset.sum_range_succ, ← cost, ih, S.traj_fixedGain x₀ T,
      S.stage_closed_loop_eq hP hfix]
    have h1 : S.Acl P *ᵥ (S.Acl P ^ T *ᵥ x₀) = S.Acl P ^ (T + 1) *ᵥ x₀ := by
      rw [Matrix.mulVec_mulVec, ← pow_succ']
    rw [h1]
    ring

end FixedPoint


section Restart

omit [DecidableEq κ] in
/-- The tail of a trajectory is the trajectory of the restarted problem. -/
lemma traj_restart (x₀ : ι → ℝ) (u : ℕ → κ → ℝ) (s : ℕ) : ∀ k,
    S.traj x₀ u (s + k) = S.traj (S.traj x₀ u s) (fun j => u (s + j)) k
  | 0 => rfl
  | k + 1 => by
    rw [show s + (k + 1) = (s + k) + 1 from rfl, traj_succ,
      traj_restart x₀ u s k, traj_succ]

omit [DecidableEq κ] in
/-- Splitting a cost at an intermediate time. -/
lemma cost_add (x₀ : ι → ℝ) (u : ℕ → κ → ℝ) (s M : ℕ) :
    S.cost x₀ u (s + M)
      = S.cost x₀ u s
        + S.cost (S.traj x₀ u s) (fun j => u (s + j)) M := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hsucc : S.cost (S.traj x₀ u s) (fun j => u (s + j)) (M + 1)
        = S.cost (S.traj x₀ u s) (fun j => u (s + j)) M
          + (quadForm S.Qs (S.traj (S.traj x₀ u s) (fun j => u (s + j)) M)
            + quadForm S.Ru (u (s + M))) := by
      rw [cost, Finset.sum_range_succ, ← cost]
    rw [show s + (M + 1) = (s + M) + 1 from rfl, cost, Finset.sum_range_succ,
      ← cost, ih, hsucc, S.traj_restart x₀ u s M]
    ring

/-- Every window of a cost dominates the windowed value. -/
lemma quadForm_ric_traj_le_cost (x₀ : ι → ℝ) (u : ℕ → κ → ℝ) {s M T : ℕ}
    (h : s + M ≤ T) :
    quadForm (S.ric M) (S.traj x₀ u s) ≤ S.cost x₀ u T := by
  have h1 : quadForm (S.ric M) (S.traj x₀ u s)
      ≤ S.cost (S.traj x₀ u s) (fun j => u (s + j)) M :=
    S.quadForm_ric_le_cost _ _ M
  have h2 : S.cost x₀ u (s + M) ≤ S.cost x₀ u T := S.cost_mono x₀ u h
  have h3 := S.cost_add x₀ u s M
  have h4 : 0 ≤ S.cost x₀ u s :=
    Finset.sum_nonneg fun k _ => S.stage_nonneg _ _
  linarith

omit [DecidableEq κ] in
/-- A cost over `J` windows of length `M` is the sum of the windowed
restarted costs. -/
lemma cost_eq_sum_windows (x₀ : ι → ℝ) (u : ℕ → κ → ℝ) (M : ℕ) : ∀ J,
    S.cost x₀ u (J * M)
      = ∑ j ∈ Finset.range J,
          S.cost (S.traj x₀ u (j * M)) (fun r => u (j * M + r)) M
  | 0 => by simp
  | J + 1 => by
    rw [show (J + 1) * M = J * M + M from by ring, S.cost_add x₀ u (J * M) M,
      cost_eq_sum_windows x₀ u M J, Finset.sum_range_succ]

end Restart

end LQSystem

end LinearSystems
