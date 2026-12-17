/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/
import RawLeans.LinearSystems.LQ.Basic

/-!
# The tail value of a finite-horizon linear-quadratic problem

For `x⁺ = Ax + Bu` with stage cost `x'Qs x + u'Ru u`, the tail problem on
the time window `[k, T)` starts from the state `x` at time `k` and chooses
the inputs `u k, …, u (T-1)`:

* `LQSystem.tailTraj x u k j` is the state at time `j ≥ k`
  (`tailTraj_self`, `tailTraj_succ`);
* `LQSystem.tailCost x u k T` is the cost `∑_{j ∈ [k, T)}` of the stages;
* `LQSystem.tailValue x k T` is its infimum over the inputs, the value
  `J_{k|T}(x)` of dynamic programming (no `½` is carried).

The value is a minimum, attained by the time-varying Riccati feedback
(`isLeast_tailCost`), equal to `x'(ric (T - k))x`
(`tailValue_eq_quadForm_ric`), and it depends on `k` and `T` only through
the remaining horizon (`tailValue_shift`: `J_{k|T} = J_{0|T-k}`). The
minimizing inputs are unique on the window (`tailCost_eq_tailValue_iff`).
-/

namespace LinearSystems

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

namespace LQSystem

variable (S : LQSystem ι κ)

/-- The tail trajectory: the state at time `j` of `x⁺ = Ax + Bu` started
from `x` at time `k`, driven by the inputs `u k, u (k+1), …`
(meaningful for `j ≥ k`). -/
def tailTraj (x : ι → ℝ) (u : ℕ → κ → ℝ) (k j : ℕ) : ι → ℝ :=
  S.traj x (fun i => u (k + i)) (j - k)

omit [DecidableEq κ] in
/-- The tail trajectory starts at `x` at time `k`. -/
@[simp]
lemma tailTraj_self (x : ι → ℝ) (u : ℕ → κ → ℝ) (k : ℕ) : S.tailTraj x u k k = x := by
  simp [tailTraj]

omit [DecidableEq κ] in
/-- The tail trajectory follows `x(j+1) = A x(j) + B u(j)` for `j ≥ k`. -/
lemma tailTraj_succ (x : ι → ℝ) (u : ℕ → κ → ℝ) {k j : ℕ} (hj : k ≤ j) :
    S.tailTraj x u k (j + 1) = S.A *ᵥ S.tailTraj x u k j + S.B *ᵥ u j := by
  rw [tailTraj, tailTraj, show j + 1 - k = (j - k) + 1 by omega, traj_succ,
    show k + (j - k) = j by omega]

/-- The tail cost on the window `[k, T)`. -/
noncomputable def tailCost (x : ι → ℝ) (u : ℕ → κ → ℝ) (k T : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ico k T, (quadForm S.Qs (S.tailTraj x u k j) + quadForm S.Ru (u j))

/-- The tail value `J_{k|T}(x)`: the infimum of the tail cost over the
inputs on `[k, T)`. -/
noncomputable def tailValue (x : ι → ℝ) (k T : ℕ) : ℝ :=
  ⨅ u : ℕ → κ → ℝ, S.tailCost x u k T

omit [DecidableEq κ] in
/-- **Time invariance of the tail cost**: the cost on `[k, T)` is the cost
over the horizon `T - k` of the shifted inputs. -/
theorem tailCost_eq_cost (x : ι → ℝ) (u : ℕ → κ → ℝ) (k T : ℕ) :
    S.tailCost x u k T = S.cost x (fun i => u (k + i)) (T - k) := by
  rw [tailCost, Finset.sum_Ico_eq_sum_range, cost]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tailTraj, Nat.add_sub_cancel_left]

/-- **The tail value is attained**: the least tail cost is `x'(ric (T - k))x`,
reached by the time-varying Riccati feedback on the window. -/
theorem isLeast_tailCost (x : ι → ℝ) (k T : ℕ) :
    IsLeast (Set.range fun u => S.tailCost x u k T) (quadForm (S.ric (T - k)) x) := by
  refine ⟨⟨fun j => S.optCtrl x (T - k) (j - k), ?_⟩, ?_⟩
  · -- the Riccati feedback, started at time `k`, attains the value
    change S.tailCost x (fun j => S.optCtrl x (T - k) (j - k)) k T = _
    rw [tailCost_eq_cost]
    simp only [Nat.add_sub_cancel_left]
    exact S.cost_optCtrl x (T - k)
  · -- every input costs at least the value
    rintro _ ⟨u, rfl⟩
    change _ ≤ S.tailCost x u k T
    rw [tailCost_eq_cost]
    exact S.quadForm_ric_le_cost x _ (T - k)

/-- **The tail value is the Riccati quadratic form**:
`J_{k|T}(x) = x'(ric (T - k))x`. -/
theorem tailValue_eq_quadForm_ric (x : ι → ℝ) (k T : ℕ) :
    S.tailValue x k T = quadForm (S.ric (T - k)) x :=
  (S.isLeast_tailCost x k T).isGLB.ciInf_eq

omit [DecidableEq κ] in
/-- **The horizon shift** `J_{k|T} = J_{0|T-k}`: the tail value depends only
on the remaining horizon. -/
theorem tailValue_shift (x : ι → ℝ) (k T : ℕ) :
    S.tailValue x k T = S.tailValue x 0 (T - k) := by
  classical
  rw [tailValue_eq_quadForm_ric, tailValue_eq_quadForm_ric, Nat.sub_zero]

omit [DecidableEq κ] in
/-- The terminal tail value vanishes: `J_{T|T} = 0`. -/
@[simp]
lemma tailValue_self (x : ι → ℝ) (T : ℕ) : S.tailValue x T T = 0 := by
  classical
  rw [tailValue_eq_quadForm_ric, Nat.sub_self, ric_zero, quadForm_zero_left]

/-- **Uniqueness of the optimal inputs**: an input sequence attains the tail
value if and only if it is the time-varying Riccati feedback
`u j = -K(ric (T-1-j)) x(j)` at every time of the window `[k, T)`. -/
theorem tailCost_eq_tailValue_iff (x : ι → ℝ) (u : ℕ → κ → ℝ) (k T : ℕ) :
    S.tailCost x u k T = S.tailValue x k T ↔
      ∀ j ∈ Finset.Ico k T, u j = -(S.gainK (S.ric (T - 1 - j)) *ᵥ S.tailTraj x u k j) := by
  rw [tailValue_eq_quadForm_ric, tailCost_eq_cost,
    S.cost_eq_quadForm_add_sum (T - k) x (fun i => u (k + i)), add_eq_left]
  -- the sum of the Γ-weighted deviations vanishes iff every deviation does
  have hΓ : ∀ i, (S.gainΓ (S.ric (T - k - 1 - i))).PosDef :=
    fun i => S.gainΓ_posDef (S.ric_posSemidef _)
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => (hΓ i).posSemidef.quadForm_nonneg _]
  constructor
  · intro h j hj
    obtain ⟨hkj, hjT⟩ := Finset.mem_Ico.mp hj
    have hi := h (j - k) (Finset.mem_range.mpr (by omega))
    rw [show k + (j - k) = j by omega, show T - k - 1 - (j - k) = T - 1 - j by omega] at hi
    have hdev := (S.gainΓ_posDef (S.ric_posSemidef (T - 1 - j))).eq_zero_of_quadForm_eq_zero hi
    rw [tailTraj]
    exact eq_neg_of_add_eq_zero_left hdev
  · intro h i hi
    have hi' := Finset.mem_range.mp hi
    have hj := h (k + i) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    rw [tailTraj, Nat.add_sub_cancel_left, show T - 1 - (k + i) = T - k - 1 - i by omega]
      at hj
    rw [hj, neg_add_cancel, quadForm_zero_right]

end LQSystem

/-- The scalar problem `x⁺ = u`, stage cost `u²`: from any state at any
time the tail value over an empty window is `0`. -/
example (x : Fin 1 → ℝ) :
    (⟨0, 1, 0, 1, .zero, .one⟩ : LQSystem (Fin 1) (Fin 1)).tailValue x 3 3 = 0 :=
  LQSystem.tailValue_self _ x 3

end LinearSystems
