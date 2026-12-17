import Mathlib
import RawLeans.Matrix.Pseudoinverse
set_option linter.style.header false

namespace Optimization

/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/

/-
Proposition 7 (`prop:conlag`, "Constrained minimization and Lagrangian minmax").

The inner supremum is `+∞` off `U`, so the outer problem is genuinely
extended-real valued; `EReal` is used rather than assuming boundedness away.
Note ρ is NOT required to be nonnegative, exactly as the paper stresses.
-/

open Set

variable {E : Type*} [TopologicalSpace E] {V ρ : E → ℝ} {U : Set E}

/-- `L(u, λ) = V(u) - λ ρ(u)`. -/
noncomputable def Lag (V ρ : E → ℝ) (u : E) (lam : ℝ) : ℝ := V u - lam * ρ u

/-- `sup_λ L(u,λ)`, valued in `EReal` since it is `⊤` off `U`. -/
noncomputable def innerSup (V ρ : E → ℝ) (u : E) : EReal := ⨆ lam : ℝ, ((Lag V ρ u lam : ℝ) : EReal)

/-- On `U` the Lagrangian is constant in `λ`, so **every** `λ` is a maximizer:
the paper's `λ̄(u) = ℝ`. -/
theorem lag_const_on (hρ : ∀ u, ρ u = 0 ↔ u ∈ U) {u : E} (hu : u ∈ U) (lam : ℝ) :
    Lag V ρ u lam = V u := by
  simp [Lag, (hρ u).mpr hu]

theorem innerSup_of_mem (hρ : ∀ u, ρ u = 0 ↔ u ∈ U) {u : E} (hu : u ∈ U) :
    innerSup V ρ u = (V u : EReal) := by
  simp [innerSup, lag_const_on hρ hu]

/-- Off `U` the inner supremum is `⊤`, whatever the sign of `ρ(u)`. -/
theorem innerSup_of_notMem (hρ : ∀ u, ρ u = 0 ↔ u ∈ U) {u : E} (hu : u ∉ U) :
    innerSup V ρ u = ⊤ := by
  have hne : ρ u ≠ 0 := fun h => hu ((hρ u).mp h)
  rw [innerSup, iSup_eq_top]
  intro b hb
  -- reduce to a real bound `r`
  obtain ⟨r, hr⟩ : ∃ r : ℝ, b ≤ (r : EReal) := by
    induction b with
    | bot => exact ⟨0, bot_le⟩
    | coe x => exact ⟨x, le_rfl⟩
    | top => exact absurd hb (lt_irrefl _)
  refine ⟨-(r + 1 - V u) / ρ u, lt_of_le_of_lt hr ?_⟩
  have hL : Lag V ρ u (-(r + 1 - V u) / ρ u) = r + 1 := by
    simp only [Lag]
    field_simp
    ring
  rw [hL]
  exact_mod_cast lt_add_one r

/-- **Proposition 7, parts 1 and 2.**  Both problems have solutions, the values
agree, and the minimizing sets agree. -/
theorem conlag (hU : IsCompact U) (hne : U.Nonempty) (hV : ContinuousOn V U)
    (hρ : ∀ u, ρ u = 0 ↔ u ∈ U) :
    ∃ u0 ∈ U, (∀ u ∈ U, V u0 ≤ V u) ∧ (⨅ u, innerSup V ρ u) = (V u0 : EReal) := by
  obtain ⟨u0, hu0, hmin⟩ := hU.exists_isMinOn hne hV
  rw [isMinOn_iff] at hmin
  refine ⟨u0, hu0, hmin, le_antisymm ?_ ?_⟩
  · exact le_of_le_of_eq (iInf_le _ u0) (innerSup_of_mem hρ hu0)
  · refine le_iInf fun u => ?_
    by_cases hu : u ∈ U
    · rw [innerSup_of_mem hρ hu]; exact_mod_cast hmin u hu
    · rw [innerSup_of_notMem hρ hu]; exact le_top

/-- The minimizers of the Lagrangian problem are exactly the minimizers of the
constrained problem: the paper's `u* = u⁰`. -/
theorem conlag_argmin (hU : IsCompact U) (hne : U.Nonempty) (hV : ContinuousOn V U)
    (hρ : ∀ u, ρ u = 0 ↔ u ∈ U) (u : E) :
    (innerSup V ρ u = ⨅ u', innerSup V ρ u') ↔ (u ∈ U ∧ ∀ v ∈ U, V u ≤ V v) := by
  obtain ⟨u0, hu0, hmin, hval⟩ := conlag hU hne hV hρ
  rw [hval]
  constructor
  · intro h
    by_cases hu : u ∈ U
    · refine ⟨hu, fun v hv => ?_⟩
      rw [innerSup_of_mem hρ hu] at h
      have : V u = V u0 := by exact_mod_cast h
      rw [this]; exact hmin v hv
    · rw [innerSup_of_notMem hρ hu] at h
      exact absurd h (by simp)
  · rintro ⟨hu, hle⟩
    rw [innerSup_of_mem hρ hu]
    exact_mod_cast le_antisymm (hle u0 hu0) (hmin u hu)

/-! ### Statement 3: the maximization problem -/

/-- `inf_λ L(u,λ)`, which is `⊥` off `U`. -/
noncomputable def innerInf (V ρ : E → ℝ) (u : E) : EReal := ⨅ lam : ℝ, ((Lag V ρ u lam : ℝ) : EReal)

theorem innerInf_of_mem (hρ : ∀ u, ρ u = 0 ↔ u ∈ U) {u : E} (hu : u ∈ U) :
    innerInf V ρ u = (V u : EReal) := by
  simp [innerInf, lag_const_on hρ hu]

theorem innerInf_of_notMem (hρ : ∀ u, ρ u = 0 ↔ u ∈ U) {u : E} (hu : u ∉ U) :
    innerInf V ρ u = ⊥ := by
  have hne : ρ u ≠ 0 := fun h => hu ((hρ u).mp h)
  rw [innerInf, iInf_eq_bot]
  intro b hb
  obtain ⟨r, hr⟩ : ∃ r : ℝ, (r : EReal) ≤ b := by
    induction b with
    | bot => exact absurd hb (lt_irrefl _)
    | coe x => exact ⟨x, le_rfl⟩
    | top => exact ⟨0, le_top⟩
  refine ⟨-(r - 1 - V u) / ρ u, lt_of_lt_of_le ?_ hr⟩
  have hL : Lag V ρ u (-(r - 1 - V u) / ρ u) = r - 1 := by
    simp only [Lag]
    field_simp
    ring
  rw [hL]
  exact_mod_cast sub_one_lt r

/-- **Proposition 7, statement 3.** -/
theorem conlag_max (hU : IsCompact U) (hne : U.Nonempty) (hV : ContinuousOn V U)
    (hρ : ∀ u, ρ u = 0 ↔ u ∈ U) :
    ∃ u0 ∈ U, (∀ u ∈ U, V u ≤ V u0) ∧ (⨆ u, innerInf V ρ u) = (V u0 : EReal) := by
  obtain ⟨u0, hu0, hmax⟩ := hU.exists_isMaxOn hne hV
  rw [isMaxOn_iff] at hmax
  refine ⟨u0, hu0, hmax, le_antisymm ?_ ?_⟩
  · refine iSup_le fun u => ?_
    by_cases hu : u ∈ U
    · rw [innerInf_of_mem hρ hu]; exact_mod_cast hmax u hu
    · rw [innerInf_of_notMem hρ hu]; exact bot_le
  · exact le_of_eq_of_le (innerInf_of_mem hρ hu0).symm (le_iSup _ u0)

/-- The identity underlying the paper's "apply statements 1 and 2 to `-V` and
replace `λ` by `-λ`". -/
theorem lag_neg (V ρ : E → ℝ) (u : E) (lam : ℝ) :
    Lag (fun x => -V x) ρ u (-lam) = -(Lag V ρ u lam) := by
  simp only [Lag]; ring

end Optimization
