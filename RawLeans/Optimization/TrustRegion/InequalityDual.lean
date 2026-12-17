import Mathlib
import RawLeans.Matrix.Pseudoinverse
import RawLeans.Optimization.QuadraticMin
import RawLeans.Optimization.TrustRegion.Problem
import RawLeans.Optimization.TrustRegion.HardCase
import RawLeans.Optimization.Saddle
set_option linter.style.header false

namespace Optimization

/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/

/-
Proposition 21 (`prop:ineqdual`, "Strong duality of inequality constrained
optimization"), new in v3.  The equality constraint `w'w = 1` is replaced by the
inequality `w'w ≤ 1`:

    W_f = {w : w'w ≤ 1}
    (eq:maxWf)     max_{w ∈ W_f} V(w)
    (eq:maxminLf)  max_w inf_{λ ≥ 0} L(w,λ)
    (eq:minmaxLf)  min_{λ ≥ 0} max_w L(w,λ)

with the same `L(w,λ) = V(w) - ½λ(w'w - 1)` as prop:conquad.

The note proves this by comparing three minimizations over nested sets of `λ`.
Here it comes out of the saddle point directly.  `conquad_saddle_exists` gives
`(λ*, w*)` with `λ* ≥ ‖D‖` and `(w*)'w* = 1`, and `λ* ≥ 0` because `D ≥ 0`.
Two observations then finish it:

* on `W_f` the multiplier term is nonnegative, since `λ* ≥ 0` and `w'w - 1 ≤ 0`,
  so `V(w) ≤ L(w,λ*) ≤ L(w*,λ*) = V(w*)`.  Hence `w*` solves (eq:maxWf): the
  maximum over the BALL is attained on the sphere.  That is what convexity of
  `V` says, and the saddle point delivers it with no separate argument.

* the saddle inequality `∀ l, L(w*,λ*) ≤ L(w*,l)` restricts to `l ≥ 0`
  unchanged, so `(λ*, w*)` is a saddle point of the restricted problem too.

Extended-real values are handled as in `Dual`: the inner problems that are not
attained appear only through bounds, so the clause about them is vacuous exactly
when the value is `±∞`.
-/

open Matrix Set

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The inequality constraint set `W_f = {w : w'w ≤ 1}`. -/
def Wball (n : Type*) [Fintype n] : Set (n → ℝ) := {w | w ⬝ᵥ w ≤ 1}

omit [DecidableEq n] in
/-- On `W_f`, with `λ ≥ 0`, the multiplier term is nonnegative. -/
lemma Vq_le_Lcon {D : Matrix n n ℝ} {d : n → ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    {w : n → ℝ} (hw : w ∈ Wball n) : Vq D d w ≤ Lcon D d lam w := by
  have hw1 : w ⬝ᵥ w ≤ 1 := hw
  simp only [Lcon, Lag]
  nlinarith [hlam, hw1]

omit [DecidableEq n] in
/-- `L(w*,·)` is constant when `(w*)'w* = 1`, so the inner infimum of
(eq:maxminLf) is attained at `w*` with value `V(w*)`. -/
lemma Lcon_const_of_unit {D : Matrix n n ℝ} {d : n → ℝ} {ws : n → ℝ}
    (hnorm : ws ⬝ᵥ ws = 1) (l : ℝ) : Lcon D d l ws = Vq D d ws := by
  simp only [Lcon, Lag, hnorm]
  ring

omit [DecidableEq n] in
/-- **Off `W_f` the inner infimum is `-∞`.**  `L(w,·)` is unbounded below on
`λ ≥ 0`, which is why (eq:maxminLf) is written with an infimum rather than a
minimum. -/
theorem Lcon_unbounded_below_of_notMem {D : Matrix n n ℝ} {d : n → ℝ} {w : n → ℝ}
    (hw : w ∉ Wball n) (m : ℝ) : ∃ l : ℝ, 0 ≤ l ∧ Lcon D d l w < m := by
  have hw1 : 1 < w ⬝ᵥ w := lt_of_not_ge hw
  set c : ℝ := (1/2) * (w ⬝ᵥ w - 1) with hc
  have hcpos : 0 < c := by rw [hc]; linarith
  set t : ℝ := (Vq D d w - m) / c + 1 with ht
  refine ⟨max 0 t, le_max_left _ _, ?_⟩
  have hlt : (Vq D d w - m) / c < max 0 t :=
    lt_of_lt_of_le (by rw [ht]; linarith) (le_max_right _ _)
  have hmul : Vq D d w - m < (max 0 t) * c := (div_lt_iff₀ hcpos).mp hlt
  have hL : Lcon D d (max 0 t) w = Vq D d w - (max 0 t) * c := by
    simp only [Lcon, Lag, hc]
  rw [hL]
  linarith

/-- **Proposition 21.**  For every `D ≥ 0` and every `d`, solutions to
(eq:maxWf), (eq:maxminLf) and (eq:minmaxLf) exist, and the latter two satisfy
strong duality: both have value `V(w*)`, attained at `(λ*, w*)`. -/
theorem ineqdual [Nonempty n] {D : Matrix n n ℝ} (hD : D.PosSemidef) (d : n → ℝ) :
    ∃ lam ws, 0 ≤ lam ∧ ws ∈ Wball n
      -- (eq:maxWf): `w*` maximizes `V` over the ball
      ∧ (∀ w ∈ Wball n, Vq D d w ≤ Vq D d ws)
      -- (eq:maxminLf): the inner infimum at `w*` is attained, with value `V(w*)`
      ∧ (∀ l : ℝ, Lcon D d l ws = Vq D d ws)
      -- and no `w` does better: every lower bound of the inner infimum is `≤ V(w*)`
      ∧ (∀ (w : n → ℝ) (mv : ℝ), (∀ l : ℝ, 0 ≤ l → mv ≤ Lcon D d l w) → mv ≤ Vq D d ws)
      -- (eq:minmaxLf): `w*` attains the inner maximum at `λ*`, with value `V(w*)`
      ∧ (∀ w, Lcon D d lam w ≤ Vq D d ws)
      -- and no `λ ≥ 0` does better
      ∧ (∀ l : ℝ, 0 ≤ l → ∀ M : ℝ, (∀ w, Lcon D d l w ≤ M) → Vq D d ws ≤ M) := by
  obtain ⟨lam, ws, hev, hstat, hnorm, hs⟩ := conquad_saddle_exists hD.1 d
  -- `λ* ≥ 0` because the eigenvalues of a positive semidefinite matrix are
  have hlam0 : 0 ≤ lam := by
    obtain ⟨i⟩ := ‹Nonempty n›
    exact le_trans (hD.eigenvalues_nonneg i) (hev i)
  have hconst : ∀ l : ℝ, Lcon D d l ws = Vq D d ws := Lcon_const_of_unit hnorm
  have hmaxw : ∀ w, Lcon D d lam w ≤ Lcon D d lam ws := fun w => hs.1 w (mem_univ w)
  have hminl : ∀ l : ℝ, Lcon D d lam ws ≤ Lcon D d l ws := fun l => hs.2 l (mem_univ l)
  have hwsW : ws ∈ Wball n := by
    show ws ⬝ᵥ ws ≤ 1
    rw [hnorm]
  refine ⟨lam, ws, hlam0, hwsW, ?_, hconst, ?_, ?_, ?_⟩
  · -- (eq:maxWf)
    intro w hw
    calc Vq D d w ≤ Lcon D d lam w := Vq_le_Lcon hlam0 hw
      _ ≤ Lcon D d lam ws := hmaxw w
      _ = Vq D d ws := hconst lam
  · -- (eq:maxminLf), the bound
    intro w mv hmv
    calc mv ≤ Lcon D d lam w := hmv lam hlam0
      _ ≤ Lcon D d lam ws := hmaxw w
      _ = Vq D d ws := hconst lam
  · -- (eq:minmaxLf), the inner maximum
    intro w
    rw [← hconst lam]
    exact hmaxw w
  · -- (eq:minmaxLf), minimality over `λ ≥ 0`
    intro l _ M hM
    calc Vq D d ws = Lcon D d lam ws := (hconst lam).symm
      _ ≤ Lcon D d l ws := hminl l
      _ ≤ M := hM ws

end Optimization
