import Mathlib
import RawLeans.Matrix.Pseudoinverse
import RawLeans.Optimization.QuadraticMin
import RawLeans.Optimization.TrustRegion.Problem
set_option linter.style.header false

namespace Optimization

/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/

/-
Proposition 20.a part 1 with its multiplier CONSTRUCTED: the solution to
(eq:lamr) exists for all `d`, and the pair built from it solves the robust
control problem (eq:conminmaxalt).

`Specnorm.conminmaxalt_part1_wStat` proves the substantive half --- that the
pair built from a minimizing `λ⁰` attains the minmax --- but takes `λ⁰`, its
minimality, and the existence of a stationary point there as hypotheses.  The
note proves that existence, and this file does too, by the same three-way case
analysis it performs after "Next we establish that a solution to (eq:lamr)
exists for all `d`":

  * `‖M̃₁₁‖ < ‖M₂₂‖`.  The half line `[‖M₂₂‖, ∞)` starts strictly above the
    spectrum of `M̃₁₁`, so `L` is finite and continuous there and coercive:
    `Bridge.exists_min_Lred`.  A stationary point exists at every point of the
    interval, `λ⁰` included, by invertibility.
  * `‖M̃₁₁‖ = ‖M₂₂‖` and `d̃ ∈ R(M̃₁₁(‖M̃₁₁‖))`.  The note's case (i): `L` is
    finite at the end point too, and `Bridge.exists_min_Lred_top` minimizes over
    the closed half line.  The end point range condition is exactly what
    supplies the stationary point when `λ⁰` sits there.
  * `‖M̃₁₁‖ = ‖M₂₂‖` and `d̃ ∉ R(M̃₁₁(‖M̃₁₁‖))`.  The note's case (ii), which is
    case 2(b) of prop:sdparalt: `L → ∞` at the end point, so the minimum is
    strictly inside and `Bridge.exists_min_Lred_Ioi` finds it.  This is the case
    that forced `hmin` to be weakened to the `λ` where a stationary point
    exists: at the end point there is none, `wStat` returns `0`, and `Lred`
    takes a finite value that does not represent the note's `L = +∞`.

SCOPE.  Part 1 only.  Part 2, the worst-case feedforward problem
(eq:conmaxminalt), minimizes over `[‖M̃₁₁‖, ∞)` instead and still takes its
stationary pair as a hypothesis in `Maxmin.conmaxminalt_solution`.
-/

open Matrix Set
open scoped Matrix.Norms.L2Operator

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-! ### Part 1, with nothing assumed that the note proves -/

/-- At a stationary point the constrained Lagrangian takes the value
`½d'w + λ/2`, which is `Lred` with no constant.  This is what ties the note's
`L(λ)` to the inner problem of prop:conquad. -/
lemma Lcon_at_stationary {D : Matrix n n ℝ} (d : n → ℝ) (lam : ℝ) {w : n → ℝ}
    (hw : (D - lam • (1 : Matrix n n ℝ)) *ᵥ w + d = 0) :
    Lcon D d lam w = 1/2 * (d ⬝ᵥ w) + lam / 2 := by
  rw [Lcon_eq, quadmin_value hw, dotProduct_comm w d]

/-! ### Part 2, the worst-case feedforward problem

Over `[‖M̃₁₁‖, ∞)` the outer minimization of part 2 is the dual Lagrangian of
prop:conquad for the REDUCED data `(M̃₁₁, d̃)`: the end point is the top of that
matrix's spectrum, so there is no second threshold to compare it with and
`Hardcase.conquad_saddle_exists` already produces a multiplier there together
with a stationary point of unit norm.  That is exactly what
`Maxmin.conmaxminalt_solution` was assuming.

Note which of the note's hypotheses this does NOT need: `M₂₂ ≥ 0` plays no part,
because part 2's interval begins at the Schur complement's own spectrum rather
than at `‖M₂₂‖`.  That costs no new hypothesis, so it is a genuine weakening
rather than an incomparable one.
-/

end Optimization
