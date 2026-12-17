import Mathlib
import RawLeans.Matrix.Pseudoinverse
import RawLeans.Optimization.QuadraticMin
import RawLeans.Optimization.TrustRegion.Problem
import RawLeans.Optimization.TrustRegion.DualDerivative
import RawLeans.Optimization.TrustRegion.HardCase
import RawLeans.Optimization.Saddle
import RawLeans.Optimization.TrustRegion.Spalt
set_option linter.style.header false

namespace Optimization

/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/

/-
Proposition 15 part 5, the dual Lagrangian problem (eq:minmaxcon),

    min_λ max_w L(w,λ)        L(w,λ) = ½w'Dw + w'd - ½λ(w'w - 1)

together with the strong duality of part 2 between it and (eq:maxmincon).

The inner maximum is the delicate part: it does NOT exist for every λ.  For
`λ` below the largest eigenvalue of `D` the Lagrangian is unbounded above in `w`
(`no_max_of_lt_eigenvalue`), and even for `λ ≥ ‖D‖` it fails when
`d ∉ R(D - λI)`.  So the outer minimization is over an extended-real-valued
function, exactly as in (eq:Llam).

Rather than introduce `EReal`, the minimality of `λ*` is stated in the form that
handles the missing values automatically:

    for every λ and every upper bound M of L(·,λ),  L(λ*,w*) ≤ M

If the inner problem at `λ` is unbounded there is no such `M` and the clause is
vacuous, which is the correct reading of `+∞`; if it is bounded, `L(λ*,w*)` is
below its value.  Together with `ws` attaining the inner maximum at `λ*`, this
says exactly that `λ*` solves (eq:minmaxcon).

The optimizers of part 5 are then `quadmax_argmax`: the maximizers of `L(·,λ*)`
are exactly the solutions of `(D - λ*I)w + d = 0`, which is the note's
`-(D-λ_P I)⁺d + N(D-λ_P I)` by prop:linalg.
-/

open Matrix Set

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- At a saddle point, `ws` attains the inner maximum of `L(·,λ*)`. -/
theorem dual_inner_max {D : Matrix n n ℝ} {d : n → ℝ} {lam : ℝ} {ws : n → ℝ}
    (hs : IsSaddle (Lcon D d) univ univ lam ws) :
    ∀ w, Lcon D d lam w ≤ Lcon D d lam ws :=
  fun w => hs.1 w (mem_univ w)

omit [DecidableEq n] in
/-- **The dual problem (eq:minmaxcon).**  `λ*` minimizes the inner supremum:
its value is at or below every upper bound of `L(·,λ)`, at every `λ`.  Where the
inner problem is unbounded there is no upper bound and the clause is vacuous,
which is the `+∞` of the note's convention. -/
theorem dual_argmin {D : Matrix n n ℝ} {d : n → ℝ} {lam : ℝ} {ws : n → ℝ}
    (hs : IsSaddle (Lcon D d) univ univ lam ws) (l : ℝ) (M : ℝ)
    (hM : ∀ w, Lcon D d l w ≤ M) :
    Lcon D d lam ws ≤ M :=
  le_trans (hs.2 l (mem_univ l)) (hM ws)

omit [DecidableEq n] in
/-- **Strong duality**, parts 1 and 2.  The value of the dual problem
(eq:minmaxcon) equals the value of the Lagrangian problem (eq:maxmincon), both
equal to `L(λ*,w*)`, and `w*` solves the constrained problem (eq:maxcon).

Symmetry of `D` is not needed: what makes the two agree is that the multiplier
term vanishes on `W`, so `L(·,w*)` is constant. -/
theorem dual_strong_duality {D : Matrix n n ℝ} {d : n → ℝ} {lam : ℝ}
    {ws : n → ℝ} (hs : IsSaddle (Lcon D d) univ univ lam ws) (hnorm : ws ⬝ᵥ ws = 1) :
    -- `L(·,ws)` is constant, so `ws` solves (eq:maxmincon) with value `V(ws)`
    (∀ l : ℝ, Lcon D d l ws = Vq D d ws)
    -- `ws` attains the inner maximum at `λ*`, so that is the value of the dual
    ∧ (∀ w, Lcon D d lam w ≤ Vq D d ws)
    -- and the two agree, which is strong duality
    ∧ Lcon D d lam ws = Vq D d ws := by
  have hconst : ∀ l : ℝ, Lcon D d l ws = Vq D d ws := by
    intro l
    simp only [Lcon, Lag, hnorm]
    ring
  refine ⟨hconst, ?_, hconst lam⟩
  intro w
  rw [← hconst lam]
  exact dual_inner_max hs w

/-- **Part 5, the optimizers.**  For `λ*` at or above the spectrum, the
maximizers of `L(·,λ*)` are exactly the stationary points, which by prop:linalg
is `-(D-λ*I)⁺d + N(D-λ*I)`. -/
theorem dual_argmax_iff {D : Matrix n n ℝ} (hD : Dᵀ = D) (d : n → ℝ) {lam : ℝ}
    (hn : (-(D - lam • (1 : Matrix n n ℝ))).PosSemidef) (w : n → ℝ) :
    (∀ v, Lcon D d lam v ≤ Lcon D d lam w)
      ↔ (D - lam • (1 : Matrix n n ℝ)) *ᵥ w + d = 0 := by
  have hSsym : (D - lam • (1 : Matrix n n ℝ))ᵀ = D - lam • (1 : Matrix n n ℝ) :=
    shift_transpose hD lam
  have hL : ∀ v, Lcon D d lam v = Vq (D - lam • (1 : Matrix n n ℝ)) d v + lam / 2 :=
    fun v => Lcon_eq D d lam v
  constructor
  · intro h
    refine (quadmax_argmax hSsym hn w).mp fun v => ?_
    have := h v
    rw [hL v, hL w] at this
    linarith
  · intro hst v
    have := (quadmax_argmax hSsym hn w).mpr hst v
    rw [hL v, hL w]
    linarith

/-- **The inner maximum fails below the spectrum**, so the outer minimization
of (eq:minmaxcon) is genuinely extended-real valued and the restriction to
`λ ≥ ‖D‖` in part 1 of lem:dLquad is not a convention. -/
theorem dual_no_inner_max {D : Matrix n n ℝ} (hD : D.IsHermitian) (d : n → ℝ)
    {lam : ℝ} {j : n} (hlt : lam < hD.eigenvalues j) :
    ¬ ∃ w0 : n → ℝ, ∀ v, Lcon D d lam v ≤ Lcon D d lam w0 := by
  rintro ⟨w0, hmax⟩
  refine no_max_of_lt_eigenvalue hD d hlt ⟨w0, fun v => ?_⟩
  have := hmax v
  rw [Lcon_eq D d lam v, Lcon_eq D d lam w0] at this
  linarith

/-- **Part 5, assembled.**  For every symmetric positive semidefinite `D` and
every `d`, the dual problem (eq:minmaxcon) has a solution `(λ*, w*)`: `w*`
attains the inner maximum at `λ*`, `λ*` is minimal in the sense above, the
maximizers at `λ*` are exactly the stationary points, and the value is `V(w*)`,
which is also the value of (eq:maxcon) and (eq:maxmincon). -/
theorem conquad_dual_exists [Nonempty n] {D : Matrix n n ℝ} (hD : D.IsHermitian)
    (d : n → ℝ) :
    ∃ lam ws, (∀ i, hD.eigenvalues i ≤ lam)
      ∧ ws ⬝ᵥ ws = 1
      ∧ (∀ w, Lcon D d lam w ≤ Lcon D d lam ws)
      ∧ (∀ l M : ℝ, (∀ w, Lcon D d l w ≤ M) → Lcon D d lam ws ≤ M)
      ∧ (∀ w, (∀ v, Lcon D d lam v ≤ Lcon D d lam w)
            ↔ (D - lam • (1 : Matrix n n ℝ)) *ᵥ w + d = 0)
      ∧ Lcon D d lam ws = Vq D d ws := by
  obtain ⟨lam, ws, hlam, hstat, hnorm, hs⟩ := conquad_saddle_exists hD d
  have hDsym : Dᵀ = D := Matrix.isHermitian_iff_isSymm.mp hD
  have hn : (-(D - lam • (1 : Matrix n n ℝ))).PosSemidef :=
    shift_nonpos_of_ge_eigenvalues hD lam hlam
  obtain ⟨-, -, hval⟩ := dual_strong_duality hs hnorm
  exact ⟨lam, ws, hlam, hnorm, dual_inner_max hs,
    fun l M hM => dual_argmin hs l M hM,
    fun w => dual_argmax_iff hDsym d hn w, hval⟩

end Optimization
