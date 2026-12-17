import Mathlib
import RawLeans.Matrix.Pseudoinverse
import RawLeans.Optimization.QuadraticMin
import RawLeans.Optimization.TrustRegion.Problem
import RawLeans.Optimization.TrustRegion.Dual
import RawLeans.Optimization.TrustRegion.HardCase
import RawLeans.Optimization.TrustRegion.InequalityDual
import RawLeans.Optimization.TrustRegion.Multiplier
import RawLeans.Optimization.TrustRegion.Pencil
import RawLeans.Optimization.Saddle
set_option linter.style.header false

namespace Optimization

/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/

/-
Lemma 18 (`lem:Lquad`, "Constrained quadratic optimization and its Lagrangian"),
and the assembly of Proposition 15 from Lemmas 16, 17 and 18.

The note gives no proof of prop:conquad itself; it is assembled from the three
lemmas.  That assembly is a step like any other, and a blunder in it would
invalidate prop:conquad even with all three lemmas correct, so it is carried out
here as `conquad` rather than left to the reader.
-/

open Matrix Set

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Lemma 18

`L(w,·)` is affine in `λ` with slope `-½(w'w-1)`, so its infimum over all `λ` is
`V(w)` on `W` and `-∞` off it.  That is what makes (eq:maxmincon) the same
problem as (eq:maxcon), and it is the equality-constrained counterpart of the
computation in `Ineqdual`.
-/

omit [DecidableEq n] in
/-- On `W` the Lagrangian does not depend on `λ`. -/
lemma Lcon_const_on_sphere {D : Matrix n n ℝ} {d : n → ℝ} {w : n → ℝ}
    (hw : w ∈ Wsph n) (l : ℝ) : Lcon D d l w = Vq D d w :=
  Lcon_const_of_unit hw l

omit [DecidableEq n] in
/-- Off `W` the inner infimum over all real `λ` is `-∞`: the multiplier term is
affine in `λ` with nonzero slope. -/
theorem Lcon_unbounded_below_off_sphere {D : Matrix n n ℝ} {d : n → ℝ} {w : n → ℝ}
    (hw : w ∉ Wsph n) (m : ℝ) : ∃ l : ℝ, Lcon D d l w < m := by
  have hne : w ⬝ᵥ w - 1 ≠ 0 := by
    intro h
    exact hw (show w ⬝ᵥ w = 1 by linarith)
  set c : ℝ := (1/2) * (w ⬝ᵥ w - 1) with hc
  have hcne : c ≠ 0 := by
    rw [hc]
    intro h
    apply hne
    linarith [h]
  refine ⟨(Vq D d w - m + 1) / c, ?_⟩
  have hL : ∀ l : ℝ, Lcon D d l w = Vq D d w - l * c := by
    intro l
    simp only [Lcon, Lag, hc]
  rw [hL]
  have : (Vq D d w - m + 1) / c * c = Vq D d w - m + 1 := div_mul_cancel₀ _ hcne
  linarith [this]

/-- **Lemma 18, parts 1 and 3.**  `(eq:maxcon)` and `(eq:maxmincon)` have the
same solutions and the same value.  `w*` from `lem:SPlag` attains both, and the
inner minimization over `λ` is attained at every real `λ`, which is the note's
`λ̲(w_L⁰) = ℝ`. -/
theorem Lquad {D : Matrix n n ℝ} (hD : D.PosSemidef) (d : n → ℝ) {lam : ℝ} {ws : n → ℝ}
    (hnorm : ws ⬝ᵥ ws = 1) (hs : IsSaddle (Lcon D d) univ univ lam ws) :
    -- `w*` solves (eq:maxcon)
    (∀ w ∈ Wsph n, Vq D d w ≤ Vq D d ws)
    -- the inner infimum of (eq:maxmincon) is attained at `w*` for every `λ`
    ∧ (∀ l : ℝ, Lcon D d l ws = Vq D d ws)
    -- and `w*` solves (eq:maxmincon): no `w` has a larger inner infimum
    ∧ (∀ (w : n → ℝ) (mv : ℝ), (∀ l : ℝ, mv ≤ Lcon D d l w) → mv ≤ Vq D d ws) := by
  have hconst : ∀ l : ℝ, Lcon D d l ws = Vq D d ws := Lcon_const_of_unit hnorm
  -- prop:saddle part 1, the attainment-free direction, which is the note's step
  obtain ⟨hleft, -, -, houter⟩ :=
    saddle_strong_duality (V := Lcon D d) (mem_univ lam) (mem_univ ws) hs
  refine ⟨fun w hw => ?_, hconst, fun w mv hmv => ?_⟩
  · have h := hleft w (mem_univ w)
    rw [Lcon_const_on_sphere hw lam, hconst lam] at h
    exact h
  · -- no case split on `w ∈ W`: part 1 bounds every `w` at once
    have h := houter w (mem_univ w) mv (fun l _ => hmv l)
    rwa [hconst lam] at h

/-- **Lemma 18, free standing.**  Its three statements under the lemma's own
hypothesis, `D ≥ 0`, and nothing else.

`Lquad` above takes the saddle point as a hypothesis, which is a CONCLUSION of
lem:SPlag --- convenient for the assembly of prop:conquad, which supplies it,
but not the lemma.  `Hardcase.conquad_saddle_exists` produces it, so the lemma
can be stated as the note states it. -/
theorem Lquad_exists [Nonempty n] {D : Matrix n n ℝ} (hD : D.PosSemidef) (d : n → ℝ) :
    ∃ ws, ws ⬝ᵥ ws = 1
      ∧ (∀ w ∈ Wsph n, Vq D d w ≤ Vq D d ws)
      ∧ (∀ l : ℝ, Lcon D d l ws = Vq D d ws)
      ∧ (∀ (w : n → ℝ) (mv : ℝ), (∀ l : ℝ, mv ≤ Lcon D d l w) → mv ≤ Vq D d ws) := by
  obtain ⟨_, ws, _, _, hn1, hs⟩ := conquad_saddle_exists hD.1 d
  exact ⟨ws, hn1, Lquad hD d hn1 hs⟩

/-! ### Proposition 15, assembled -/

/-- **Proposition 15.**  For every positive semidefinite `D` and every `d`, all
three problems have solutions, the optimizers are as the note states, and the
common value is `-½d'(D-λ*I)⁺d + λ*/2`.

The note leaves this assembly implicit, deriving it from Lemmas 16, 17 and 18;
it is carried out here so that a blunder in the assembly cannot pass unnoticed.
Part 6, the characterization of when `λ_P = ‖D‖`, is
`Ldual.ellFun_min_at_left` and `ellFun_lt_at_left` together with
`Pencil.pencil_eigenvalue_iff`. -/
theorem conquad [Nonempty n] {D : Matrix n n ℝ} (hD : D.PosSemidef) (d : n → ℝ)
    {P : Matrix n n ℝ} :
    ∃ lam ws, (∀ i, hD.1.eigenvalues i ≤ lam)
      -- the multiplier is `λ_P` of (eq:Pdef), which is what makes parts 1 and 2
      -- the note's statements rather than statements about some multiplier
      ∧ IsLambdaP D d lam
      ∧ ws ∈ Wsph n
      -- part 2: `(λ*, w*)` is a saddle point of `L`
      ∧ IsSaddle (Lcon D d) univ univ lam ws
      -- part 3: `w*` solves (eq:maxcon)
      ∧ (∀ w ∈ Wsph n, Vq D d w ≤ Vq D d ws)
      -- part 4: `w*` solves (eq:maxmincon), with the inner infimum attained at
      -- every `λ`
      ∧ (∀ l : ℝ, Lcon D d l ws = Vq D d ws)
      ∧ (∀ (w : n → ℝ) (mv : ℝ), (∀ l : ℝ, mv ≤ Lcon D d l w) → mv ≤ Vq D d ws)
      -- part 5: `λ*` solves (eq:minmaxcon), and the maximizers there are
      -- exactly the stationary points
      ∧ (∀ w, Lcon D d lam w ≤ Vq D d ws)
      ∧ (∀ (l M : ℝ), (∀ w, Lcon D d l w ≤ M) → Vq D d ws ≤ M)
      ∧ (∀ w, (∀ v, Lcon D d lam v ≤ Lcon D d lam w)
            ↔ (D - lam • (1 : Matrix n n ℝ)) *ᵥ w + d = 0)
      -- part 1: the common value, and it is `-½d'(D-λ*I)⁺d + λ*/2`
      ∧ (IsPinv (D - lam • (1 : Matrix n n ℝ)) P →
          (∃ z, (D - lam • (1 : Matrix n n ℝ)) *ᵥ z = d) →
          Vq D d ws = -(1/2) * (d ⬝ᵥ (P *ᵥ d)) + lam / 2) := by
  obtain ⟨lam, ws, hev, hstat, hnorm, hs, hlamP⟩ := conquad_saddle_exists_lambdaP hD.1 d
  have hDsym : Dᵀ = D := Matrix.isHermitian_iff_isSymm.mp hD.1
  have hn : (-(D - lam • (1 : Matrix n n ℝ))).PosSemidef :=
    shift_nonpos_of_ge_eigenvalues hD.1 lam hev
  obtain ⟨hmaxcon, hconst, hmaxmin⟩ := Lquad hD d hnorm hs
  refine ⟨lam, ws, hev, hlamP, hnorm, hs, hmaxcon, hconst, hmaxmin, ?_, ?_,
    fun w => dual_argmax_iff hDsym d hn w, ?_⟩
  · intro w
    rw [← hconst lam]
    exact hs.1 w (mem_univ w)
  · intro l M hM
    rw [← hconst lam]
    exact le_trans (hs.2 l (mem_univ l)) (hM ws)
  · intro hP hd
    rw [← hconst lam]
    exact dLsol hDsym d hP hd hstat

end Optimization
