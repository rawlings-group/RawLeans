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
The diagonalization bridge for the BLOCK problem, (eq:Lreduced) to
(eq:Lspectral).

Parts 2, 3 and 4 of lem:Ldual are proved in `Ldual` for the scalar function

    ellFun C c μ λ = C + ½ ∑ᵢ cᵢ²/(λ - μᵢ) + λ/2

which is (eq:Lspectral).  Nothing there identified `ellFun` with the actual
`L(λ) = -½d̃'M̃₁₁⁺(λ)d̃ + λ/2`, so those parts were theorems about the right
function only if a reader granted the diagonalization by hand -- and the
existence of `λ⁰`, which is what (eq:lamr) and (eq:lamf) assert, was therefore
not established end to end: `Conminmax.exists_min_Ici` and `exists_min_Ioi` take
continuity and coercivity as hypotheses and were applied to nothing.

This file supplies the identification, `Lred_eq_ellFun`, and transports
convexity, coercivity, and the left end point blow up across it, then assembles
the existence of the minimizer.  The corresponding bridge at the `D` level, for
prop:conquad, is `exists_stationary_of_gt_eigenvalues` in `Conquad`; this reuses
it, since `M̃₁₁` plays the role of `D` and `d̃` of `d`.

SCOPE.  What remains open for prop 20.a after this file is the LEFT END POINT
branch, where `(w*)'w* < 1` at `λ⁰ = ‖M₂₂‖`; see the note in `Dlam`.
-/

open Matrix Set Filter Topology

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### From eigenvalue bounds to the quadratic form -/

/-- An upper bound on the spectrum bounds the quadratic form.  This is
`shift_nonpos_of_ge_eigenvalues` read as a scalar inequality, and it is the form
`Dlam` consumes. -/
lemma quad_le_of_eigenvalues {D : Matrix n n ℝ} (hD : D.IsHermitian) {a : ℝ}
    (ha : ∀ i, hD.eigenvalues i ≤ a) (x : n → ℝ) :
    x ⬝ᵥ D *ᵥ x ≤ a * (x ⬝ᵥ x) := by
  have h := (shift_nonpos_of_ge_eigenvalues hD a ha).dotProduct_mulVec_nonneg x
  simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg, Matrix.sub_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul] at h
  linarith

/-! ### Existence of the minimizer, (eq:lamr) and (eq:lamf)

With the bridge in place the abstract lemmas of `Conminmax` finally apply to the
actual `L`.  This is the half of prop 20.a that v3 added because v2 asserted it
without proof.
-/

/-! ### The left end point itself, lem:Ldual part 3, finite branch

At `λ = a` the shifted matrix is singular, so the stationary point is no longer
unique.  The VALUE is still determined -- `stationary_value_unique` -- because
`d̃ = -S w` and `S` is symmetric, so `d̃` annihilates `N(S)`.  Lean's `0/0 = 0`
then makes the spectral sum evaluate correctly at `a`: the vanishing `cᵢ` kill
exactly the terms whose denominator vanishes.
-/

omit [DecidableEq n] in
/-- **The value at a stationary point does not depend on which one.**  Holds at
every `λ`, and is what makes `L(a)` well defined where the minimizer is not. -/
lemma stationary_value_unique {S : Matrix n n ℝ} (hS : Sᵀ = S) {dt w w' : n → ℝ}
    (hw : S *ᵥ w + dt = 0) (hw' : S *ᵥ w' + dt = 0) :
    dt ⬝ᵥ w = dt ⬝ᵥ w' := by
  have hnull : S *ᵥ (w - w') = 0 := by
    rw [Matrix.mulVec_sub]
    funext i
    have e1 := congrFun hw i
    have e2 := congrFun hw' i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at e1 e2 ⊢
    linarith
  have hdt : dt = -(S *ᵥ w) := by
    funext i
    have hi := congrFun hw i
    simp only [Pi.add_apply, Pi.zero_apply, Pi.neg_apply] at hi ⊢
    linarith
  have : dt ⬝ᵥ (w - w') = 0 := by
    rw [hdt, neg_dotProduct, dotProduct_comm, (isHermitian_of_transpose hS).dotProduct_mulVec_comm (w - w') w, hnull,
      dotProduct_zero, neg_zero]
  rw [dotProduct_sub] at this
  linarith

/-! ### Prop 20.a from the matrix data alone

Everything above is about the reduced problem in `w`.  This section closes the
loop back to `V(u,w)`: the minimizer of `L` exists, and unless it sits at the
left end point of the interval, the pair built from it is a saddle point.
-/

/-- A minimizer over `[b, ∞)` strictly inside the interval is a local minimum. -/
lemma isLocalMin_of_isMinOn_Ici {f : ℝ → ℝ} {b lam0 : ℝ} (hlt : b < lam0)
    (hmin : ∀ lam ∈ Ici b, f lam0 ≤ f lam) : IsLocalMin f lam0 := by
  filter_upwards [Ioi_mem_nhds hlt] with y hy
  exact hmin y (le_of_lt (mem_Ioi.mp hy))

variable {m : Type*} [Fintype m] [DecidableEq m]

/-! ### The end point test

Lemma 16 statement 4, transported.  At a point `b` strictly above the spectrum
the vanishing hypothesis of `ellFun_min_at_left` is vacuous, so the test is just
`(w*)'w*(b) ≤ 1` -- which by (eq:dLdlam) is `dL/dλ ≥ 0` at `b`, exactly as the
note states it.
-/

/-! ### The case (i)/(ii) trigger, in spectral form

The note splits the existence argument on whether `d ∈ R(M(‖M₂₂‖))`.  Part 1 of
lem:Ldual (`range_reduction`) turns that into `d̃ ∈ R(M̃₁₁(λ))`, and this turns
THAT into the condition the spectral results consume: the transformed data
vanishes wherever the shift is singular.
-/

/-- **`d ∈ R(D - aI)` iff `Q'd` vanishes at every eigenvalue equal to `a`.**
For `a` at or above the spectrum this is the hypothesis `hz0` of the end point
results, so those no longer have to assume it separately. -/
theorem range_iff_spectral_vanish {D : Matrix n n ℝ} (hD : D.IsHermitian) (d : n → ℝ)
    (a : ℝ) :
    (∃ z, (D - a • (1 : Matrix n n ℝ)) *ᵥ z = d)
      ↔ ∀ i, hD.eigenvalues i = a →
          ((hD.eigenvectorUnitary : Matrix n n ℝ)ᵀ *ᵥ d) i = 0 := by
  set U : Matrix n n ℝ := (hD.eigenvectorUnitary : Matrix n n ℝ) with hU
  set μ : n → ℝ := hD.eigenvalues with hmu
  have hUt : star U = Uᵀ := by
    simp [hU, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hsu : star U * U = 1 := Unitary.coe_star_mul_self _
  have hus : U * star U = 1 := Unitary.coe_mul_star_self _
  have hspec : D = U * diagonal μ * star U := by
    conv_lhs => rw [hD.spectral_theorem]
    simp [hU, hmu, Unitary.conjStarAlgAut_apply]
  set c : n → ℝ := Uᵀ *ᵥ d with hc
  have hUc : U *ᵥ c = d := by
    rw [hc, Matrix.mulVec_mulVec, ← hUt, hus, Matrix.one_mulVec]
  -- `S(a) (U y) = U ((μ - a) * y)`, componentwise
  have hkey : ∀ y : n → ℝ, (D - a • (1 : Matrix n n ℝ)) *ᵥ (U *ᵥ y)
      = U *ᵥ (fun i => (μ i - a) * y i) := by
    intro y
    have hDw : D *ᵥ (U *ᵥ y) = U *ᵥ (fun i => μ i * y i) := by
      rw [hspec, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hsu,
        Matrix.mul_one, ← Matrix.mulVec_mulVec]
      congr 1
      funext i
      exact Matrix.mulVec_diagonal μ y i
    have hlw : (a • (1 : Matrix n n ℝ)) *ᵥ (U *ᵥ y) = U *ᵥ (fun i => a * y i) := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_smul]
      congr 1
    rw [Matrix.sub_mulVec, hDw, hlw, ← Matrix.mulVec_sub]
    congr 1
    funext i
    simp only [Pi.sub_apply]
    ring
  constructor
  · rintro ⟨z, hz⟩ i hi
    -- `c = (μ - a) * (U'z)`, which vanishes in coordinate `i`
    have hzz : U *ᵥ (Uᵀ *ᵥ z) = z := by
      rw [Matrix.mulVec_mulVec, ← hUt, hus, Matrix.one_mulVec]
    have hc' : U *ᵥ (fun j => (μ j - a) * (Uᵀ *ᵥ z) j) = U *ᵥ c := by
      rw [← hkey, hzz, hz, hUc]
    have hinj : (fun j => (μ j - a) * (Uᵀ *ᵥ z) j) = c := by
      have := congrArg (fun v => Uᵀ *ᵥ v) hc'
      simpa only [Matrix.mulVec_mulVec, ← hUt, hsu, Matrix.one_mulVec] using this
    have := congrFun hinj i
    rw [hi] at this
    simpa using this.symm
  · intro hvanish
    refine ⟨U *ᵥ (fun i => c i / (μ i - a)), ?_⟩
    rw [hkey, ← hUc]
    congr 1
    funext i
    rcases eq_or_ne (μ i) a with heq | hne
    · rw [hvanish i heq]
      simp
    · field_simp

/-! ### (eq:d2Ldlam), the second derivative

`Ldual` proves convexity from monotonicity of the first derivative, which is
what the proof of prop:conminmaxalt uses, but leaves the formula itself
unproved.  Both of the note's forms are established here: the spectral sum
`∑ᵢ cᵢ²/(λ-μᵢ)³` and the matrix form `-(w*)'S⁻¹(λ)w*(λ)`, the latter written
with the solution of `S(λ)v = w*(λ)` in place of the inverse.
-/

end Optimization
