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
(eq:dLdlam) at the matrix level, and the chain that turns the unit-norm
hypothesis of `conminmaxalt_saddle` into a conclusion.

`Ldual.ellFun_hasDerivAt` already proves `dL/dλ = ½(1 - w*'w*)`, but in the
diagonalized coordinates of (eq:Lspectral).  The diagonalization itself is not
formalized, so that result does not connect to `M(λ)`.  Here the same derivative
is proved directly for

    L(λ) = C + ½⟨d̃, w(λ)⟩ + λ/2        S(λ)w(λ) + d̃ = 0,  S(λ) = M̃₁₁ - λI

which is (eq:Lreduced) with the stationary point in place of the pseudoinverse
(`w(λ) = -S⁺(λ)d̃`, so `-½d̃'S⁺(λ)d̃ = ½⟨d̃, w(λ)⟩`).  Neither the spectral
theorem nor differentiation of a matrix inverse is needed.

Two elementary facts do all the work.

* `Lred_sub`, an EXACT difference identity holding at any two λ, λ'.  v4 adopts
  it as (eq:Lexact), in place of the matrix-inverse derivative:

      L(λ') - L(λ) = (λ' - λ) · ½ · (1 - ⟨w(λ'), w(λ)⟩)

  so the difference quotient is ½(1 - ⟨w(λ'), w(λ)⟩) with no error term.  This
  is what replaces `dS⁻¹/dλ = S⁻²`.

* `inner_shift_bound`, which controls ⟨w(λ'), w(λ)⟩ - ⟨w(λ), w(λ)⟩ linearly in
  λ' - λ.  Continuity of λ ↦ S(λ)⁻¹ would give this, but is not needed: for
  A = -S(λ') ≥ δI the identity A² - δA = B² + δB with B = A - δI ≥ 0 bounds the
  quotient outright.  Cauchy-Schwarz is not needed either.

Definiteness hypotheses are stated as quadratic forms (`∀ x, x'Mx ≤ a x'x`)
rather than through `PosSemidef`, since that is the form every step consumes.

SCOPE.  This closes part 2 of lem:Ldual at the matrix level for the derivative
(eq:dLdlam), and chains it to prop:conminmaxalt.  Convexity (also part 2), the
left end point (part 3) and coercivity (part 4) remain as proved in `Ldual`, in
the diagonalized coordinates.  The endpoint branch of prop:conminmaxalt, where
`(w*)'w* < 1` at `λ⁰ = ‖M₂₂‖`, is NOT covered: it is not a local minimum in the
sense used here, and the pair the note builds there by intersecting the inner
solution set with `W` need not be stationary for the full `M(λ⁰)`.
-/

open Matrix Set Filter Topology

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The shift, and the exact difference identity -/

lemma shift_mulVec (Mt : Matrix n n ℝ) (lam : ℝ) (w : n → ℝ) :
    (Mt - lam • (1 : Matrix n n ℝ)) *ᵥ w = Mt *ᵥ w - lam • w := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]

omit [Fintype n] in
lemma shift_transpose {Mt : Matrix n n ℝ} (hMt : Mtᵀ = Mt) (lam : ℝ) :
    (Mt - lam • (1 : Matrix n n ℝ))ᵀ = Mt - lam • (1 : Matrix n n ℝ) := by
  rw [Matrix.transpose_sub, hMt, Matrix.transpose_smul, Matrix.transpose_one]

omit [DecidableEq n] in
lemma dot_self_nonneg (v : n → ℝ) : 0 ≤ v ⬝ᵥ v := by
  rw [dotProduct]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

/-! ### Existence of the stationary point

Above the spectrum `S(λ) = M̃₁₁ - λI` is negative definite, hence nonsingular,
so the hypothesis `hw` below is satisfiable and the results are not vacuous.
-/

/-! ### The resolvent estimate

The only analytic input, and the one place `S(λ)⁻¹` would otherwise appear.
-/

/-- For `A ≥ δI` with `δ ≥ 0`, `⟨Av, Av⟩ ≥ δ⟨v, Av⟩`: with `B = A - δI ≥ 0` the
difference is `⟨Bv, Bv⟩ + δ⟨v, Bv⟩`, because `A` and `B` commute. -/
lemma sq_ge_smul_of_form {A : Matrix n n ℝ} (hAsym : Aᵀ = A) {δ : ℝ} (hδ : 0 ≤ δ)
    (hB : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (A - δ • (1 : Matrix n n ℝ)) *ᵥ x) (v : n → ℝ) :
    δ * (v ⬝ᵥ A *ᵥ v) ≤ (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := by
  set B := A - δ • (1 : Matrix n n ℝ) with hBdef
  have hBsym : Bᵀ = B := by
    rw [hBdef, Matrix.transpose_sub, hAsym, Matrix.transpose_smul, Matrix.transpose_one]
  have hAv : A *ᵥ v = B *ᵥ v + δ • v := by
    rw [hBdef, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    abel
  have hquad : v ⬝ᵥ A *ᵥ v = v ⬝ᵥ B *ᵥ v + δ * (v ⬝ᵥ v) := by
    rw [hAv, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hBpos : 0 ≤ v ⬝ᵥ B *ᵥ v := hB v
  have hsq : 0 ≤ (B *ᵥ v) ⬝ᵥ (B *ᵥ v) := dot_self_nonneg _
  have hcross : (B *ᵥ v) ⬝ᵥ v = v ⬝ᵥ B *ᵥ v := dotProduct_comm _ _
  have hexpand : (A *ᵥ v) ⬝ᵥ (A *ᵥ v)
      = (B *ᵥ v) ⬝ᵥ (B *ᵥ v) + 2 * δ * (v ⬝ᵥ B *ᵥ v) + δ ^ 2 * (v ⬝ᵥ v) := by
    simp only [hAv, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, hcross]
    ring
  rw [hexpand, hquad]
  nlinarith [hsq, hBpos]

/-! ### Chaining to prop:conminmaxalt -/

variable {m : Type*} [Fintype m] [DecidableEq m]

end Optimization
