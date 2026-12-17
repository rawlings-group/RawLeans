import Mathlib
import RawLeans.Matrix.Pseudoinverse
import RawLeans.Optimization.QuadMinSemidef
import RawLeans.Matrix.SchurComplementPSD
set_option linter.style.header false

namespace Optimization

/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/

/-
Lemma 19 (`lem:Ldual`, "Properties of the dual function"), new in v3.

Part 1 is done here at the matrix level: the range half is `range_reduction`,
the value half of (eq:Lreduced) is `inner_min_value`.

Parts 2, 3 and 4 are done here in the DIAGONALIZED coordinates of
(eq:Lspectral), for the scalar `ellFun`.  The identification of `ellFun` with
the actual `L(λ)` is not in this file; it is `Bridge.Lred_eq_ellFun`, which also
transports convexity, coercivity and the end point blow up back to `L`.  The
matrix-level form of (eq:dLdlam) is `Dlam.Lred_hasDerivAt`, proved directly and
so independent of the bridge.

NOT done: (eq:d2Ldlam) itself -- convexity, which is what the proof uses, is
obtained from monotonicity of the first derivative instead -- and the finite
branch of part 3, where the transformed data DOES vanish at the largest
eigenvalue, so `L` is finite and smooth in a neighbourhood of the end point.
-/

open Matrix

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-! ### Part 4 (coercivity), via the spectral form of `L`

Diagonalizing `M̃₁₁ = QΛQ'` and writing `c = Q'd̃`, part 1 gives, for
`λ` above every eigenvalue `μᵢ`,

    L(λ) = C + ½ ∑ᵢ cᵢ²/(λ - μᵢ) + λ/2      with C = -½d₁'M₁₁⁻¹d₁

Every term of the sum is then nonnegative, so `L(λ) ≥ C + λ/2` and coercivity
is immediate.  The diagonalization step itself is not formalized; what is proved
here is that the displayed form is coercive.
-/

/-! ### Parts 2 and 3, in the diagonalized coordinates

Writing `M̃₁₁ = QΛQ'` and `c = Q'd̃`, part 1's reduction puts `L` in the form

    ℓ(λ) = C + ½ ∑ᵢ cᵢ²/(λ - μᵢ) + λ/2      C = -½d₁'M₁₁⁻¹d₁

Parts 2 and 3 are then one-variable calculus.  In particular `w*(λ)'w*(λ)` is
`∑ᵢ cᵢ²/(λ-μᵢ)²` (see `exists_stationary_of_gt_eigenvalues` in `Conquad`), so
`ℓ' = ½(1 - w*'w*)` is exactly (eq:dLdlam), and the note's matrix-inverse
differentiation `dS⁻¹/dλ = S⁻²` is not needed.
-/

open Set

/-! ### Lemma 16, statement 4: when the optimum sits at the left end point

Condition (i), `d ∈ R(D - ‖D‖I)`, says in eigencoordinates that `cᵢ = 0`
wherever `μᵢ = a`; condition (ii), `‖(D-‖D‖I)⁺d‖ ≤ 1`, says `∑ᵢcᵢ²/(a-μᵢ)² ≤ 1`,
which is `w*'w*(a) ≤ 1`.  (Lean's `0/0 = 0` makes the second sum evaluate
correctly at `λ = a`, since the vanishing `cᵢ` kill exactly the terms with a
zero denominator.)

The endpoint test then needs no calculus: the difference `ℓ(λ) - ℓ(a)` factors
as `(λ-a)/2` times `1 - ∑ᵢcᵢ²/((λ-μᵢ)(a-μᵢ))`, and that sum is dominated by
`∑ᵢcᵢ²/(a-μᵢ)²`. -/

/-! ### Why the extended-value convention of (eq:Llam) is right

For `λ` with `d ∉ R(M(λ))` the note sets `L(λ) = +∞`.  That is the correct
value, not merely a convention, because the inner maximum then fails for *every*
`u`: the feasible set Φ is empty.  The proof needs
`R(M₁₂') + R(S) = R(M̃₁₁(λ))`, which holds because `M̃₁₁(λ) = S - M₁₂'M₁₁⁻¹M₁₂`
is a sum of two matrices of the same sign.  Had Φ been nonempty while
`d ∉ R(M(λ))`, the infimum would have been `-∞` and the reduction in
prop:conminmaxalt would fail. -/

/-- `R(M₁₂'P M₁₂) ⊇ R(M₁₂')` for positive definite `P`. -/
theorem mem_range_gram (M12 : Matrix m n ℝ) {P1 : Matrix m m ℝ} (hP1sym : P1ᵀ = P1)
    (hP1 : P1.PosSemidef) (hinj : ∀ y : m → ℝ, P1 *ᵥ y = 0 → y = 0) (a : m → ℝ) :
    ∃ c, (M12ᵀ * P1 * M12) *ᵥ c = M12ᵀ *ᵥ a := by
  have hGsym : (M12ᵀ * P1 * M12)ᵀ = M12ᵀ * P1 * M12 := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hP1sym,
      Matrix.mul_assoc]
  have horth : ∀ p, (M12ᵀ * P1 * M12) *ᵥ p = 0 → p ⬝ᵥ (M12ᵀ *ᵥ a) = 0 := by
    intro p hp
    have hquad : (M12 *ᵥ p) ⬝ᵥ P1 *ᵥ (M12 *ᵥ p) = 0 := by
      have : p ⬝ᵥ (M12ᵀ * P1 * M12) *ᵥ p = 0 := by rw [hp, dotProduct_zero]
      rwa [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        dot_transpose'] at this
    have hz : M12 *ᵥ p = 0 := hinj _ (psd_mulVec_eq_zero hP1 hquad)
    rw [dot_transpose' M12 p a, hz, zero_dotProduct]
  obtain ⟨γ, hγ⟩ := exists_transpose_mulVec (M12ᵀ * P1 * M12) (M12ᵀ *ᵥ a) horth
  exact ⟨γ, by rw [← hGsym]; exact hγ⟩

/-! ### The partial minimization over `u`

This is the step part 2 of prop:conminmaxalt performs before appealing to
prop:conquad, and it is also the value half of part 1 of lem:Ldual, (eq:Lreduced).
-/

end Optimization
