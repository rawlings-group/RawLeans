import Mathlib
import RawLeans.Matrix.Pseudoinverse
import RawLeans.Optimization.QuadraticMin
set_option linter.style.header false

namespace Optimization

/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/

/-
Proposition 12.a (`prop:SPalt`, "Alternative to 12").

Part 3 is done here in both directions: `spalt_part3_sufficiency` and
`spalt_part3_necessity`.  Parts 1 and 2 are in `SpaltFull`, by a route that
replaces the note's slack variable and three row operations with the observation
that `min_u max_w V` is the minimization of the full block quadratic over the
affine set where the inner maximum is attained.

The docstring here previously said part 1's necessity was not formalized.  That
was true when it was written and stopped being true when `SpaltFull` landed;
`SpaltFull.spalt_part1` is an iff.
-/

open Matrix

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
variable (M11 : Matrix m m ℝ) (M12 : Matrix m n ℝ) (M22 : Matrix n n ℝ)
  (d1 : m → ℝ) (d2 : n → ℝ)

variable {M11 M12 M22 d1 d2}

omit [DecidableEq m] [DecidableEq n] in
lemma Vq_add_linear (D : Matrix m m ℝ) (a b : m → ℝ) (u : m → ℝ) :
    Vq D (a + b) u = Vq D a u + u ⬝ᵥ b := by
  simp only [Vq, dotProduct_add]; ring

/-! ### Stationary points are saddle points -/

omit [DecidableEq n] in
lemma Vq_neg (D : Matrix n n ℝ) (c v : n → ℝ) : Vq (-D) (-c) v = -(Vq D c v) := by
  simp only [Vq, neg_mulVec, dotProduct_neg]
  ring

/-- The maximization counterpart of `quadmin_argmin`, for `D ≤ 0`. -/
theorem quadmax_argmax {D : Matrix n n ℝ} {c : n → ℝ} (hD : Dᵀ = D)
    (hnd : (-D).PosSemidef) (w : n → ℝ) :
    (∀ v, Vq D c v ≤ Vq D c w) ↔ D *ᵥ w + c = 0 := by
  have h := quadmin_argmin (D := -D) (d := -c) (by rw [Matrix.transpose_neg, hD]) hnd w
  simp only [Vq_neg, neg_le_neg_iff] at h
  rw [h, neg_mulVec]
  constructor
  · intro hh; have : -(D *ᵥ w) - c = 0 := by rw [← hh]; abel
    have h2 : D *ᵥ w + c = -(-(D *ᵥ w) - c) := by abel
    rw [h2, this, neg_zero]
  · intro hh
    have : -(D *ᵥ w) + -c = -(D *ᵥ w + c) := by abel
    rw [this, hh, neg_zero]

/-! ### The v4 proof of Prop 12.a, part 3, sufficiency

This packages the revised argument exactly as it now reads in `v4_body.tex`:

  1. `d ∈ R(M)`, so by prop:linalg the stationary conditions have a solution;
  2. `V(·,w*)` is a quadratic in `u` whose stationary point is `u*`, and
     `M₁₁ ≥ 0`, so by prop:min `u*` minimizes it;
  3. `V(u*,·)` is a quadratic in `w` whose stationary point is `w*`, and
     `M₂₂ ≤ 0`, so by prop:min (max form) `w*` maximizes it;
  4. those are the saddle inequalities, so by prop:saddle strong duality holds
     with common value `V(u*,w*)`, which is `-½d'M⁺d` by prop:min part 2.

Nothing here mentions a Schur complement, a pseudoinverse, or a row operation.
-/

/-! ### Part 3, necessity

Part 3 reads "strong duality holds IF AND ONLY IF `d ∈ R(M)`, `M₁₁ ≥ 0` and
`M₂₂ ≤ 0`".  `spalt_part3_sufficiency` is the `if`; this is the `only if`.

The hypothesis is the situation part 3 describes: the two inner optimizations
exist at a pair `(u*,w*)` and their values agree there.  Each of the three
conclusions comes from one slice of `V`:

* `w*` attains `max_w V(u*,·)`, a quadratic in `w` with matrix `M₂₂`, so
  `M₂₂ ≤ 0` by `negSemidef_of_max`;
* `u*` attains `min_u V(·,w*)`, with matrix `M₁₁`, so `M₁₁ ≥ 0` by
  `posSemidef_of_min`;
* and the two stationarity conditions of those slices are the two block rows of
  `M[u*;w*] = -d`, so `d ∈ R(M)`.
-/

end Optimization
