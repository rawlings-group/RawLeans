import Mathlib
import RawLeans.Matrix.Pseudoinverse
import RawLeans.Optimization.QuadraticMin
import RawLeans.Optimization.QuadMinSemidef
import RawLeans.Optimization.QuadMinGeneral
import RawLeans.Matrix.SchurComplementPSD
set_option linter.style.header false

namespace Optimization

/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/

/-
Proposition 5.c (`prop:minc`): the same constrained problem as
5.b, solved by eliminating the constraint instead of using a multiplier.

Both parts are done.  Part 2's `W = V₂(V₂'DV₂)⁺V₂'` is pseudoinverse valued,
which is why it was left out at first; `RawLeans.Matrix.PseudoinverseSpectral` supplies the missing
Moore-Penrose inverse, and the `IsPinv` predicate makes `minc_argmin` and
`minc_value` hold for ANY matrix satisfying the four Penrose conditions rather
than for a chosen one.

The A⁺b of the paper is replaced by an arbitrary particular solution `up` of
`A u = b`; `minc_cond_indep` shows the condition does not depend on which, and
part 2 is stated through `up` for the same reason.  The note's
`u⁰ = -[W  (WD-I)A⁺][d; b]` is that statement with `up = A⁺b` substituted.
-/

open Matrix

variable {n m k : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Fintype k] [DecidableEq k]

omit [DecidableEq n] in
lemma vec_eq_zero_of_dot {x : n → ℝ} (h : ∀ α, α ⬝ᵥ x = 0) : x = 0 :=
  dotProduct_self_eq_zero.mp (h x)

/-- `V₂'x = 0` iff `x ∈ R(A')`, whenever the columns of `V₂` span `N(A)`.
This is the fundamental theorem of linear algebra again, in the form 5.c needs;
it reuses `exists_transpose_mulVec`. -/
lemma ker_perp_iff_range_transpose (A : Matrix m n ℝ) (V2 : Matrix n k ℝ)
    (hspan : ∀ p, A *ᵥ p = 0 ↔ ∃ α, V2 *ᵥ α = p) (x : n → ℝ) :
    V2ᵀ *ᵥ x = 0 ↔ ∃ γ, Aᵀ *ᵥ γ = x := by
  constructor
  · intro h
    refine exists_transpose_mulVec A x (fun p hp => ?_)
    obtain ⟨α, hα⟩ := (hspan p).mp hp
    rw [← hα, ← dot_transpose', h, dotProduct_zero]
  · rintro ⟨γ, rfl⟩
    refine vec_eq_zero_of_dot (fun α => ?_)
    rw [dot_transpose', dot_transpose', (hspan _).mpr ⟨α, rfl⟩, zero_dotProduct]

/-- **Proposition 5.c, condition (b).**  With `up` any particular solution of
`A u = b`, the paper's `V₂'(D A⁺b + d) ∈ R(V₂'DV₂)` says exactly that the
constrained problem has a stationary point. -/
theorem minc_cond_iff (D : Matrix n n ℝ) (d : n → ℝ) (A : Matrix m n ℝ) (b : m → ℝ)
    (V2 : Matrix n k ℝ) (hspan : ∀ p, A *ᵥ p = 0 ↔ ∃ α, V2 *ᵥ α = p)
    (up : n → ℝ) (hup : A *ᵥ up = b) :
    (∃ α, (V2ᵀ * D * V2) *ᵥ α = V2ᵀ *ᵥ (D *ᵥ up + d))
      ↔ ∃ u, A *ᵥ u = b ∧ ∃ γ, D *ᵥ u + d = Aᵀ *ᵥ γ := by
  have hmul : ∀ α : k → ℝ, (V2ᵀ * D * V2) *ᵥ α = V2ᵀ *ᵥ (D *ᵥ (V2 *ᵥ α)) := by
    intro α; rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  constructor
  · rintro ⟨α, hα⟩
    rw [hmul] at hα
    have hz : V2ᵀ *ᵥ (D *ᵥ (V2 *ᵥ α) - (D *ᵥ up + d)) = 0 := by
      rw [mulVec_sub, hα, sub_self]
    obtain ⟨γ, hγ⟩ := (ker_perp_iff_range_transpose A V2 hspan _).mp hz
    refine ⟨up - V2 *ᵥ α, ?_, -γ, ?_⟩
    · rw [mulVec_sub, hup, (hspan _).mpr ⟨α, rfl⟩, sub_zero]
    · rw [mulVec_neg, hγ, mulVec_sub]; abel
  · rintro ⟨u, hu, γ, hγ⟩
    have hp : A *ᵥ (up - u) = 0 := by rw [mulVec_sub, hup, hu, sub_self]
    obtain ⟨α, hα⟩ := (hspan _).mp hp
    refine ⟨α, ?_⟩
    rw [hmul, hα, mulVec_sub]
    have hAg : V2ᵀ *ᵥ (Aᵀ *ᵥ γ) = 0 :=
      (ker_perp_iff_range_transpose A V2 hspan _).mpr ⟨γ, rfl⟩
    have : D *ᵥ up - D *ᵥ u = D *ᵥ up + d - (D *ᵥ u + d) := by abel
    rw [this, hγ, mulVec_sub, hAg, sub_zero]

/-- The condition does not depend on which particular solution is used, so
replacing the paper's `A⁺b` by any `up` with `A up = b` is faithful. -/
theorem minc_cond_indep (D : Matrix n n ℝ) (d : n → ℝ) (A : Matrix m n ℝ) (b : m → ℝ)
    (V2 : Matrix n k ℝ) (hspan : ∀ p, A *ᵥ p = 0 ↔ ∃ α, V2 *ᵥ α = p)
    (up up' : n → ℝ) (hup : A *ᵥ up = b) (hup' : A *ᵥ up' = b) :
    (∃ α, (V2ᵀ * D * V2) *ᵥ α = V2ᵀ *ᵥ (D *ᵥ up + d))
      ↔ ∃ α, (V2ᵀ * D * V2) *ᵥ α = V2ᵀ *ᵥ (D *ᵥ up' + d) := by
  rw [minc_cond_iff D d A b V2 hspan up hup, minc_cond_iff D d A b V2 hspan up' hup']

/-- **Proposition 5.c, part 1.** -/
theorem minc_exists (D : Matrix n n ℝ) (d : n → ℝ) (hD : Dᵀ = D)
    (A : Matrix m n ℝ) (b : m → ℝ) (V2 : Matrix n k ℝ)
    (hspan : ∀ p, A *ᵥ p = 0 ↔ ∃ α, V2 *ᵥ α = p) (up : n → ℝ) (hup : A *ᵥ up = b) :
    (∃ u, A *ᵥ u = b ∧ ∀ v, A *ᵥ v = b → Vq D d u ≤ Vq D d v)
      ↔ ((∀ α : k → ℝ, 0 ≤ α ⬝ᵥ (V2ᵀ * D * V2) *ᵥ α)
          ∧ ∃ α, (V2ᵀ * D * V2) *ᵥ α = V2ᵀ *ᵥ (D *ᵥ up + d)) := by
  rw [minc_cond_iff D d A b V2 hspan up hup, ← psd_on_ker_iff_basis D A V2 hspan]
  constructor
  · rintro ⟨u, hfeas, hmin⟩
    exact ⟨psd_on_ker_of_min D d hD A b u hfeas hmin, u, hfeas,
      (kkt_iff D d hD A b (psd_on_ker_of_min D d hD A b u hfeas hmin) u hfeas).mp hmin⟩
  · rintro ⟨ha, u, hfeas, hγ⟩
    exact ⟨u, hfeas, (kkt_iff D d hD A b ha u hfeas).mpr hγ⟩

/-- **5.b and 5.c state the same existence condition.**  Given (a), the block
range condition of 5.b and the eliminated condition of 5.c agree. -/
theorem minb_minc_agree (D : Matrix n n ℝ) (d : n → ℝ) (hD : Dᵀ = D)
    (A : Matrix m n ℝ) (b : m → ℝ) (V2 : Matrix n k ℝ)
    (hspan : ∀ p, A *ᵥ p = 0 ↔ ∃ α, V2 *ᵥ α = p) (up : n → ℝ) (hup : A *ᵥ up = b)
    (ha : ∀ p, A *ᵥ p = 0 → 0 ≤ p ⬝ᵥ D *ᵥ p) :
    (∃ z, Mblk D A *ᵥ z = cblk d b)
      ↔ ∃ α, (V2ᵀ * D * V2) *ᵥ α = V2ᵀ *ᵥ (D *ᵥ up + d) := by
  have h1 := minb_exists D d hD A b
  have h2 := minc_exists D d hD A b V2 hspan up hup
  rw [← psd_on_ker_iff_basis D A V2 hspan] at h2
  constructor
  · intro h; exact (h2.mp (h1.mpr ⟨ha, h⟩)).2
  · intro h; exact (h1.mp (h2.mpr ⟨ha, h⟩)).2

/-- **Proposition 5.c, part 1, unconditional.**  Includes the `b ∈ R(A)` half of
the block range condition, rather than assuming a particular solution exists. -/
theorem minc_exists' (D : Matrix n n ℝ) (d : n → ℝ) (hD : Dᵀ = D)
    (A : Matrix m n ℝ) (b : m → ℝ) (V2 : Matrix n k ℝ)
    (hspan : ∀ p, A *ᵥ p = 0 ↔ ∃ α, V2 *ᵥ α = p) :
    (∃ u, A *ᵥ u = b ∧ ∀ v, A *ᵥ v = b → Vq D d u ≤ Vq D d v)
      ↔ ((∃ up, A *ᵥ up = b)
          ∧ (∀ α : k → ℝ, 0 ≤ α ⬝ᵥ (V2ᵀ * D * V2) *ᵥ α)
          ∧ ∀ up, A *ᵥ up = b →
              ∃ α, (V2ᵀ * D * V2) *ᵥ α = V2ᵀ *ᵥ (D *ᵥ up + d)) := by
  constructor
  · rintro ⟨u, hfeas, hmin⟩
    obtain ⟨ha, hb⟩ := (minc_exists D d hD A b V2 hspan u hfeas).mp ⟨u, hfeas, hmin⟩
    exact ⟨⟨u, hfeas⟩, ha, fun up hup =>
      (minc_cond_indep D d A b V2 hspan u up hfeas hup).mp hb⟩
  · rintro ⟨⟨up, hup⟩, ha, hb⟩
    exact (minc_exists D d hD A b V2 hspan up hup).mpr ⟨ha, hb up hup⟩

/-! ### Part 2: the minimizer and the optimal value

Substituting `u = u_p + V₂α` turns the constrained problem into an
unconstrained one in `α`, with matrix `G = V₂'DV₂` and linear term
`g = V₂'(Du_p + d)`.  Prop 5 then applies, and `W = V₂G⁺V₂'` carries the answer
back.

Part 2 was previously not formalized because `W` is pseudoinverse valued.  The
`IsPinv` predicate of `RawLeans.Matrix.PseudoinverseSpectral` removes that obstacle, and using the
predicate rather than a chosen inverse makes these statements hold for ANY
matrix satisfying the four Penrose conditions.
-/

omit [DecidableEq n] [Fintype k] [DecidableEq k] in
/-- `G = V₂'DV₂` is symmetric. -/
lemma schur_ker_symm {D : Matrix n n ℝ} (hD : Dᵀ = D) (V2 : Matrix n k ℝ) :
    (V2ᵀ * D * V2)ᵀ = V2ᵀ * D * V2 := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hD,
    Matrix.mul_assoc]

omit [DecidableEq n] [DecidableEq k] in
/-- **The reduction.**  On the constraint set the objective splits as a constant
plus an unconstrained quadratic in `α`. -/
theorem minc_reduce {D : Matrix n n ℝ} (hD : Dᵀ = D) (d : n → ℝ) (V2 : Matrix n k ℝ)
    (up : n → ℝ) (α : k → ℝ) :
    Vq D d (up + V2 *ᵥ α)
      = Vq D d up + Vq (V2ᵀ * D * V2) (V2ᵀ *ᵥ (D *ᵥ up + d)) α := by
  have hG : (V2ᵀ * D * V2) *ᵥ α = V2ᵀ *ᵥ (D *ᵥ (V2 *ᵥ α)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have e1 : α ⬝ᵥ (V2ᵀ * D * V2) *ᵥ α = (V2 *ᵥ α) ⬝ᵥ (D *ᵥ (V2 *ᵥ α)) := by
    rw [hG, dot_transpose']
  have e2 : α ⬝ᵥ (V2ᵀ *ᵥ (D *ᵥ up)) = (V2 *ᵥ α) ⬝ᵥ (D *ᵥ up) := dot_transpose' _ _ _
  have e3 : α ⬝ᵥ (V2ᵀ *ᵥ d) = (V2 *ᵥ α) ⬝ᵥ d := dot_transpose' _ _ _
  have e4 : up ⬝ᵥ D *ᵥ (V2 *ᵥ α) = (V2 *ᵥ α) ⬝ᵥ D *ᵥ up := (isHermitian_of_transpose hD).dotProduct_mulVec_comm _ _
  simp only [Vq, Matrix.mulVec_add, dotProduct_add, add_dotProduct, Matrix.mulVec_add]
  rw [e1, e2, e3, e4]
  ring

/-- **Part 2, the minimizer.**  `u` solves the constrained problem exactly when
`u = u_p + V₂α` with `α` stationary for the reduced problem.  This is the note's
`u⁰ ∈ -[W  (WD-I)A⁺][d; b] + V₂N(V₂'DV₂)`, written with an arbitrary particular
solution `u_p` in place of `A⁺b`; `minc_argmin_pinv` puts it in the note's
form. -/
theorem minc_argmin {D : Matrix n n ℝ} (hD : Dᵀ = D) (d : n → ℝ)
    {A : Matrix m n ℝ} {b : m → ℝ} (V2 : Matrix n k ℝ)
    (hspan : ∀ p, A *ᵥ p = 0 ↔ ∃ α, V2 *ᵥ α = p)
    {up : n → ℝ} (hup : A *ᵥ up = b)
    (hG : (V2ᵀ * D * V2).PosSemidef) (u : n → ℝ) :
    (A *ᵥ u = b ∧ ∀ v, A *ᵥ v = b → Vq D d u ≤ Vq D d v)
      ↔ ∃ α, u = up + V2 *ᵥ α
          ∧ (V2ᵀ * D * V2) *ᵥ α + V2ᵀ *ᵥ (D *ᵥ up + d) = 0 := by
  have hGsym : (V2ᵀ * D * V2)ᵀ = V2ᵀ * D * V2 := schur_ker_symm hD V2
  constructor
  · rintro ⟨hAu, hmin⟩
    have hker : A *ᵥ (u - up) = 0 := by
      rw [Matrix.mulVec_sub, hAu, hup, sub_self]
    obtain ⟨α, hα⟩ := (hspan _).mp hker
    refine ⟨α, by rw [hα]; abel, ?_⟩
    refine (quadmin_argmin hGsym hG α).mp fun β => ?_
    have hv : A *ᵥ (up + V2 *ᵥ β) = b := by
      rw [Matrix.mulVec_add, hup, (hspan _).mpr ⟨β, rfl⟩, add_zero]
    have hle := hmin _ hv
    rw [show u = up + V2 *ᵥ α by rw [hα]; abel] at hle
    rw [minc_reduce hD d V2 up α, minc_reduce hD d V2 up β] at hle
    linarith
  · rintro ⟨α, rfl, hstat⟩
    have hmin := (quadmin_argmin hGsym hG α).mpr hstat
    refine ⟨by rw [Matrix.mulVec_add, hup, (hspan _).mpr ⟨α, rfl⟩, add_zero], ?_⟩
    intro v hv
    have hker : A *ᵥ (v - up) = 0 := by rw [Matrix.mulVec_sub, hv, hup, sub_self]
    obtain ⟨β, hβ⟩ := (hspan _).mp hker
    rw [show v = up + V2 *ᵥ β by rw [hβ]; abel,
      minc_reduce hD d V2 up α, minc_reduce hD d V2 up β]
    linarith [hmin β]

/-- **Part 2, the optimal value.**  `V⁰ = V(u_p) - ½(Du_p+d)'W(Du_p+d)` with
`W = V₂G⁺V₂'`, which is the note's `-½[d;b]'X[d;b]` written through `u_p`. -/
theorem minc_value {D : Matrix n n ℝ} (hD : Dᵀ = D) (d : n → ℝ) (V2 : Matrix n k ℝ)
    {Gp : Matrix k k ℝ} (hGp : IsPinv (V2ᵀ * D * V2) Gp)
    (up : n → ℝ)
    (hg : ∃ z, (V2ᵀ * D * V2) *ᵥ z = V2ᵀ *ᵥ (D *ᵥ up + d))
    {α : k → ℝ}
    (hstat : (V2ᵀ * D * V2) *ᵥ α + V2ᵀ *ᵥ (D *ᵥ up + d) = 0) :
    Vq D d (up + V2 *ᵥ α)
      = Vq D d up - (1/2) * ((D *ᵥ up + d) ⬝ᵥ ((V2 * Gp * V2ᵀ) *ᵥ (D *ᵥ up + d))) := by
  have hGsym : (V2ᵀ * D * V2)ᵀ = V2ᵀ * D * V2 := schur_ker_symm hD V2
  rw [minc_reduce hD d V2 up α, quadmin_value_pinv hGsym hGp hg hstat]
  set e : n → ℝ := D *ᵥ up + d with he
  have hW : (V2 * Gp * V2ᵀ) *ᵥ e = V2 *ᵥ (Gp *ᵥ (V2ᵀ *ᵥ e)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have key : (V2ᵀ *ᵥ e) ⬝ᵥ (Gp *ᵥ (V2ᵀ *ᵥ e)) = e ⬝ᵥ ((V2 * Gp * V2ᵀ) *ᵥ e) :=
    calc (V2ᵀ *ᵥ e) ⬝ᵥ (Gp *ᵥ (V2ᵀ *ᵥ e))
        = (Gp *ᵥ (V2ᵀ *ᵥ e)) ⬝ᵥ (V2ᵀ *ᵥ e) := dotProduct_comm _ _
      _ = (V2 *ᵥ (Gp *ᵥ (V2ᵀ *ᵥ e))) ⬝ᵥ e := dot_transpose' V2 _ e
      _ = e ⬝ᵥ (V2 *ᵥ (Gp *ᵥ (V2ᵀ *ᵥ e))) := dotProduct_comm _ _
      _ = e ⬝ᵥ ((V2 * Gp * V2ᵀ) *ᵥ e) := by rw [hW]
  linarith [key]

end Optimization
