import Mathlib
import RawLeans.Matrix.Pseudoinverse
import RawLeans.Matrix.Loewner
import RawLeans.Optimization.TrustRegion.DualDerivative
import RawLeans.Optimization.Support
set_option linter.style.header false

namespace Matrix

open Optimization

/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/

/-
Cauchy--Schwarz for a semidefinite weight --- `fact:cauchyPT` of
`papers/tvkf/lyap_revision.tex` --- and the order-reversal of inversion that
`eq:Xilow` needs.  None of this is specific to the estimation problem, so it
lives here rather than in `Kalman/`.
-/

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ}

omit [DecidableEq n] in
/-- Cauchy--Schwarz for the dot product. -/
lemma dot_sq_le (a b : n → ℝ) : (a ⬝ᵥ b) ^ 2 ≤ (a ⬝ᵥ a) * (b ⬝ᵥ b) :=
  Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun i _ => mul_self_nonneg (a i)) (fun i _ => mul_self_nonneg (b i))
    fun i _ => by nlinarith [sq_nonneg (a i * b i)]

omit [DecidableEq n] in
-- Cauchy--Schwarz for a positive semidefinite weight,
-- `(a'Mb)² ≤ (a'Ma)(b'Mb)`, is RawLeans'
-- `Matrix.PosSemidef.sq_dotProduct_mulVec_le`.

omit [DecidableEq n] in
/-- `M ≤ cI` gives `M² ≤ cM`, without a square root. -/
lemma sq_le_smul_of_le (hM : Mᵀ = M) (hp : M.PosSemidef) {c : ℝ}
    (hle : ∀ u : n → ℝ, u ⬝ᵥ M *ᵥ u ≤ c * (u ⬝ᵥ u)) (u : n → ℝ) :
    (M *ᵥ u) ⬝ᵥ (M *ᵥ u) ≤ c * (u ⬝ᵥ M *ᵥ u) := by
  have hcs : (u ⬝ᵥ M *ᵥ (M *ᵥ u)) ^ 2 ≤ (u ⬝ᵥ M *ᵥ u) * ((M *ᵥ u) ⬝ᵥ M *ᵥ (M *ᵥ u)) :=
    Matrix.PosSemidef.sq_dotProduct_mulVec_le hp (M *ᵥ u) u
  have hmid : u ⬝ᵥ M *ᵥ (M *ᵥ u) = (M *ᵥ u) ⬝ᵥ (M *ᵥ u) := by
    rw [dot_swap M u (M *ᵥ u), hM]
  have hup : (M *ᵥ u) ⬝ᵥ M *ᵥ (M *ᵥ u) ≤ c * ((M *ᵥ u) ⬝ᵥ (M *ᵥ u)) := hle (M *ᵥ u)
  rw [hmid] at hcs
  have hY : (0:ℝ) ≤ u ⬝ᵥ M *ᵥ u := by simpa using hp.dotProduct_mulVec_nonneg u
  have hnn : (0:ℝ) ≤ (M *ᵥ u) ⬝ᵥ (M *ᵥ u) := dot_self_nonneg _
  rcases eq_or_lt_of_le hnn with h0 | hpos
  · -- `Mu = 0`, so both sides vanish
    have hz : M *ᵥ u = 0 := dotProduct_star_self_eq_zero.mp (by simpa using h0.symm)
    have hY0 : u ⬝ᵥ M *ᵥ u = 0 := by rw [hz, dotProduct_zero]
    rw [← h0, hY0]
    simp
  · nlinarith [hcs, hup, hpos, hY]

/-- **Inversion reverses the order.**  If `M > 0` and `M ≤ cI` with `c > 0`,
then `M⁻¹ ≥ c⁻¹I`.  Read `M² ≤ cM` at `u = M⁻¹e`. -/
theorem inv_ge_of_le (hM : Mᵀ = M) (hpd : M.PosDef) {c : ℝ} (hc : 0 < c)
    (hle : ∀ u : n → ℝ, u ⬝ᵥ M *ᵥ u ≤ c * (u ⬝ᵥ u)) (e : n → ℝ) :
    c⁻¹ * (e ⬝ᵥ e) ≤ e ⬝ᵥ M⁻¹ *ᵥ e := by
  have hdet : IsUnit M.det := isUnit_iff_ne_zero.2 hpd.det_pos.ne'
  set u : n → ℝ := M⁻¹ *ᵥ e with hu
  have hMu : M *ᵥ u = e := by
    rw [hu, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hval : e ⬝ᵥ M⁻¹ *ᵥ e = u ⬝ᵥ M *ᵥ u := by
    have h1 : e ⬝ᵥ M⁻¹ *ᵥ e = e ⬝ᵥ u := by rw [hu]
    rw [h1, ← hMu, dotProduct_comm]
  rw [hval, inv_mul_le_iff₀ hc]
  calc e ⬝ᵥ e = (M *ᵥ u) ⬝ᵥ (M *ᵥ u) := by rw [hMu]
    _ ≤ c * (u ⬝ᵥ M *ᵥ u) := sq_le_smul_of_le hM hpd.posSemidef hle u

/-- **The other direction.**  If `M > 0` and `M ≥ aI` with `a > 0`, then
`M⁻¹ ≤ a⁻¹I`.  Ordinary Cauchy--Schwarz suffices here. -/
theorem inv_le_of_ge (hM : Mᵀ = M) (hpd : M.PosDef) {a : ℝ} (ha : 0 < a)
    (hge : ∀ u : n → ℝ, a * (u ⬝ᵥ u) ≤ u ⬝ᵥ M *ᵥ u) (e : n → ℝ) :
    e ⬝ᵥ M⁻¹ *ᵥ e ≤ a⁻¹ * (e ⬝ᵥ e) := by
  have hdet : IsUnit M.det := isUnit_iff_ne_zero.2 hpd.det_pos.ne'
  set u : n → ℝ := M⁻¹ *ᵥ e with hu
  have hMu : M *ᵥ u = e := by
    rw [hu, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hval : e ⬝ᵥ M⁻¹ *ᵥ e = u ⬝ᵥ M *ᵥ u := by
    have h1 : e ⬝ᵥ M⁻¹ *ᵥ e = e ⬝ᵥ u := by rw [hu]
    rw [h1, ← hMu, dotProduct_comm]
  have hcs : (u ⬝ᵥ (M *ᵥ u)) ^ 2 ≤ (u ⬝ᵥ u) * ((M *ᵥ u) ⬝ᵥ (M *ᵥ u)) := dot_sq_le u (M *ᵥ u)
  have hY : (0:ℝ) ≤ u ⬝ᵥ M *ᵥ u := by simpa using hpd.posSemidef.dotProduct_mulVec_nonneg u
  have hlow := hge u
  have hX : (M *ᵥ u) ⬝ᵥ (M *ᵥ u) = e ⬝ᵥ e := by rw [hMu]
  rw [hX] at hcs
  rw [hval, le_inv_mul_iff₀ ha]
  rcases eq_or_lt_of_le hY with h0 | hpos
  · nlinarith [dot_self_nonneg e]
  · have hE := dot_self_nonneg e
    have hmul := mul_le_mul_of_nonneg_right hlow hE
    nlinarith [hcs, hmul, hpos, ha]

/-- **`fact:cauchyPT`.**  For symmetric `P ≥ 0`, every `μ` and every
`u ∈ R(P)`, `(μ'u)² ≤ (μ'Pμ)‖u‖²_{P⁺}`.

Writing `u = Pz`, the Penrose identity `PP⁺P = P` turns `‖u‖²_{P⁺}` into `z'Pz`
and the claim into Cauchy--Schwarz (`sq_dotProduct_mulVec_le`) at `(μ, z)`.  No pseudoinverse machinery beyond
that one identity is needed. -/
theorem fact_cauchyPT {X : Matrix n n ℝ} (hM : Mᵀ = M) (hp : M.PosSemidef)
    (hX : IsPinv M X) (μ : n → ℝ) {u : n → ℝ} (hu : ∃ z, M *ᵥ z = u) :
    (μ ⬝ᵥ u) ^ 2 ≤ (μ ⬝ᵥ M *ᵥ μ) * (u ⬝ᵥ X *ᵥ u) := by
  obtain ⟨z, rfl⟩ := hu
  have hnorm : (M *ᵥ z) ⬝ᵥ X *ᵥ (M *ᵥ z) = z ⬝ᵥ M *ᵥ z := by
    rw [mulVec_dotProduct_mulVec_mulVec X M M z z, hM, hX.left]
  rw [hnorm]
  have hmu : μ ⬝ᵥ (M *ᵥ z) = μ ⬝ᵥ M *ᵥ z := rfl
  rw [hmu]
  exact Matrix.PosSemidef.sq_dotProduct_mulVec_le hp z μ

/-- Equality at `u = Pμ`, the second half of `fact:cauchyPT`. -/
theorem fact_cauchyPT_eq {X : Matrix n n ℝ} (hM : Mᵀ = M) (hX : IsPinv M X) (μ : n → ℝ) :
    (μ ⬝ᵥ (M *ᵥ μ)) ^ 2 = (μ ⬝ᵥ M *ᵥ μ) * ((M *ᵥ μ) ⬝ᵥ X *ᵥ (M *ᵥ μ)) := by
  have hnorm : (M *ᵥ μ) ⬝ᵥ X *ᵥ (M *ᵥ μ) = μ ⬝ᵥ M *ᵥ μ := by
    rw [mulVec_dotProduct_mulVec_mulVec X M M μ μ, hM, hX.left]
  rw [hnorm]
  ring

omit [DecidableEq n] in
/-- **A reverse triangle inequality for a positive semidefinite quadratic form,
without square roots.**  For every `ε > 0`,

  `q(x+y) ≥ (1-ε)q(x) - ε⁻¹q(y)`

The whole proof is `0 ≤ q(εx + y)`, divided by `ε`.  This is `eq:psdsplit` of
the note, which `lem:Xiup` uses; the note argued instead through the triangle
inequality for the seminorm `‖·‖_{P⁻_T}` until 2026-09-02, which forced a case
split on `‖v₁‖` and three square roots. -/
theorem quad_add_lower (hM : Mᵀ = M) (hp : M.PosSemidef) {ε : ℝ} (hε : 0 < ε)
    (x y : n → ℝ) :
    (1 - ε) * (x ⬝ᵥ M *ᵥ x) - ε⁻¹ * (y ⬝ᵥ M *ᵥ y) ≤ (x + y) ⬝ᵥ M *ᵥ (x + y) := by
  have hsym : y ⬝ᵥ M *ᵥ x = x ⬝ᵥ M *ᵥ y := by rw [dot_swap M y x, hM]
  have hB : (0:ℝ) ≤ y ⬝ᵥ M *ᵥ y := by simpa using hp.dotProduct_mulVec_nonneg y
  have hexp : ∀ a : ℝ, (a • x + y) ⬝ᵥ M *ᵥ (a • x + y)
      = a ^ 2 * (x ⬝ᵥ M *ᵥ x) + 2 * a * (x ⬝ᵥ M *ᵥ y) + (y ⬝ᵥ M *ᵥ y) := by
    intro a
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hsym]
    ring
  have h1 : (0:ℝ) ≤ ε ^ 2 * (x ⬝ᵥ M *ᵥ x) + 2 * ε * (x ⬝ᵥ M *ᵥ y) + (y ⬝ᵥ M *ᵥ y) := by
    rw [← hexp ε]
    simpa using hp.dotProduct_mulVec_nonneg (ε • x + y)
  have h2 : (x + y) ⬝ᵥ M *ᵥ (x + y)
      = (x ⬝ᵥ M *ᵥ x) + 2 * (x ⬝ᵥ M *ᵥ y) + (y ⬝ᵥ M *ᵥ y) := by
    have h := hexp 1
    simpa using h
  have h3 : (0:ℝ) ≤ ε * (x ⬝ᵥ M *ᵥ x) + 2 * (x ⬝ᵥ M *ᵥ y) + ε⁻¹ * (y ⬝ᵥ M *ᵥ y) := by
    have hi : (0:ℝ) < ε⁻¹ := inv_pos.2 hε
    have h4 := mul_nonneg hi.le h1
    have he : ε⁻¹ * (ε ^ 2 * (x ⬝ᵥ M *ᵥ x) + 2 * ε * (x ⬝ᵥ M *ᵥ y) + (y ⬝ᵥ M *ᵥ y))
        = ε * (x ⬝ᵥ M *ᵥ x) + 2 * (x ⬝ᵥ M *ᵥ y) + ε⁻¹ * (y ⬝ᵥ M *ᵥ y) := by
      field_simp
    rwa [he] at h4
  rw [h2]
  linarith [h3, hB]

end Matrix
