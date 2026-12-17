import Mathlib
import RawLeans.Matrix.Pseudoinverse
import RawLeans.Optimization.QuadraticMin
import RawLeans.Optimization.QuadMinSemidef
set_option linter.style.header false

namespace Optimization

/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/

/-
Proposition 5.b (`prop:minb`): minimum of a *general* (possibly
indefinite) symmetric quadratic subject to `Au = b`.

The paper's condition (a) is `V₂'DV₂ ≥ 0` with the columns of `V₂` a basis for
`N(A)`.  That is the coordinate form of "`D ≥ 0` on `N(A)`"; the coordinate-free
version is used here and the two are reconciled in `psd_on_ker_iff_basis`.
-/

open Matrix

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- **Proposition 5.b, part 1, necessity of (a).**  If a constrained minimum
exists then `D ≥ 0` on `N(A)`. -/
theorem psd_on_ker_of_min (D : Matrix n n ℝ) (d : n → ℝ) (hD : Dᵀ = D)
    (A : Matrix m n ℝ) (b : m → ℝ) (u : n → ℝ) (hfeas : A *ᵥ u = b)
    (hmin : ∀ v, A *ᵥ v = b → Vq D d u ≤ Vq D d v) :
    ∀ p, A *ᵥ p = 0 → 0 ≤ p ⬝ᵥ D *ᵥ p := by
  intro p hp
  have hstep : ∀ α : ℝ, Vq D d u ≤ Vq D d u + α * (p ⬝ᵥ (D *ᵥ u + d))
      + (1/2) * (α ^ 2 * (p ⬝ᵥ D *ᵥ p)) := by
    intro α
    rw [← Vq_step (D := D) (d := d) hD u p α]
    exact hmin _ (by rw [mulVec_add, mulVec_smul, hp, hfeas, smul_zero, add_zero])
  -- steps `α = 1` and `α = -1` bracket the linear term away
  have h1 := hstep 1
  have h2 := hstep (-1)
  nlinarith [h1, h2]

/-- **Proposition 5.b, part 1.**  A solution exists iff `D ≥ 0` on `N(A)` and
`[d; b] ∈ R(M)`. -/
theorem minb_exists (D : Matrix n n ℝ) (d : n → ℝ) (hD : Dᵀ = D)
    (A : Matrix m n ℝ) (b : m → ℝ) :
    (∃ u, A *ᵥ u = b ∧ ∀ v, A *ᵥ v = b → Vq D d u ≤ Vq D d v)
      ↔ ((∀ p, A *ᵥ p = 0 → 0 ≤ p ⬝ᵥ D *ᵥ p) ∧ ∃ z, Mblk D A *ᵥ z = cblk d b) := by
  constructor
  · rintro ⟨u, hfeas, hmin⟩
    have ha := psd_on_ker_of_min D d hD A b u hfeas hmin
    obtain ⟨γ, hγ⟩ := (kkt_iff D d hD A b ha u hfeas).mp hmin
    refine ⟨ha, -Sum.elim u γ, ?_⟩
    rw [mulVec_neg, (Mblk_mulVec_eq D d A b u γ).mpr ⟨hγ, hfeas⟩, neg_neg]
  · rintro ⟨ha, z, hz⟩
    have hz' : Mblk D A *ᵥ Sum.elim (fun i => -z (Sum.inl i)) (fun i => -z (Sum.inr i))
        = -(cblk d b) := by
      have he : Sum.elim (fun i => -z (Sum.inl i)) (fun i => -z (Sum.inr i)) = -z := by
        funext i; cases i <;> rfl
      rw [he, mulVec_neg, hz]
    obtain ⟨hγ, hfeas⟩ := (Mblk_mulVec_eq D d A b _ _).mp hz'
    exact ⟨_, hfeas, (kkt_iff D d hD A b ha _ hfeas).mpr ⟨_, hγ⟩⟩

/-- The paper's coordinate condition `V₂'DV₂ ≥ 0` agrees with "`D ≥ 0` on
`N(A)`" whenever the columns of `V₂` span `N(A)`.  No basis, orthonormality or
SVD is needed -- spanning is enough. -/
lemma psd_on_ker_iff_basis {k : Type*} [Fintype k] (D : Matrix n n ℝ) (A : Matrix m n ℝ)
    (V2 : Matrix n k ℝ) (hspan : ∀ p, A *ᵥ p = 0 ↔ ∃ α, V2 *ᵥ α = p) :
    (∀ p, A *ᵥ p = 0 → 0 ≤ p ⬝ᵥ D *ᵥ p)
      ↔ ∀ α : k → ℝ, 0 ≤ α ⬝ᵥ (V2ᵀ * D * V2) *ᵥ α := by
  have hrw : ∀ α : k → ℝ, α ⬝ᵥ (V2ᵀ * D * V2) *ᵥ α = (V2 *ᵥ α) ⬝ᵥ D *ᵥ (V2 *ᵥ α) := by
    intro α
    rw [← dot_transpose', Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  constructor
  · intro h α
    rw [hrw]
    exact h _ ((hspan _).mpr ⟨α, rfl⟩)
  · intro h p hp
    obtain ⟨α, hα⟩ := (hspan p).mp hp
    rw [← hα, ← hrw]
    exact h α

end Optimization
