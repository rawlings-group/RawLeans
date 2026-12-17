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
Proposition 12.a part 1 (`prop:SPalt`): the equivalence between
`min_u max_w V` and the stationary conditions, which the note establishes by a
slack variable, prop:mina, and three invertible row operations.

The route here is different.  For `M₂₂ ≤ 0` the inner maximum over `w` is
attained exactly on the affine set

    Φ = {(u,w) : M₁₂'u + M₂₂w + d₂ = 0}

so `min_u max_w V` IS the minimization of the *full* block quadratic `V(u,w)`
over Φ -- a linearly constrained problem, to which prop:mina/prop:minb apply
directly.
-/

open Matrix

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

variable {M12 : Matrix m n ℝ} {M22 : Matrix n n ℝ}

variable {M11 : Matrix m m ℝ}

omit [DecidableEq m] [DecidableEq n] in
lemma elim_eq_elim_iff {a c : m → ℝ} {b d : n → ℝ} :
    Sum.elim a b = Sum.elim c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    exact ⟨funext fun i => congrFun h (Sum.inl i), funext fun i => congrFun h (Sum.inr i)⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-! ### Φ is exactly where the inner maximum is attained

This is the step that makes `min_u max_w V` and "minimize `V` over Φ" the same
problem, and it is just prop:min in its maximization form applied to the inner
variable. -/

/-! ### Part 2, by the same route with the roles of the blocks exchanged

For `M₁₁ ≥ 0` the inner minimum over `u` is attained exactly on

    Ψ = {(u,w) : M₁₁u + M₁₂w + d₁ = 0}

so `max_w min_u V` is the maximization of `V` over Ψ.  On `N(Ψ)` the block form
reduces to `M̃₁₁`, so the hypothesis `M̃₁₁ ≤ 0` is again exactly what the
constrained problem needs. -/

lemma Vq_neg' {k : Type*} [Fintype k] (D : Matrix k k ℝ) (c v : k → ℝ) :
    Vq (-D) (-c) v = -(Vq D c v) := by
  simp only [Vq, neg_mulVec, dotProduct_neg]; ring

/-- The maximization form of `kkt_iff`. -/
theorem kkt_iff_max {k l : Type*} [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l]
    (D : Matrix k k ℝ) (d : k → ℝ) (hD : Dᵀ = D) (A : Matrix l k ℝ) (b : l → ℝ)
    (hker : ∀ p, A *ᵥ p = 0 → p ⬝ᵥ D *ᵥ p ≤ 0)
    (u : k → ℝ) (hfeas : A *ᵥ u = b) :
    (∀ v, A *ᵥ v = b → Vq D d v ≤ Vq D d u) ↔ ∃ γ, D *ᵥ u + d = Aᵀ *ᵥ γ := by
  have h := kkt_iff (-D) (-d) (by rw [Matrix.transpose_neg, hD]) A b
    (fun p hp => by
      have hp' := hker p hp
      simp only [neg_mulVec, dotProduct_neg]
      linarith) u hfeas
  simp only [Vq_neg', neg_le_neg_iff] at h
  rw [h]
  constructor
  · rintro ⟨γ, hγ⟩
    refine ⟨-γ, ?_⟩
    rw [mulVec_neg, ← hγ, neg_mulVec]
    abel
  · rintro ⟨γ, hγ⟩
    refine ⟨-γ, ?_⟩
    rw [mulVec_neg, neg_mulVec, show -(D *ᵥ u) + -d = -(D *ᵥ u + d) from by abel, hγ]

end Optimization
