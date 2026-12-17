import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Full rank as injectivity or surjectivity of `mulVec`

For a (not necessarily square) matrix `M : Matrix m n 𝕜` over a field:

* `Matrix.rank_eq_card_width_iff_injective_mulVec`: `M` has full column rank
  iff `M *ᵥ ·` is injective;
* `Matrix.rank_eq_card_height_iff_surjective_mulVec`: `M` has full row rank
  iff `M *ᵥ ·` is surjective.

Mathlib has the square case (`Matrix.mulVec_surjective_iff_isUnit`) and the
bound `Matrix.rank_le_card_width`; these are the rank–nullity bridges for
rectangular matrices.
-/

namespace Matrix

variable {𝕜 : Type*} [Field 𝕜] {m n : Type*}

/-- A matrix over a field has full column rank iff `M *ᵥ ·` is injective,
by rank–nullity for `M.mulVecLin`. -/
lemma rank_eq_card_width_iff_injective_mulVec [Fintype n] (M : Matrix m n 𝕜) :
    M.rank = Fintype.card n ↔ Function.Injective M.mulVec := by
  -- stage: recast injectivity as `ker (mulVecLin M) = ⊥`.
  rw [show Function.Injective M.mulVec ↔ LinearMap.ker M.mulVecLin = ⊥ from
    (LinearMap.ker_eq_bot (f := M.mulVecLin)).symm]
  -- stage: rank–nullity for `mulVecLin M`, with domain dimension `card n`.
  have hrank_nullity :=
    LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_pi] at hrank_nullity
  unfold Matrix.rank
  constructor
  · -- Full rank ⇒ nullity zero ⇒ kernel is trivial.
    intro hrank_full
    have hker_finrank_zero :
        Module.finrank 𝕜 (LinearMap.ker M.mulVecLin) = 0 := by omega
    exact Submodule.finrank_eq_zero.mp hker_finrank_zero
  · -- Trivial kernel ⇒ nullity zero ⇒ rank fills the domain.
    intro hker_bot
    rw [hker_bot, finrank_bot] at hrank_nullity
    omega

/-- A matrix over a field has full row rank iff `M *ᵥ ·` is surjective. -/
lemma rank_eq_card_height_iff_surjective_mulVec
    [Fintype m] [Fintype n] (M : Matrix m n 𝕜) :
    M.rank = Fintype.card m ↔ Function.Surjective M.mulVec := by
  -- stage: recast surjectivity of `M *ᵥ ·` as `range (mulVecLin M) = ⊤`.
  rw [show Function.Surjective M.mulVec ↔ LinearMap.range M.mulVecLin = ⊤ from
    (LinearMap.range_eq_top (f := M.mulVecLin)).symm]
  unfold Matrix.rank
  constructor
  · -- Rank = ambient dimension ⇒ range fills the codomain.
    intro hrank_full
    apply Submodule.eq_top_of_finrank_eq
    rw [hrank_full, Module.finrank_pi]
  · -- Range = ⊤ ⇒ its dimension equals `card m`.
    intro hrange_top
    rw [hrange_top, finrank_top, Module.finrank_pi]

end Matrix
