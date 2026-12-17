/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/
import RawLeans.Matrix.Spectral.Splitting

/-!
# The Sylvester equation and block decoupling

* `Matrix.sylvester_existsUnique`: when `A` and `B` have no common complex
  eigenvalue, the Sylvester equation `A X − X B = C` has exactly one real
  solution for every right-hand side. The map `X ↦ A X − X B` is injective
  (from `A X = X B` follows `χ_B(A) X = X χ_B(B) = 0`, and `χ_B(A)` is
  invertible because `χ_A` and `χ_B` are coprime), hence bijective.
* `Matrix.fromBlocks_decouple`: a solution of `A₁ X − X A₂ = −A₁₂`
  decouples the block-triangular matrix `[[A₁, A₁₂], [0, A₂]]`: conjugating by
  `[[I, X], [0, I]]` gives `diag(A₁, A₂)`.
* `Matrix.spectrum_complexify_fromBlocks_left_subset`,
  `Matrix.spectrum_complexify_fromBlocks_right_subset`: an eigenvalue of a
  diagonal block of `diag(A₁, A₂)` is one of the whole.

The block-triangular form that the decoupling starts from is
`Matrix.exists_spectral_blockTriangular` (`RawLeans.Matrix.Spectral.Splitting`).
-/

namespace Matrix

open Polynomial

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Two real matrices without a common complex eigenvalue have coprime
characteristic polynomials. -/
lemma isCoprime_charpoly_of_disjoint_spectrum {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ}
    (hAB : ∀ μ ∈ spectrum ℂ (complexify A), μ ∉ spectrum ℂ (complexify B)) :
    IsCoprime A.charpoly B.charpoly := by
  rw [← isCoprime_map Complex.ofRealHom, ← charpoly_complexify, ← charpoly_complexify,
    isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := ℂ) ℂ]
  intro μ
  by_contra h
  rw [not_or, not_not, not_not, coe_aeval_eq_eval] at h
  exact hAB μ (mem_spectrum_iff_isRoot_charpoly.mpr h.1) (mem_spectrum_iff_isRoot_charpoly.mpr h.2)

/-- The Sylvester operator `X ↦ A X − X B`. -/
def sylvesterMap (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) : Matrix ι κ ℝ →ₗ[ℝ] Matrix ι κ ℝ where
  toFun X := A * X - X * B
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]; abel
  map_smul' c X := by
    rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_sub]

omit [DecidableEq ι] [DecidableEq κ] in
/-- The Sylvester operator sends `X` to `A X − X B`. -/
lemma sylvesterMap_apply (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) (X : Matrix ι κ ℝ) :
    sylvesterMap A B X = A * X - X * B := rfl

/-- **The Sylvester equation with disjoint spectra**: if `A` and `B` have no
common complex eigenvalue, then for every `C` there is exactly one real `X`
with `A X − X B = C`. -/
theorem sylvester_existsUnique {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ}
    (hAB : ∀ μ ∈ spectrum ℂ (complexify A), μ ∉ spectrum ℂ (complexify B))
    (C : Matrix ι κ ℝ) :
    ∃! X : Matrix ι κ ℝ, A * X - X * B = C := by
  -- `χ_B(A)` is invertible: a Bezout identity `u χ_A + v χ_B = 1` evaluates to
  -- `v(A) χ_B(A) = 1` by Cayley–Hamilton
  obtain ⟨u, v, huv⟩ := isCoprime_charpoly_of_disjoint_spectrum hAB
  have hinv : aeval A v * aeval A B.charpoly = 1 := by
    have h := congrArg (aeval A) huv
    rwa [map_add, map_mul, map_mul, aeval_self_charpoly, Matrix.mul_zero, zero_add,
      map_one] at h
  -- the Sylvester operator is injective: `A X = X B` gives `p(A) X = X p(B)`
  have hinj : Function.Injective (sylvesterMap A B) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro X hX
    have hAX : A * X = X * B := sub_eq_zero.mp hX
    have hpoly : ∀ p : ℝ[X], aeval A p * X = X * aeval B p := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add, map_add, Matrix.add_mul, Matrix.mul_add, hp, hq]
      | monomial n a =>
        have hpow : A ^ n * X = X * B ^ n := by
          induction n with
          | zero => rw [pow_zero, pow_zero, Matrix.one_mul, Matrix.mul_one]
          | succ n ih =>
            rw [pow_succ, pow_succ, Matrix.mul_assoc, hAX, ← Matrix.mul_assoc, ih,
              Matrix.mul_assoc]
        simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.one_mul, hpow]
    calc X = aeval A v * aeval A B.charpoly * X := by rw [hinv, Matrix.one_mul]
    _ = aeval A v * (X * aeval B B.charpoly) := by rw [Matrix.mul_assoc, hpoly]
    _ = 0 := by rw [aeval_self_charpoly, Matrix.mul_zero, Matrix.mul_zero]
  -- on a finite-dimensional space, injective means bijective
  obtain ⟨X, hX⟩ := LinearMap.injective_iff_surjective.mp hinj C
  exact ⟨X, hX, fun Y hY => hinj (by rw [sylvesterMap_apply, hY, ← hX, sylvesterMap_apply])⟩

variable {k l : Type*} [Fintype k] [Fintype l] [DecidableEq k] [DecidableEq l]

/-- The shear `[[I, X], [0, I]]` is inverted by `[[I, −X], [0, I]]`. -/
lemma fromBlocks_shear_mul_shear_neg (X : Matrix k l ℝ) :
    fromBlocks (1 : Matrix k k ℝ) X 0 (1 : Matrix l l ℝ) * fromBlocks 1 (-X) 0 1 = 1 := by
  rw [fromBlocks_multiply]
  simp [fromBlocks_one]

/-- The shear `[[I, −X], [0, I]]` is inverted by `[[I, X], [0, I]]`. -/
lemma fromBlocks_shear_neg_mul_shear (X : Matrix k l ℝ) :
    fromBlocks (1 : Matrix k k ℝ) (-X) 0 (1 : Matrix l l ℝ) * fromBlocks 1 X 0 1 = 1 := by
  rw [fromBlocks_multiply]
  simp [fromBlocks_one]

/-- **Block decoupling by a Sylvester solution**: if `A₁ X − X A₂ = −A₁₂`,
the similarity `[[I, X], [0, I]]` turns `[[A₁, A₁₂], [0, A₂]]` into
`diag(A₁, A₂)`. -/
theorem fromBlocks_decouple {A₁ : Matrix k k ℝ} {A₁₂ : Matrix k l ℝ} {A₂ : Matrix l l ℝ}
    {X : Matrix k l ℝ} (hX : A₁ * X - X * A₂ = -A₁₂) :
    fromBlocks 1 (-X) 0 1 * fromBlocks A₁ A₁₂ 0 A₂ * fromBlocks 1 X 0 1
      = fromBlocks A₁ 0 0 A₂ := by
  rw [fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, zero_add,
    add_zero, Matrix.neg_mul]
  rw [show A₁₂ = -(A₁ * X - X * A₂) by rw [hX, neg_neg]]
  congr 1
  abel

/-- An eigenvalue of the lower diagonal block of `diag(A₁, A₂)` is an
eigenvalue of the whole. -/
lemma spectrum_complexify_fromBlocks_right_subset (A₁ : Matrix k k ℝ) (A₂ : Matrix l l ℝ) :
    spectrum ℂ (complexify A₂) ⊆ spectrum ℂ (complexify (fromBlocks A₁ 0 0 A₂)) := by
  intro μ hμ
  obtain ⟨w, hw0, hw⟩ := exists_mulVec_eq_smul_of_mem_spectrum hμ
  refine mem_spectrum_of_mulVec_eq_smul (v := Sum.elim (0 : k → ℂ) w) ?_ ?_
  · intro h
    exact hw0 (funext fun j => by simpa using congrFun h (Sum.inr j))
  · rw [complexify, fromBlocks_map]
    funext i
    rcases i with i | i <;> simp [fromBlocks_mulVec, ← complexify.eq_def, hw]

/-- An eigenvalue of the upper diagonal block of `diag(A₁, A₂)` is an
eigenvalue of the whole. -/
lemma spectrum_complexify_fromBlocks_left_subset (A₁ : Matrix k k ℝ) (A₂ : Matrix l l ℝ) :
    spectrum ℂ (complexify A₁) ⊆ spectrum ℂ (complexify (fromBlocks A₁ 0 0 A₂)) := by
  intro μ hμ
  obtain ⟨w, hw0, hw⟩ := exists_mulVec_eq_smul_of_mem_spectrum hμ
  refine mem_spectrum_of_mulVec_eq_smul (v := Sum.elim w (0 : l → ℂ)) ?_ ?_
  · intro h
    exact hw0 (funext fun j => by simpa using congrFun h (Sum.inl j))
  · rw [complexify, fromBlocks_map]
    funext i
    rcases i with i | i <;> simp [fromBlocks_mulVec, ← complexify.eq_def, hw]

end Matrix
