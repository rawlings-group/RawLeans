/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Closed forms of linear recurrences

A forced linear recurrence `x(T+1) = f(x(T)) + u(T)` with an additive map
`f` has the closed form (variation of constants)

`x(T) = f^T(x(0)) + ∑_{j<T} f^{T-1-j}(u(j))`.

This file proves it once, for an additive map (`AddMonoidHom.rec_unroll`),
and reads off the forms used across the library:

* `Module.End.rec_unroll`: `f` a linear endomorphism, with `f ^ T`;
* `Matrix.mulVec_rec_unroll`: the state recursion `x(T+1) = A x(T) + u(T)`;
* `Matrix.sylvester_rec_unroll`: the two-sided matrix recursion
  `X(T+1) = L X(T) B + η(T)`, and `Matrix.sylvester_rec_unroll'` with the
  sum index reflected;
* `Matrix.posSemidef_sylvester_rec_unroll_sub`: the Löwner version, where
  `D(T+1) ⪯ F D(T) Fᵀ + X(T)` unrolls to
  `D(T) ⪯ F^T D(0) (F^T)ᵀ + ∑_{j<T} F^{T-1-j} X(j) (F^{T-1-j})ᵀ`.

It also records the unforced recurrence started at an eigenvector:
`A v = μ v` gives `A^k v = μ^k v` (`Matrix.pow_mulVec_eq_pow_smul_of_mulVec_eq_smul`).
-/

open Finset

namespace AddMonoidHom

variable {M : Type*} [AddCommMonoid M]

/-- **Variation of constants** for an additive map `f`: a sequence with
`x(T+1) = f(x(T)) + u(T)` is `x(T) = f^T(x(0)) + ∑_{j<T} f^{T-1-j}(u(j))`. -/
theorem rec_unroll (f : M →+ M) {x u : ℕ → M}
    (hrec : ∀ T, x (T + 1) = f (x T) + u T) (T : ℕ) :
    x T = f^[T] (x 0) + ∑ j ∈ Finset.range T, f^[T - 1 - j] (u j) := by
  induction T with
  | zero => simp
  | succ T ih =>
    -- one more application of `f` raises every exponent by one
    have hshift : ∀ j ∈ Finset.range T, f (f^[T - 1 - j] (u j)) = f^[T - j] (u j) := by
      intro j hj
      rw [← Function.iterate_succ_apply' f,
        show (T - 1 - j).succ = T - j by have := Finset.mem_range.mp hj; omega]
    rw [hrec T, ih, map_add, map_sum, sum_congr rfl hshift,
      ← Function.iterate_succ_apply' f, sum_range_succ, Nat.add_sub_cancel,
      Nat.sub_self, Function.iterate_zero_apply, add_assoc]

end AddMonoidHom

namespace Module.End

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- **Variation of constants** for a linear endomorphism `f`: a sequence
with `x(T+1) = f(x(T)) + u(T)` is `x(T) = f^T(x(0)) + ∑_{j<T} f^{T-1-j}(u(j))`. -/
theorem rec_unroll (f : Module.End R M) {x u : ℕ → M}
    (hrec : ∀ T, x (T + 1) = f (x T) + u T) (T : ℕ) :
    x T = (f ^ T) (x 0) + ∑ j ∈ range T, (f ^ (T - 1 - j)) (u j) := by
  simpa only [Module.End.coe_pow, LinearMap.toAddMonoidHom_coe] using
    f.toAddMonoidHom.rec_unroll (x := x) (u := u) hrec T

end Module.End

namespace Matrix

variable {ι κ R : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

section Semiring

variable [Semiring R]

/-- Iterating `v ↦ A v` is multiplying by the power: `(A ·)^[k] v = A^k v`. -/
private lemma iterate_mulVec (A : Matrix ι ι R) (k : ℕ) (v : ι → R) :
    (A *ᵥ ·)^[k] v = A ^ k *ᵥ v := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, mulVec_mulVec, ← pow_succ']

/-- Iterating `X ↦ L X B` is the two-sided power: `(L · B)^[k] X = L^k X B^k`. -/
private lemma iterate_mul_mul (L : Matrix ι ι R) (B : Matrix κ κ R) (k : ℕ)
    (X : Matrix ι κ R) :
    (fun Y => L * Y * B)^[k] X = L ^ k * X * B ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ' L k, pow_succ B k]
    simp only [Matrix.mul_assoc]

/-- **Variation of constants** for the state recursion `x(T+1) = A x(T) + u(T)`:
`x(T) = A^T x(0) + ∑_{j<T} A^{T-1-j} u(j)`. -/
theorem mulVec_rec_unroll (A : Matrix ι ι R) {x u : ℕ → ι → R}
    (hrec : ∀ T, x (T + 1) = A *ᵥ x T + u T) (T : ℕ) :
    x T = A ^ T *ᵥ x 0 + ∑ j ∈ range T, A ^ (T - 1 - j) *ᵥ u j := by
  let f : (ι → R) →+ (ι → R) :=
    { toFun := (A *ᵥ ·), map_zero' := mulVec_zero A, map_add' := mulVec_add A }
  simpa only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk, iterate_mulVec] using
    f.rec_unroll (x := x) (u := u) hrec T

/-- **Unrolling the two-sided recursion** `X(T+1) = L X(T) B + η(T)`:
`X(T) = L^T X(0) B^T + ∑_{j<T} L^{T-1-j} η(j) B^{T-1-j}`. -/
theorem sylvester_rec_unroll {L : Matrix ι ι R} {B : Matrix κ κ R}
    {X η : ℕ → Matrix ι κ R} (hrec : ∀ T, X (T + 1) = L * X T * B + η T) (T : ℕ) :
    X T = L ^ T * X 0 * B ^ T
      + ∑ j ∈ range T, L ^ (T - 1 - j) * η j * B ^ (T - 1 - j) := by
  let f : Matrix ι κ R →+ Matrix ι κ R :=
    { toFun := fun Y => L * Y * B
      map_zero' := by rw [Matrix.mul_zero, Matrix.zero_mul]
      map_add' := fun Y Z => by rw [Matrix.mul_add, Matrix.add_mul] }
  simpa only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk, iterate_mul_mul] using
    f.rec_unroll (x := X) (u := η) hrec T

/-- `sylvester_rec_unroll` with the sum index reflected:
`X(T) = L^T X(0) B^T + ∑_{j<T} L^j η(T-1-j) B^j`. -/
theorem sylvester_rec_unroll' {L : Matrix ι ι R} {B : Matrix κ κ R}
    {X η : ℕ → Matrix ι κ R} (hrec : ∀ T, X (T + 1) = L * X T * B + η T) (T : ℕ) :
    X T = L ^ T * X 0 * B ^ T
      + ∑ j ∈ range T, L ^ j * η (T - 1 - j) * B ^ j := by
  rw [sylvester_rec_unroll hrec T, ← sum_range_reflect]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [show T - 1 - (T - 1 - j) = j by have := mem_range.mp hj; omega]

end Semiring

section Eigenvector

variable [CommSemiring R]

/-- On an eigenvector the powers act by the powers of the eigenvalue:
`A v = μ v` gives `A^k v = μ^k v`. -/
theorem pow_mulVec_eq_pow_smul_of_mulVec_eq_smul {A : Matrix ι ι R} {μ : R}
    {v : ι → R} (h : A *ᵥ v = μ • v) (k : ℕ) :
    A ^ k *ᵥ v = μ ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, h, smul_smul, ← pow_succ]

end Eigenvector

/-- **The Löwner version**: if `D(T+1) ⪯ F D(T) Fᵀ + X(T)` for every `T`, then
`D(T) ⪯ F^T D(0) (F^T)ᵀ + ∑_{j<T} F^{T-1-j} X(j) (F^{T-1-j})ᵀ`. The gap is
`∑_{j<T} F^{T-1-j} Y(j) (F^{T-1-j})ᵀ`, where `Y(j) ⪰ 0` is the slack of the
`j`-th step. -/
theorem posSemidef_sylvester_rec_unroll_sub {F : Matrix ι ι ℝ} {D X : ℕ → Matrix ι ι ℝ}
    (hstep : ∀ T, (F * D T * Fᵀ + X T - D (T + 1)).PosSemidef) (T : ℕ) :
    (F ^ T * D 0 * (F ^ T)ᵀ
      + ∑ j ∈ range T, F ^ (T - 1 - j) * X j * (F ^ (T - 1 - j))ᵀ
      - D T).PosSemidef := by
  -- the step slack `Y(T)` turns the inequality into an equality recursion
  set Y : ℕ → Matrix ι ι ℝ := fun T => F * D T * Fᵀ + X T - D (T + 1) with hY
  have hrec : ∀ T, D (T + 1) = F * D T * Fᵀ + (X T - Y T) := fun T => by
    simp only [hY]
    abel
  have hunroll := sylvester_rec_unroll hrec T
  simp only [← transpose_pow] at hunroll
  have hgap : F ^ T * D 0 * (F ^ T)ᵀ
        + ∑ j ∈ range T, F ^ (T - 1 - j) * X j * (F ^ (T - 1 - j))ᵀ - D T
      = ∑ j ∈ range T, F ^ (T - 1 - j) * Y j * (F ^ (T - 1 - j))ᵀ := by
    rw [hunroll, ← sub_eq_zero]
    simp only [Matrix.mul_sub, Matrix.sub_mul, sum_sub_distrib]
    abel
  rw [hgap]
  refine posSemidef_sum _ fun j _ => ?_
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (hstep j).mul_mul_conjTranspose_same (F ^ (T - 1 - j))

end Matrix
