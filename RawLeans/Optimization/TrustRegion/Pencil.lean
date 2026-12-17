import Mathlib
import RawLeans.Matrix.Pseudoinverse
import RawLeans.Optimization.QuadraticMin
import RawLeans.Optimization.TrustRegion.Bridge
import RawLeans.Optimization.TrustRegion.Problem
import RawLeans.Optimization.TrustRegion.DualDerivative
import RawLeans.Matrix.SchurComplementPSD
set_option linter.style.header false

namespace Optimization

/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/

/-
Lemma 16 (`lem:dLquad`) statements 2 and 3: that `λ_P` really is the multiplier,
and the optimal value (eq:dLsol).

`Conquad.pencil_eigenvalue_of_secular` proves one direction of the
correspondence -- a root of the secular equation above the spectrum is a real
eigenvalue of `P = [D I; dd' D]`.  The note's `λ_P` is defined as the LARGEST
real eigenvalue of `P`, so the direction that matters for the definition to be
usable is the converse, and it was missing.

Everything is phrased through the stationary point rather than the secular sum:
above the spectrum `S(λ) = D - λI` is invertible, `w(λ) = -S(λ)⁻¹d` is the
unique stationary point, and the secular equation `d'(λI-D)⁻²d = 1` is exactly
`w(λ)'w(λ) = 1`.  That avoids eigencoordinates in this file entirely.
-/

open Matrix Set

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Invertibility above the spectrum -/

/-- `D - λI` has trivial kernel above the spectrum. -/
lemma shift_ker_trivial {D : Matrix n n ℝ} (hD : D.IsHermitian) {a : ℝ}
    (ha : ∀ i, hD.eigenvalues i ≤ a) {lam : ℝ} (hlam : a < lam) (z : n → ℝ)
    (hz : (D - lam • (1 : Matrix n n ℝ)) *ᵥ z = 0) : z = 0 := by
  have hq : z ⬝ᵥ (D - lam • (1 : Matrix n n ℝ)) *ᵥ z = 0 := by rw [hz, dotProduct_zero]
  have hexp : z ⬝ᵥ (D - lam • (1 : Matrix n n ℝ)) *ᵥ z = z ⬝ᵥ D *ᵥ z - lam * (z ⬝ᵥ z) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
  have hb := quad_le_of_eigenvalues hD ha z
  have hzz : 0 ≤ z ⬝ᵥ z := dot_self_nonneg _
  rw [hexp] at hq
  have : z ⬝ᵥ z = 0 := by nlinarith [hb, hq, hzz]
  exact dotProduct_self_eq_zero.mp this

/-- The stationary point is unique above the spectrum. -/
lemma stationary_unique {D : Matrix n n ℝ} (hD : D.IsHermitian) {a : ℝ}
    (ha : ∀ i, hD.eigenvalues i ≤ a) {lam : ℝ} (hlam : a < lam) {d w w' : n → ℝ}
    (hw : (D - lam • (1 : Matrix n n ℝ)) *ᵥ w + d = 0)
    (hw' : (D - lam • (1 : Matrix n n ℝ)) *ᵥ w' + d = 0) : w = w' := by
  have hdiff : (D - lam • (1 : Matrix n n ℝ)) *ᵥ (w - w') = 0 := by
    rw [Matrix.mulVec_sub]
    funext i
    have h1 := congrFun hw i
    have h2 := congrFun hw' i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at h1 h2 ⊢
    linarith
  have := shift_ker_trivial hD ha hlam _ hdiff
  funext i
  have := congrFun this i
  simp only [Pi.sub_apply, Pi.zero_apply] at this
  linarith

/-! ### The converse pencil direction -/

/-- **The converse of `pencil_eigenvalue_of_secular`.**  A real eigenvalue of
`P = [D I; dd' D]` lying above the spectrum of `D` makes the stationary point
have unit norm -- that is, it is a root of the secular equation.

The argument is short.  Writing `z = (u,v)`, the top block gives
`v = (λI-D)u` and the bottom `d(d'u) = (λI-D)²u`.  With `w` the stationary
point, `(λI-D)w = d`, so `(λI-D)²u = (λI-D)(w·(d'u))` and invertibility gives
`(λI-D)u = w(d'u)`.  Pairing with `d` on the left,
`d'u = w'(λI-D)u = (w'w)(d'u)`, and `d'u ≠ 0` because otherwise `u = 0` and
then `v = 0`. -/
theorem secular_of_pencil_eigenvalue {D : Matrix n n ℝ} (hD : D.IsHermitian) (d : n → ℝ)
    {a : ℝ} (ha : ∀ i, hD.eigenvalues i ≤ a) {lam : ℝ} (hlam : a < lam)
    {w : n → ℝ} (hw : (D - lam • (1 : Matrix n n ℝ)) *ᵥ w + d = 0)
    {z : n ⊕ n → ℝ} (hznz : z ≠ 0)
    (hz : Matrix.fromBlocks D 1 (Matrix.vecMulVec d d) D *ᵥ z = lam • z) :
    w ⬝ᵥ w = 1 := by
  have hDsym : Dᵀ = D := Matrix.isHermitian_iff_isSymm.mp hD
  set S : Matrix n n ℝ := D - lam • (1 : Matrix n n ℝ) with hS
  have hSsym : Sᵀ = S := shift_transpose hDsym lam
  set u : n → ℝ := z ∘ Sum.inl with hu
  set v : n → ℝ := z ∘ Sum.inr with hv
  have hzz : Sum.elim u v = z := by funext i; cases i <;> rfl
  rw [← hzz, Matrix.fromBlocks_mulVec] at hz
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr] at hz
  -- the two block rows
  have htop : D *ᵥ u + v = lam • u := by
    funext i
    have hi := congrFun hz (Sum.inl i)
    simpa using hi
  have hbot : (Matrix.vecMulVec d d) *ᵥ u + D *ᵥ v = lam • v := by
    funext i
    have hi := congrFun hz (Sum.inr i)
    simpa using hi
  -- `v = -S u`
  have hvS : v = -(S *ᵥ u) := by
    funext i
    have hi := congrFun htop i
    simp only [hS, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at hi ⊢
    linarith
  -- `d (d'u) = S² u`
  have hvm : (Matrix.vecMulVec d d) *ᵥ u = (d ⬝ᵥ u) • d := by
    funext i
    simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hvm] at hbot
  have hSexp : ∀ y : n → ℝ, S *ᵥ y = D *ᵥ y - lam • y := by
    intro y
    rw [hS, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hdu : (d ⬝ᵥ u) • d = S *ᵥ (S *ᵥ u) := by
    have h1 : (d ⬝ᵥ u) • d = lam • v - D *ᵥ v := by rw [← hbot]; abel
    rw [h1, hvS, hSexp (S *ᵥ u), Matrix.mulVec_neg, smul_neg]
    abel
  -- `S w = -d`
  have hSw : S *ᵥ w = -d := by
    funext i
    have hi := congrFun hw i
    simp only [Pi.add_apply, Pi.zero_apply, Pi.neg_apply] at hi ⊢
    linarith
  -- `d'u ≠ 0`
  have hdune : d ⬝ᵥ u ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hdu
    have hSu : S *ᵥ u = 0 := shift_ker_trivial hD ha hlam _ hdu.symm
    have hu0 : u = 0 := shift_ker_trivial hD ha hlam _ hSu
    have hv0 : v = 0 := by rw [hvS, hSu, neg_zero]
    exact hznz (by rw [← hzz, hu0, hv0]; funext i; cases i <;> rfl)
  -- `S u = -(d'u) w`, by invertibility
  have hSu : S *ᵥ u = -((d ⬝ᵥ u) • w) := by
    have h1 : S *ᵥ (S *ᵥ u) = S *ᵥ (-((d ⬝ᵥ u) • w)) := by
      rw [← hdu, Matrix.mulVec_neg, Matrix.mulVec_smul, hSw]
      funext i
      simp
    have h2 : S *ᵥ ((S *ᵥ u) - (-((d ⬝ᵥ u) • w))) = 0 := by
      rw [Matrix.mulVec_sub, h1, sub_self]
    have := shift_ker_trivial hD ha hlam _ h2
    funext i
    have := congrFun this i
    simp only [Pi.sub_apply, Pi.zero_apply] at this
    linarith
  -- pair with `w`: `d'u = w'(Su)·(-1) = (w'w)(d'u)`
  have hkey : d ⬝ᵥ u = (w ⬝ᵥ w) * (d ⬝ᵥ u) := by
    have h1 : w ⬝ᵥ (S *ᵥ u) = (S *ᵥ w) ⬝ᵥ u := by
      rw [(isHermitian_of_transpose hSsym).dotProduct_mulVec_comm w u, dotProduct_comm]
    rw [hSu, hSw] at h1
    simp only [dotProduct_neg, neg_dotProduct, dotProduct_smul, smul_eq_mul] at h1
    linarith
  have := mul_right_cancel₀ hdune (by linarith [hkey] : (1:ℝ) * (d ⬝ᵥ u) = (w ⬝ᵥ w) * (d ⬝ᵥ u))
  linarith [this]

/-! ### The correspondence, and uniqueness of the root -/

/-- **Lemma 16 statement 2, the correspondence.**  Above the spectrum, `λ` is a
real eigenvalue of the pencil `P` exactly when the stationary point at `λ` has
unit norm, i.e. exactly when `λ` is a root of the secular equation. -/
theorem pencil_eigenvalue_iff {D : Matrix n n ℝ} (hD : D.IsHermitian) (d : n → ℝ)
    {a : ℝ} (ha : ∀ i, hD.eigenvalues i ≤ a) {lam : ℝ} (hlam : a < lam)
    {w : n → ℝ} (hw : (D - lam • (1 : Matrix n n ℝ)) *ᵥ w + d = 0) :
    (∃ z : n ⊕ n → ℝ, z ≠ 0 ∧
        Matrix.fromBlocks D 1 (Matrix.vecMulVec d d) D *ᵥ z = lam • z)
      ↔ w ⬝ᵥ w = 1 := by
  constructor
  · rintro ⟨z, hznz, hz⟩
    exact secular_of_pencil_eigenvalue hD d ha hlam hw hznz hz
  · intro hnorm
    have hlt : ∀ i, hD.eigenvalues i < lam := fun i => lt_of_le_of_lt (ha i) hlam
    obtain ⟨w0, hstat0, hnorm0, -⟩ := exists_stationary_of_gt_eigenvalues hD d lam hlt
    have heq : w0 = w := stationary_unique hD ha hlam hstat0 hw
    rw [heq, hnorm] at hnorm0
    exact pencil_eigenvalue_of_secular hD d hlt hnorm0.symm

/-- The secular sum is strictly decreasing above the spectrum, once it is
nonzero.  This is what makes `λ_P` well defined. -/
theorem secular_sum_strict_anti {ι : Type*} [Fintype ι] (c μ : ι → ℝ) {a : ℝ}
    (hμ : ∀ i, μ i ≤ a) {l1 l2 : ℝ} (h1 : a < l1) (hlt : l1 < l2)
    (hpos : 0 < ∑ i, (c i) ^ 2 / (l1 - μ i) ^ 2) :
    ∑ i, (c i) ^ 2 / (l2 - μ i) ^ 2 < ∑ i, (c i) ^ 2 / (l1 - μ i) ^ 2 := by
  have hp1 : ∀ i, (0:ℝ) < l1 - μ i := fun i => by linarith [hμ i]
  have hp2 : ∀ i, (0:ℝ) < l2 - μ i := fun i => by linarith [hμ i, hp1 i]
  -- some coordinate is nonzero, else the sum would vanish
  have hex : ∃ j, c j ≠ 0 := by
    by_contra hall
    push Not at hall
    have : ∑ i, (c i) ^ 2 / (l1 - μ i) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hall i]
      simp
    linarith [hpos, this]
  obtain ⟨j, hj⟩ := hex
  refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
  · have hsq : (l1 - μ i) ^ 2 ≤ (l2 - μ i) ^ 2 := by nlinarith [hp1 i, hp2 i]
    have hc : (0:ℝ) ≤ (c i) ^ 2 := sq_nonneg _
    gcongr
    exact pow_pos (hp1 i) 2
  · have hsq : (l1 - μ j) ^ 2 < (l2 - μ j) ^ 2 := by nlinarith [hp1 j, hp2 j]
    have hc : (0:ℝ) < (c j) ^ 2 := by positivity
    gcongr
    exact pow_pos (hp1 j) 2

/-- **The secular root above the spectrum is unique**, so the note's `λ_P` is
well defined: at most one `λ` above the spectrum has `w(λ)'w(λ) = 1`. -/
theorem secular_root_unique {D : Matrix n n ℝ} (hD : D.IsHermitian) (d : n → ℝ)
    {a : ℝ} (ha : ∀ i, hD.eigenvalues i ≤ a) {l1 l2 : ℝ} (h1 : a < l1) (h2 : a < l2)
    {w1 w2 : n → ℝ}
    (hw1 : (D - l1 • (1 : Matrix n n ℝ)) *ᵥ w1 + d = 0)
    (hw2 : (D - l2 • (1 : Matrix n n ℝ)) *ᵥ w2 + d = 0)
    (hn1 : w1 ⬝ᵥ w1 = 1) (hn2 : w2 ⬝ᵥ w2 = 1) : l1 = l2 := by
  have hlt1 : ∀ i, hD.eigenvalues i < l1 := fun i => lt_of_le_of_lt (ha i) h1
  have hlt2 : ∀ i, hD.eigenvalues i < l2 := fun i => lt_of_le_of_lt (ha i) h2
  obtain ⟨v1, hs1, hnn1, -⟩ := exists_stationary_of_gt_eigenvalues hD d l1 hlt1
  obtain ⟨v2, hs2, hnn2, -⟩ := exists_stationary_of_gt_eigenvalues hD d l2 hlt2
  rw [stationary_unique hD ha h1 hs1 hw1, hn1] at hnn1
  rw [stationary_unique hD ha h2 hs2 hw2, hn2] at hnn2
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := secular_sum_strict_anti
      ((hD.eigenvectorUnitary : Matrix n n ℝ)ᵀ *ᵥ d) hD.eigenvalues ha h1 hlt
      (by rw [← hnn1]; norm_num)
    rw [← hnn1, ← hnn2] at this
    linarith
  · have := secular_sum_strict_anti
      ((hD.eigenvectorUnitary : Matrix n n ℝ)ᵀ *ᵥ d) hD.eigenvalues ha h2 hgt
      (by rw [← hnn2]; norm_num)
    rw [← hnn1, ← hnn2] at this
    linarith

/-! ### (eq:dLsol), the optimal value -/

/-- **Lemma 16 statement 2, (eq:dLsol).**  At the optimum the value is
`-½d'(D-λ_P I)⁺d + λ_P/2`. -/
theorem dLsol {D : Matrix n n ℝ} (hD : Dᵀ = D) (d : n → ℝ) {lam : ℝ}
    {P : Matrix n n ℝ} (hP : IsPinv (D - lam • (1 : Matrix n n ℝ)) P)
    (hd : ∃ z, (D - lam • (1 : Matrix n n ℝ)) *ᵥ z = d)
    {ws : n → ℝ} (hst : (D - lam • (1 : Matrix n n ℝ)) *ᵥ ws + d = 0) :
    Lcon D d lam ws = -(1/2) * (d ⬝ᵥ (P *ᵥ d)) + lam / 2 := by
  have hSsym : (D - lam • (1 : Matrix n n ℝ))ᵀ = D - lam • (1 : Matrix n n ℝ) :=
    shift_transpose hD lam
  rw [Lcon_eq, quadmin_value_pinv hSsym hP hd hst]

end Optimization
