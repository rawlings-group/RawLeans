import Mathlib
import RawLeans.Matrix.Pseudoinverse
import RawLeans.Optimization.QuadraticMin
import RawLeans.Optimization.QuadMinSemidef
import RawLeans.Matrix.PseudoinverseSpectral
set_option linter.style.header false

namespace Matrix

open Optimization

/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/

/-
Proposition 6 (`prop:psd`, "Positive semidefinite partitioned matrices"), and
the Schur complement of (eq:schurdef).

The Schur complement is stated with the `IsPinv` predicate rather than a chosen
pseudoinverse, so the result holds for any matrix satisfying the four Penrose
conditions.  Existence is available (`exists_isPinv`) but is not needed here.
-/

open Matrix

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

omit [DecidableEq n] [DecidableEq m] in
lemma elim_dotProduct_elim (a c : n → ℝ) (b d : m → ℝ) :
    Sum.elim a b ⬝ᵥ Sum.elim c d = a ⬝ᵥ c + b ⬝ᵥ d := by
  simp [dotProduct, Fintype.sum_sum_type]

/-- If the convex quadratic is bounded below then `d ∈ R(D)`.  The note gets
this from convexity plus `prop:min`; here it follows from the fundamental
theorem of linear algebra, since a direction in `N(D)` not orthogonal to `d` is
a ray along which `V` is affine and unbounded. -/
theorem range_of_bddBelow {D : Matrix n n ℝ} {d : n → ℝ} (hD : Dᵀ = D)
    {C : ℝ} (hbdd : ∀ u, C ≤ Vq D d u) : ∃ z, D *ᵥ z = d := by
  have horth : ∀ p, D *ᵥ p = 0 → p ⬝ᵥ d = 0 := by
    intro p hp
    by_contra hne
    have hval : ∀ α : ℝ, Vq D d (α • p) = α * (p ⬝ᵥ d) := by
      intro α
      simp [Vq, mulVec_smul, hp, smul_dotProduct, smul_eq_mul]
    have hb := hbdd (((C - 1) / (p ⬝ᵥ d)) • p)
    rw [hval, div_mul_cancel₀ _ hne] at hb
    linarith
  obtain ⟨γ, hγ⟩ := exists_transpose_mulVec D d horth
  exact ⟨γ, by rw [← hD]; exact hγ⟩

variable (M11 : Matrix n n ℝ) (M12 : Matrix n m ℝ) (M22 : Matrix m m ℝ)

/-- The partitioned quadratic form, as `2V` of the inner problem plus the tail.
This is the note's (eq:psdexpand). -/
lemma fromBlocks_quadForm (x : n → ℝ) (y : m → ℝ) :
    Sum.elim x y ⬝ᵥ (fromBlocks M11 M12 M12ᵀ M22) *ᵥ Sum.elim x y
      = 2 * Vq M11 (M12 *ᵥ y) x + y ⬝ᵥ M22 *ᵥ y := by
  rw [fromBlocks_mulVec, elim_dotProduct_elim]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Vq, dotProduct_add]
  rw [dot_transpose' M12 y x]
  rw [dotProduct_comm (M12 *ᵥ y) x]
  ring

variable {M11 M12 M22}

/-- With `R(M12) ⊆ R(M11)`, the point `x⁰ = -M11⁺M12 y` is stationary for the
inner problem, whatever pseudoinverse is used. -/
lemma inner_stationary {P : Matrix n n ℝ} (hP : IsPinv M11 P)
    (hran : ∀ y : m → ℝ, ∃ z, M11 *ᵥ z = M12 *ᵥ y) (y : m → ℝ) :
    M11 *ᵥ (-(P *ᵥ (M12 *ᵥ y))) + M12 *ᵥ y = 0 := by
  obtain ⟨z, hz⟩ := hran y
  have key : M11 *ᵥ (P *ᵥ (M12 *ᵥ y)) = M12 *ᵥ y := by
    rw [← hz, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hP.left]
  rw [mulVec_neg, key]
  abel

/-- The value of the inner problem at that point is the Schur complement form,
the note's (eq:schurpsd). -/
lemma inner_value {P : Matrix n n ℝ} (hP : IsPinv M11 P)
    (hran : ∀ y : m → ℝ, ∃ z, M11 *ᵥ z = M12 *ᵥ y) (y : m → ℝ) :
    Sum.elim (-(P *ᵥ (M12 *ᵥ y))) y ⬝ᵥ (fromBlocks M11 M12 M12ᵀ M22)
        *ᵥ Sum.elim (-(P *ᵥ (M12 *ᵥ y))) y
      = y ⬝ᵥ (M22 - M12ᵀ * P * M12) *ᵥ y := by
  rw [fromBlocks_quadForm, quadmin_value (inner_stationary hP hran y)]
  have h1 : y ⬝ᵥ (M12ᵀ * P * M12) *ᵥ y = (M12 *ᵥ y) ⬝ᵥ (P *ᵥ (M12 *ᵥ y)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dot_transpose']
  rw [Matrix.sub_mulVec, dotProduct_sub, h1, neg_dotProduct, dotProduct_comm]
  ring

/-- **Proposition 6.**  `M ≥ 0` iff `M₁₁ ≥ 0`, `R(M₁₂) ⊆ R(M₁₁)`, and the Schur
complement `M₂₂ - M₁₂'M₁₁⁺M₁₂ ≥ 0`. -/
theorem psd_fromBlocks_iff (h11 : M11ᵀ = M11) (h22 : M22ᵀ = M22)
    {P : Matrix n n ℝ} (hP : IsPinv M11 P) :
    (fromBlocks M11 M12 M12ᵀ M22).PosSemidef
      ↔ (M11.PosSemidef ∧ (∀ y : m → ℝ, ∃ z, M11 *ᵥ z = M12 *ᵥ y)
          ∧ (M22 - M12ᵀ * P * M12).PosSemidef) := by
  have hPs : Pᵀ = P := hP.symm_of_symm h11
  have hherm : (fromBlocks M11 M12 M12ᵀ M22).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, fromBlocks_transpose, h11, h22,
      Matrix.transpose_transpose]
  have hSherm : (M22 - M12ᵀ * P * M12).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_sub, h22,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hPs,
      Matrix.mul_assoc]
  -- the quadratic form, in Sum.elim coordinates
  have hform : ∀ v : n ⊕ m → ℝ, v ⬝ᵥ (fromBlocks M11 M12 M12ᵀ M22) *ᵥ v
      = 2 * Vq M11 (M12 *ᵥ (v ∘ Sum.inr)) (v ∘ Sum.inl)
        + (v ∘ Sum.inr) ⬝ᵥ M22 *ᵥ (v ∘ Sum.inr) := by
    intro v
    have hv : v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := by
      funext i; cases i <;> rfl
    conv_lhs => rw [hv]
    exact fromBlocks_quadForm M11 M12 M22 _ _
  constructor
  · intro h
    have hQ : ∀ x y, 0 ≤ 2 * Vq M11 (M12 *ᵥ y) x + y ⬝ᵥ M22 *ᵥ y := by
      intro x y
      have := h.dotProduct_mulVec_nonneg (Sum.elim x y)
      simp only [star_trivial] at this
      rwa [fromBlocks_quadForm] at this
    refine ⟨?_, ?_, ?_⟩
    · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
        (Matrix.isHermitian_iff_isSymm.mpr h11) fun x => ?_
      have := hQ x 0
      simp only [Vq, mulVec_zero, dotProduct_zero, zero_dotProduct, add_zero] at this
      simp only [star_trivial]
      linarith
    · intro y
      refine range_of_bddBelow h11 (C := -(1/2) * (y ⬝ᵥ M22 *ᵥ y)) fun u => ?_
      have := hQ u y
      linarith
    · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hSherm fun y => ?_
      simp only [star_trivial]
      have hran : ∀ y : m → ℝ, ∃ z, M11 *ᵥ z = M12 *ᵥ y := by
        intro y
        refine range_of_bddBelow h11 (C := -(1/2) * (y ⬝ᵥ M22 *ᵥ y)) fun u => ?_
        have := hQ u y
        linarith
      rw [← inner_value (M22 := M22) hP hran y]
      have := h.dotProduct_mulVec_nonneg (Sum.elim (-(P *ᵥ (M12 *ᵥ y))) y)
      simpa only [star_trivial] using this
  · rintro ⟨h11psd, hran, hS⟩
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun v => ?_
    simp only [star_trivial]
    set x := v ∘ Sum.inl
    set y := v ∘ Sum.inr
    rw [hform v]
    -- the stationary point minimizes the inner problem
    have hmin := (quadmin_argmin h11 h11psd (d := M12 *ᵥ y) (-(P *ᵥ (M12 *ᵥ y)))).mpr
      (inner_stationary hP hran y)
    have hval := inner_value (M22 := M22) hP hran y
    rw [fromBlocks_quadForm] at hval
    have hSy : 0 ≤ y ⬝ᵥ (M22 - M12ᵀ * P * M12) *ᵥ y := by
      simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg y
    have := hmin x
    linarith [hval ▸ hSy]

/-! ### Bounded below is the condition the note's proof actually needs

`prop:psd` argues "Since `M₁₁ ≥ 0`, `V(x,y)` is a differentiable, convex
function of `x` for any `y`.  Therefore `min_x V(x,y)` has a solution for every
`y`."  Convexity and differentiability do not give a minimizer -- `exp` is a
counterexample.  What holds here is that `V(·,y)` is *bounded below*, since the
full form is nonnegative, and a convex **quadratic** bounded below does attain
its minimum.  That is the content below, which would fit naturally in
`prop:min` as a third equivalent condition.
-/

/-- A scalar quadratic bounded below has nonnegative leading coefficient. -/
lemma nonneg_of_quad_bddBelow {q g C : ℝ} (h : ∀ α : ℝ, C ≤ (1/2) * q * α ^ 2 + g * α) :
    0 ≤ q := by
  by_contra hq
  push_neg at hq
  have htq : 0 < -q := by linarith
  set t : ℝ := max 1 ((2 * (|g| + |C| + 1)) / (-q)) with ht
  have ht1 : (1:ℝ) ≤ t := le_max_left _ _
  have ht2 : (2 * (|g| + |C| + 1)) / (-q) ≤ t := le_max_right _ _
  rw [div_le_iff₀ htq] at ht2
  nlinarith [h t, ht1, ht2, le_abs_self g, neg_abs_le C, abs_nonneg C, abs_nonneg g]

/-- **A convex quadratic is bounded below iff it attains its minimum.**  This is
the missing step in the note's proof of `prop:psd`, and is a candidate third
clause for `prop:min` part 1. -/
theorem quadmin_bddBelow_iff {D : Matrix n n ℝ} {d : n → ℝ} (hD : Dᵀ = D) :
    (∃ C, ∀ u, C ≤ Vq D d u) ↔ (D.PosSemidef ∧ ∃ z, D *ᵥ z = d) := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨?_, range_of_bddBelow hD hC⟩
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_of_transpose hD)
      fun x => ?_
    simp only [star_trivial]
    have hray : ∀ α : ℝ, Vq D d (α • x)
        = (1/2) * (x ⬝ᵥ D *ᵥ x) * α ^ 2 + (x ⬝ᵥ d) * α := by
      intro α
      simp only [Vq, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring
    exact nonneg_of_quad_bddBelow (g := x ⬝ᵥ d) (C := C) fun α => by
      have := hC (α • x); rwa [hray] at this
  · intro h
    obtain ⟨u0, hu0⟩ := (quadmin_iff hD).mpr h
    exact ⟨Vq D d u0, hu0⟩

/-! ### The optimal value in pseudoinverse form

Every value formula in the note -- `V⁰ = -½d'D⁺d` for prop:min, `-½c'M⁺c` for
prop:mina and prop:minb, `-½d'M⁺(λ)d + λ/2` for the parametrized results -- is
`quadmin_value` applied to the relevant matrix, followed by the identity below.
Only symmetry, `d ∈ R(D)`, and the Penrose conditions are needed. -/

/-- `R(S) ⊥ N(S)` for symmetric `S`. -/
lemma range_dot_null {S : Matrix n n ℝ} (hS : Sᵀ = S) {x q : n → ℝ}
    (hx : ∃ z, S *ᵥ z = x) (hq : S *ᵥ q = 0) : x ⬝ᵥ q = 0 := by
  obtain ⟨z, rfl⟩ := hx
  rw [← dot_transpose' S z q, hS, hq, dotProduct_zero]

/-- **The value formula.**  At a stationary point, `V⁰ = -½ d'D⁺d` for any
pseudoinverse `D⁺`.  This turns the pseudoinverse-free `V⁰ = ½u⁰'d` proved
earlier into the form the note states. -/
theorem quadmin_value_pinv {D : Matrix n n ℝ} (hD : Dᵀ = D) {P : Matrix n n ℝ}
    (hP : IsPinv D P) {d u0 : n → ℝ} (hd : ∃ z, D *ᵥ z = d)
    (hstat : D *ᵥ u0 + d = 0) :
    Vq D d u0 = -(1/2) * (d ⬝ᵥ (P *ᵥ d)) := by
  obtain ⟨z, hz⟩ := hd
  have hDP : D *ᵥ (P *ᵥ d) = d := by
    rw [← hz, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hP.left]
  have hDu : D *ᵥ u0 = -d := add_eq_zero_iff_eq_neg.mp hstat
  -- `u0 + D⁺d` lies in `N(D)`
  have hq : D *ᵥ (u0 + P *ᵥ d) = 0 := by
    rw [mulVec_add, hDP, hDu]; abel
  have hqd : d ⬝ᵥ (u0 + P *ᵥ d) = 0 := range_dot_null hD ⟨z, hz⟩ hq
  rw [dotProduct_add] at hqd
  have hu0d : u0 ⬝ᵥ d = -(d ⬝ᵥ (P *ᵥ d)) := by
    rw [dotProduct_comm u0 d]; linarith
  rw [quadmin_value hstat, hu0d]
  ring

/-- **prop:linalg part 2.**  For `b ∈ R(A)` the solutions of `Ax = b` are
exactly `A⁺b + N(A)`. -/
theorem linalg_solution_set {k : Type*} [Fintype k] [DecidableEq k]
    {A : Matrix n k ℝ} {P : Matrix k n ℝ} (hP : IsPinv A P)
    {b : n → ℝ} (hb : ∃ z, A *ᵥ z = b) (x : k → ℝ) :
    A *ᵥ x = b ↔ ∃ q, A *ᵥ q = 0 ∧ x = P *ᵥ b + q := by
  obtain ⟨z, hz⟩ := hb
  have hAP : A *ᵥ (P *ᵥ b) = b := by
    rw [← hz, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hP.left]
  constructor
  · intro hx
    refine ⟨x - P *ᵥ b, ?_, by abel⟩
    rw [mulVec_sub, hx, hAP, sub_self]
  · rintro ⟨q, hq, rfl⟩
    rw [mulVec_add, hAP, hq, add_zero]

/-! ### Ranges of like-signed semidefinite sums

This is what justifies the extended-value convention of (eq:Llam): for `λ` with
`d ∉ R(M(λ))` the inner maximum fails for *every* `u`, so the value really is
`+∞` rather than an unattained finite infimum.  The step rests on
`R(A+B) = R(A) + R(B)` for semidefinite `A`, `B` of the same sign, which the
note does not state. -/

/-- For positive semidefinite `A`, the quadratic form vanishing forces `Ax = 0`. -/
theorem psd_mulVec_eq_zero {A : Matrix n n ℝ} (hA : A.PosSemidef) {x : n → ℝ}
    (hx : x ⬝ᵥ A *ᵥ x = 0) : A *ᵥ x = 0 := by
  have hsym : Aᵀ = A := Matrix.isHermitian_iff_isSymm.mp hA.1
  by_contra hne
  set y : n → ℝ := A *ᵥ x with hy
  have hnn : (0:ℝ) ≤ y ⬝ᵥ y := by
    rw [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hg : 0 < y ⬝ᵥ (A *ᵥ x) := by
    rw [← hy]
    exact lt_of_le_of_ne hnn fun h => hne (dotProduct_self_eq_zero.mp h.symm)
  have hq : 0 ≤ y ⬝ᵥ A *ᵥ y := by
    simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg y
  have hray : ∀ t : ℝ, 0 ≤ 2 * t * (y ⬝ᵥ (A *ᵥ x)) + t ^ 2 * (y ⬝ᵥ A *ᵥ y) := by
    intro t
    have h := hA.dotProduct_mulVec_nonneg (x + t • y)
    simp only [star_trivial, mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      smul_dotProduct, dotProduct_smul, smul_eq_mul] at h
    have hxy : x ⬝ᵥ A *ᵥ y = y ⬝ᵥ A *ᵥ x := (isHermitian_of_transpose hsym).dotProduct_mulVec_comm x y
    rw [hx, hxy] at h
    ring_nf at h ⊢
    linarith
  obtain ⟨α, hα⟩ := exists_neg_step (q := 2 * (y ⬝ᵥ A *ᵥ y))
    (g := 2 * (y ⬝ᵥ (A *ᵥ x))) (by linarith) (ne_of_gt (by linarith))
  have hr := hray α
  ring_nf at hr hα
  linarith

/-- Anything in `R(S) + R(T)` lies in `R(S+T)`, for negative semidefinite
symmetric `S`, `T`.  This is the direction the argument needs. -/
theorem mem_range_add_of_nsd {S T : Matrix n n ℝ} (hS : (-S).PosSemidef) (hT : (-T).PosSemidef)
    (hSsym : Sᵀ = S) (hTsym : Tᵀ = T) {v : n → ℝ}
    (hv : ∃ a b, S *ᵥ a + T *ᵥ b = v) : ∃ c, (S + T) *ᵥ c = v := by
  obtain ⟨a, b, hab⟩ := hv
  have hsum : (S + T)ᵀ = S + T := by rw [Matrix.transpose_add, hSsym, hTsym]
  have horth : ∀ p, (S + T) *ᵥ p = 0 → p ⬝ᵥ v = 0 := by
    intro p hp
    have hz : p ⬝ᵥ S *ᵥ p + p ⬝ᵥ T *ᵥ p = 0 := by
      rw [← dotProduct_add, ← Matrix.add_mulVec, hp, dotProduct_zero]
    have hSp : 0 ≤ p ⬝ᵥ (-S) *ᵥ p := by
      simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg p
    have hTp : 0 ≤ p ⬝ᵥ (-T) *ᵥ p := by
      simpa only [star_trivial] using hT.dotProduct_mulVec_nonneg p
    simp only [neg_mulVec, dotProduct_neg] at hSp hTp
    have hS0 : p ⬝ᵥ (-S) *ᵥ p = 0 := by
      simp only [neg_mulVec, dotProduct_neg]; linarith
    have hT0 : p ⬝ᵥ (-T) *ᵥ p = 0 := by
      simp only [neg_mulVec, dotProduct_neg]; linarith
    have hSz : S *ᵥ p = 0 := by
      have := psd_mulVec_eq_zero hS hS0
      rw [neg_mulVec, neg_eq_zero] at this; exact this
    have hTz : T *ᵥ p = 0 := by
      have := psd_mulVec_eq_zero hT hT0
      rw [neg_mulVec, neg_eq_zero] at this; exact this
    rw [← hab, dotProduct_add, (isHermitian_of_transpose hSsym).dotProduct_mulVec_comm p a, (isHermitian_of_transpose hTsym).dotProduct_mulVec_comm p b, hSz, hTz]
    simp
  obtain ⟨γ, hγ⟩ := exists_transpose_mulVec (S + T) v horth
  exact ⟨γ, by rw [← hsum]; exact hγ⟩

end Matrix
