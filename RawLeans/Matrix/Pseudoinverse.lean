/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/
import RawLeans.Matrix.Spectral
import RawLeans.Matrix.QuadForm

/-!
# The Moore–Penrose pseudoinverse of a real matrix

* `Matrix.IsPinv A X`: `X` satisfies the four Penrose conditions for `A`.
  They determine `X` (`IsPinv.unique`), with no existence assumption.
* `Matrix.pinv A`: the pseudoinverse of an arbitrary real matrix,
  `A⁺ = (AᵀA)⁺Aᵀ`, and `isPinv_pinv`. The Gram matrix `AᵀA` is symmetric, so
  its pseudoinverse is `symmPinv`, and `N(AᵀA) = N(A)` gives the Penrose
  conditions for `A`.
* `Matrix.symmPinv hP`: the pseudoinverse of a real symmetric `P`
  in closed form, `U diag(λ⁻¹) Uᵀ` in the eigenbasis of `P`, where the
  junk value `(0 : ℝ)⁻¹ = 0` makes the formula uniform. It satisfies the
  Penrose conditions (`isPinv_symmPinv`), so `symmPinv hP = pinv P`
  (`symmPinv_eq_pinv`). The kernel/range identities for symmetric positive
  semidefinite matrices are stated in terms of it.
* The Penrose conditions hold blockwise, so the pseudoinverse of
  `diag(A₁, A₂)` is `diag(A₁†, A₂†)` (`IsPinv.fromBlocks_zero`,
  `symmPinv_fromBlocks_zero`, and `symmPinv_fromBlocks_zero_of_posDef` with a
  positive definite second block).
* On the range the pseudoinverse energy is invariant under a congruence with a
  left inverse: `(Mu)'(MPM')†(Mu) = u'P†u` for `u ∈ ℛ(P)`
  (`quadForm_symmPinv_congr_of_mem_range`).
-/

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The four Penrose conditions: `X` is a Moore–Penrose pseudoinverse of `A`. -/
structure IsPinv (A : Matrix m n ℝ) (X : Matrix n m ℝ) : Prop where
  /-- `AXA = A`. -/
  left : A * X * A = A
  /-- `XAX = X`. -/
  right : X * A * X = X
  /-- `AX` is symmetric. -/
  ax_symm : (A * X)ᵀ = A * X
  /-- `XA` is symmetric. -/
  xa_symm : (X * A)ᵀ = X * A

/-- The Penrose conditions are satisfiable: the identity is its own pseudoinverse. -/
example : IsPinv (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 := ⟨by simp, by simp, by simp, by simp⟩

/-- A singular instance: the coordinate projection `diag(1, 0)` is its own
pseudoinverse. -/
example : IsPinv !![(1 : ℝ), 0; 0, 0] !![1, 0; 0, 0] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp

namespace IsPinv

variable {A : Matrix m n ℝ} {X Y : Matrix n m ℝ}

/-- Any two pseudoinverses agree on `X * A`. -/
private theorem xa_eq (hX : IsPinv A X) (hY : IsPinv A Y) : X * A = Y * A := by
  calc X * A = (X * A)ᵀ := hX.xa_symm.symm
    _ = Aᵀ * Xᵀ := by rw [transpose_mul]
    _ = (A * Y * A)ᵀ * Xᵀ := by rw [hY.left]
    _ = (Y * A)ᵀ * (X * A)ᵀ := by
          simp only [transpose_mul, Matrix.mul_assoc]
    _ = (Y * A) * (X * A) := by rw [hY.xa_symm, hX.xa_symm]
    _ = Y * (A * X * A) := by simp only [Matrix.mul_assoc]
    _ = Y * A := by rw [hX.left]

/-- Any two pseudoinverses agree on `A * X`. -/
private theorem ax_eq (hX : IsPinv A X) (hY : IsPinv A Y) : A * X = A * Y := by
  calc A * X = (A * X)ᵀ := hX.ax_symm.symm
    _ = Xᵀ * Aᵀ := by rw [transpose_mul]
    _ = Xᵀ * (A * Y * A)ᵀ := by rw [hY.left]
    _ = (A * X)ᵀ * (A * Y)ᵀ := by
          simp only [transpose_mul, Matrix.mul_assoc]
    _ = (A * X) * (A * Y) := by rw [hX.ax_symm, hY.ax_symm]
    _ = A * (X * A) * Y := by simp only [Matrix.mul_assoc]
    _ = A * (Y * A) * Y := by rw [hX.xa_eq hY]
    _ = A * (Y * A * Y) := by simp only [Matrix.mul_assoc]
    _ = A * Y := by rw [hY.right]

/-- **The pseudoinverse is unique**, from the four Penrose conditions alone. -/
theorem unique (hX : IsPinv A X) (hY : IsPinv A Y) : X = Y := by
  calc X = X * A * X := hX.right.symm
    _ = X * (A * X) := by simp only [Matrix.mul_assoc]
    _ = X * (A * Y) := by rw [hX.ax_eq hY]
    _ = (X * A) * Y := by simp only [Matrix.mul_assoc]
    _ = (Y * A) * Y := by rw [hX.xa_eq hY]
    _ = Y * A * Y := rfl
    _ = Y := hY.right

/-- **Full row rank gives a right inverse**: `A * A⁺ = 1` when the column
map of `A` is surjective. -/
theorem mul_self_eq_one_of_surjective [DecidableEq m] (h : IsPinv A X)
    (hsurj : Function.Surjective A.mulVecLin) : A * X = 1 := by
  ext i j
  -- surjectivity gives a preimage y of the j-th standard basis vector
  obtain ⟨y, hy⟩ := hsurj (Pi.single j 1)
  -- AX is idempotent on the range: AX · Ay = (AXA)y = Ay
  have hAX_proj : (A * X) *ᵥ (A *ᵥ y) = A *ᵥ y := by
    rw [Matrix.mulVec_mulVec, h.left]
  change A *ᵥ y = _ at hy
  rw [hy] at hAX_proj
  have hentry := congrFun hAX_proj i
  simp only [Matrix.mulVec_single_one, Matrix.col_apply,
    Pi.single_apply] at hentry
  rw [Matrix.one_apply, hentry]

end IsPinv

/-- **The pseudoinverse of an invertible matrix is its inverse**: if `det M`
is a unit, then `M⁻¹` satisfies the four Penrose conditions. Combined with
`IsPinv.unique`, every pseudoinverse of `M` equals `M⁻¹`. -/
theorem isPinv_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (h : IsUnit M.det) : IsPinv M M⁻¹ where
  left := by rw [mul_nonsing_inv _ h, Matrix.one_mul]
  right := by rw [nonsing_inv_mul _ h, Matrix.one_mul]
  ax_symm := by rw [mul_nonsing_inv _ h, transpose_one]
  xa_symm := by rw [nonsing_inv_mul _ h, transpose_one]

/-! ### The pseudoinverse of a symmetric matrix in the eigenbasis -/

section Symmetric

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ}

/-- The Moore–Penrose pseudoinverse of a real symmetric matrix, via the
spectral theorem: invert the nonzero eigenvalues in the eigenbasis. -/
noncomputable def symmPinv (hP : P.IsHermitian) : Matrix ι ι ℝ :=
  (hP.eigenvectorUnitary : Matrix ι ι ℝ) *
    diagonal (fun i => (hP.eigenvalues i)⁻¹) *
    star (hP.eigenvectorUnitary : Matrix ι ι ℝ)

/-- `symmPinv` applies to any symmetric matrix, e.g. the identity. -/
noncomputable example : Matrix (Fin 2) (Fin 2) ℝ := symmPinv isHermitian_one

/-- The pseudoinverse of a symmetric matrix is symmetric. -/
lemma symmPinv_isHermitian (hP : P.IsHermitian) :
    (symmPinv hP).IsHermitian :=
  hP.isHermitian_conj_diagonal _

/-- `P P† = U diag(λ λ⁻¹) U*`. -/
private lemma self_mul_symmPinv_eq (hP : P.IsHermitian) :
    P * symmPinv hP =
      (hP.eigenvectorUnitary : Matrix ι ι ℝ) *
        diagonal (fun i => hP.eigenvalues i * (hP.eigenvalues i)⁻¹) *
        star (hP.eigenvectorUnitary : Matrix ι ι ℝ) := by
  conv_lhs => enter [1]; rw [hP.eq_eigenvectorUnitary_mul_diagonal_mul_star]
  exact hP.conj_diagonal_mul_conj_diagonal _ _

/-- `P† P = U diag(λ⁻¹ λ) U*`. -/
private lemma symmPinv_mul_self_eq (hP : P.IsHermitian) :
    symmPinv hP * P =
      (hP.eigenvectorUnitary : Matrix ι ι ℝ) *
        diagonal (fun i => (hP.eigenvalues i)⁻¹ * hP.eigenvalues i) *
        star (hP.eigenvectorUnitary : Matrix ι ι ℝ) := by
  conv_lhs => enter [2]; rw [hP.eq_eigenvectorUnitary_mul_diagonal_mul_star]
  exact hP.conj_diagonal_mul_conj_diagonal _ _

/-- `P` and `P†` commute (both are diagonal in the eigenbasis). -/
lemma self_mul_symmPinv_comm (hP : P.IsHermitian) :
    P * symmPinv hP = symmPinv hP * P := by
  rw [self_mul_symmPinv_eq, symmPinv_mul_self_eq]
  simp only [mul_comm]

/-- `P P† P = P`. -/
lemma self_mul_symmPinv_mul_self (hP : P.IsHermitian) :
    P * symmPinv hP * P = P := by
  rw [self_mul_symmPinv_eq]
  conv_lhs => enter [2]; rw [hP.eq_eigenvectorUnitary_mul_diagonal_mul_star]
  rw [hP.conj_diagonal_mul_conj_diagonal]
  conv_rhs => rw [hP.eq_eigenvectorUnitary_mul_diagonal_mul_star]
  congr 3
  funext i
  rcases eq_or_ne (hP.eigenvalues i) 0 with h | h
  · simp [h]
  · field_simp

/-- `P† P P† = P†`. -/
private lemma symmPinv_mul_self_mul_symmPinv (hP : P.IsHermitian) :
    symmPinv hP * P * symmPinv hP = symmPinv hP := by
  rw [symmPinv_mul_self_eq, symmPinv, hP.conj_diagonal_mul_conj_diagonal]
  congr 3
  funext i
  rcases eq_or_ne (hP.eigenvalues i) 0 with h | h
  · simp [h]
  · field_simp

/-- **`symmPinv` is the Moore–Penrose pseudoinverse**: it satisfies the four
Penrose conditions. -/
theorem isPinv_symmPinv (hP : P.IsHermitian) : IsPinv P (symmPinv hP) where
  left := self_mul_symmPinv_mul_self hP
  right := symmPinv_mul_self_mul_symmPinv hP
  ax_symm := by
    rw [self_mul_symmPinv_eq]
    exact (isHermitian_iff_isSymm.mp (hP.isHermitian_conj_diagonal _)).eq
  xa_symm := by
    rw [symmPinv_mul_self_eq]
    exact (isHermitian_iff_isSymm.mp (hP.isHermitian_conj_diagonal _)).eq

/-! ### Existence for an arbitrary real matrix: `A⁺ = (AᵀA)⁺Aᵀ`

The general case reduces to the symmetric one. The only extra ingredient is
`N(AᵀA) = N(A)`, which over `ℝ` is `‖Ax‖² = xᵀAᵀAx`.
-/

/-- Transposing a pseudoinverse pair gives a pseudoinverse pair. -/
theorem IsPinv.transpose {A : Matrix m n ℝ} {X : Matrix n m ℝ} (h : IsPinv A X) :
    IsPinv Aᵀ Xᵀ where
  left := by
    have hl := h.left; rw [Matrix.mul_assoc] at hl
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, hl]
  right := by
    have hr := h.right; rw [Matrix.mul_assoc] at hr
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, hr]
  ax_symm := by
    simp only [← Matrix.transpose_mul, Matrix.transpose_transpose]
    exact h.xa_symm.symm
  xa_symm := by
    simp only [← Matrix.transpose_mul, Matrix.transpose_transpose]
    exact h.ax_symm.symm

/-- The pseudoinverse of a symmetric matrix is symmetric. -/
theorem IsPinv.symm_of_symm {G P : Matrix n n ℝ} (hG : Gᵀ = G) (hP : IsPinv G P) :
    Pᵀ = P := by
  have h1 : IsPinv G Pᵀ := by rw [← hG]; exact hP.transpose
  exact h1.unique hP

/-- `N(AᵀA) = N(A)` over `ℝ`: `xᵀAᵀAx = ‖Ax‖²`. -/
theorem mulVec_eq_zero_of_gram (A : Matrix m n ℝ) {x : n → ℝ} (h : (Aᵀ * A) *ᵥ x = 0) :
    A *ᵥ x = 0 := by
  have h2 : Aᵀ *ᵥ (A *ᵥ x) = 0 := by rw [Matrix.mulVec_mulVec]; exact h
  have key : x ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ x)) = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
    rw [dotProduct_mulVec, vecMul_transpose]
  rw [h2, dotProduct_zero] at key
  exact dotProduct_self_eq_zero.mp key.symm

/-- `A(AᵀA)⁺(AᵀA) = A`: `(AᵀA)⁺(AᵀA)x − x` lies in `N(AᵀA) = N(A)`. -/
theorem mul_pinv_gram (A : Matrix m n ℝ) {P : Matrix n n ℝ} (hP : IsPinv (Aᵀ * A) P) :
    A * (P * (Aᵀ * A)) = A := by
  classical
  have hcol : ∀ x : n → ℝ, (A * (P * (Aᵀ * A))) *ᵥ x = A *ᵥ x := by
    intro x
    have hker : (Aᵀ * A) *ᵥ ((P * (Aᵀ * A)) *ᵥ x - x) = 0 := by
      rw [mulVec_sub, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hP.left, sub_self]
    have hz := mulVec_eq_zero_of_gram A hker
    rw [mulVec_sub, sub_eq_zero] at hz
    rw [← Matrix.mulVec_mulVec]
    exact hz
  ext i j
  have hj := congrFun (hcol (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one] using hj

omit [Fintype n] in
/-- The Gram matrix `AᵀA` of a real matrix is symmetric. -/
lemma isHermitian_transpose_mul_self (A : Matrix m n ℝ) : (Aᵀ * A).IsHermitian := by
  simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]

/-- **The Moore–Penrose pseudoinverse of a real matrix**, `A⁺ = (AᵀA)⁺Aᵀ`, with
`(AᵀA)⁺` the eigenbasis pseudoinverse `symmPinv` of the symmetric Gram matrix. -/
noncomputable def pinv [DecidableEq n] (A : Matrix m n ℝ) : Matrix n m ℝ :=
  symmPinv (isHermitian_transpose_mul_self A) * Aᵀ

/-- **Existence**: `pinv A` satisfies the four Penrose conditions. With
`P = (AᵀA)⁺`: `A(PAᵀ)A = A` because `A P AᵀA = A` (`mul_pinv_gram`),
`(PAᵀ)A(PAᵀ) = (P AᵀA P)Aᵀ = PAᵀ`, `A(PAᵀ)` is symmetric because `P` is, and
`(PAᵀ)A = P(AᵀA)` is symmetric by the Penrose conditions for `P`. -/
theorem isPinv_pinv [DecidableEq n] (A : Matrix m n ℝ) : IsPinv A (pinv A) := by
  set P := symmPinv (isHermitian_transpose_mul_self A)
  have hP : IsPinv (Aᵀ * A) P := isPinv_symmPinv _
  have hPsymm : Pᵀ = P := hP.symm_of_symm (by simp)
  change IsPinv A (P * Aᵀ)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Matrix.mul_assoc]
    exact mul_pinv_gram A hP
  · calc P * Aᵀ * A * (P * Aᵀ) = (P * (Aᵀ * A) * P) * Aᵀ := by simp only [Matrix.mul_assoc]
      _ = P * Aᵀ := by rw [hP.right]
  · simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hPsymm, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc]
    exact hP.xa_symm

/-- Every real matrix has a Moore–Penrose pseudoinverse. -/
theorem exists_isPinv (A : Matrix m n ℝ) : ∃ X, IsPinv A X := by
  classical
  exact ⟨pinv A, isPinv_pinv A⟩

/-- The spectral pseudoinverse of a symmetric matrix is its Moore–Penrose
pseudoinverse. -/
theorem symmPinv_eq_pinv (hP : P.IsHermitian) : symmPinv hP = Matrix.pinv P :=
  (isPinv_symmPinv hP).unique (isPinv_pinv P)

/-- The pseudoinverse of a positive semidefinite matrix is positive
semidefinite. -/
lemma PosSemidef.symmPinv (hP : P.PosSemidef) :
    (Matrix.symmPinv hP.1).PosSemidef := by
  have hdiag : (diagonal (fun i => (hP.1.eigenvalues i)⁻¹)).PosSemidef :=
    posSemidef_diagonal_iff.mpr fun i => inv_nonneg.mpr (hP.eigenvalues_nonneg i)
  unfold Matrix.symmPinv
  rw [star_eq_conjTranspose]
  exact hdiag.mul_mul_conjTranspose_same _

omit [DecidableEq ι] in
/-- **Range as kernel annihilator**: for symmetric `P`, a vector lies in
the range of `P` iff it is orthogonal to the kernel of `P`. -/
lemma IsHermitian.mem_range_iff_forall_ker {P : Matrix ι ι ℝ}
    (hP : P.IsHermitian) (v : ι → ℝ) :
    (∃ z, v = P *ᵥ z) ↔ ∀ u, P *ᵥ u = 0 → u ⬝ᵥ v = 0 := by
  classical
  have hPt : Pᵀ = P := (isHermitian_iff_isSymm.mp hP).eq
  constructor
  · rintro ⟨z, rfl⟩ u hu
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hPt, hu,
      zero_dotProduct]
  · -- reverse: orthogonality to ker P implies v ∈ range P
    intro horth
    refine ⟨symmPinv hP *ᵥ v, ?_⟩
    -- w is the residual v − P P† v; show w = 0
    set w := v - P *ᵥ (symmPinv hP *ᵥ v) with hw_def
    have hPPinv : P * (P * symmPinv hP) = P := by
      rw [self_mul_symmPinv_comm hP, ← Matrix.mul_assoc,
        self_mul_symmPinv_mul_self hP]
    have hw_ker : P *ᵥ w = 0 := by
      rw [hw_def, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec]
      rw [show P * P * symmPinv hP = P from by
        rw [Matrix.mul_assoc]; exact hPPinv]
      simp
    have hw_orth_v : w ⬝ᵥ v = 0 := horth w hw_ker
    have hw_orth_img : w ⬝ᵥ (P *ᵥ (symmPinv hP *ᵥ v)) = 0 := by
      rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hPt, hw_ker,
        zero_dotProduct]
    have hw_self_zero : w ⬝ᵥ w = 0 := by
      have hw_dot_split : w ⬝ᵥ v
          = w ⬝ᵥ w + w ⬝ᵥ (P *ᵥ (symmPinv hP *ᵥ v)) := by
        rw [← dotProduct_add]
        congr 1
        rw [hw_def]
        module
      rw [hw_orth_v, hw_orth_img] at hw_dot_split
      linarith
    have hw_zero : w = 0 := dotProduct_self_eq_zero.mp hw_self_zero
    have hv_eq : v = P *ᵥ (symmPinv hP *ᵥ v) + w := by
      rw [hw_def]
      module
    rw [hw_zero, add_zero] at hv_eq
    exact hv_eq

/-- For `P > 0` the symmetric pseudoinverse is the inverse. -/
lemma symmPinv_eq_inv {P : Matrix ι ι ℝ} (hP : P.PosDef) :
    symmPinv hP.1 = P⁻¹ := by
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
  have hPPinvP := self_mul_symmPinv_mul_self hP.1
  calc symmPinv hP.1 = (P⁻¹ * P) * symmPinv hP.1 * (P * P⁻¹) := by
        rw [Matrix.nonsing_inv_mul P hdet, Matrix.mul_nonsing_inv P hdet,
          Matrix.one_mul, Matrix.mul_one]
    _ = P⁻¹ * (P * symmPinv hP.1 * P) * P⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = P⁻¹ * P * P⁻¹ := by rw [hPPinvP]
    _ = P⁻¹ := by rw [Matrix.nonsing_inv_mul P hdet, Matrix.one_mul]

/-- For a positive definite matrix the symmetric pseudoinverse is a left
inverse. -/
lemma PosDef.symmPinv_mul_self {P : Matrix ι ι ℝ} (hP : P.PosDef) :
    symmPinv hP.1 * P = 1 := by
  rw [symmPinv_eq_inv hP]
  exact Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit)

/-- The energy of an image point: `(Wz)'W†(Wz) = z'Wz`. -/
theorem quadForm_symmPinv_image {W : Matrix ι ι ℝ}
    (hW : W.IsHermitian) (z : ι → ℝ) :
    quadForm (symmPinv hW) (W *ᵥ z) = quadForm W z := by
  rw [quadForm_mulVec, (isHermitian_iff_isSymm.mp hW).eq,
    self_mul_symmPinv_mul_self hW]

end Symmetric

end Matrix

namespace Matrix

variable {m₁ m₂ n₁ n₂ : Type*} [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]

/-- The Penrose conditions hold blockwise: if `X₁ = A₁†` and `X₂ = A₂†`, then
`diag(X₁, X₂) = diag(A₁, A₂)†`. -/
theorem IsPinv.fromBlocks_zero {A₁ : Matrix m₁ n₁ ℝ} {A₂ : Matrix m₂ n₂ ℝ}
    {X₁ : Matrix n₁ m₁ ℝ} {X₂ : Matrix n₂ m₂ ℝ} (h₁ : IsPinv A₁ X₁) (h₂ : IsPinv A₂ X₂) :
    IsPinv (fromBlocks A₁ 0 0 A₂) (fromBlocks X₁ 0 0 X₂) where
  left := by simp [fromBlocks_multiply, h₁.left, h₂.left]
  right := by simp [fromBlocks_multiply, h₁.right, h₂.right]
  ax_symm := by simp [fromBlocks_multiply, fromBlocks_transpose, h₁.ax_symm, h₂.ax_symm]
  xa_symm := by simp [fromBlocks_multiply, fromBlocks_transpose, h₁.xa_symm, h₂.xa_symm]

/-- A block-diagonal instance: `diag(1, diag(1,0))` has pseudoinverse
`diag(1, diag(1,0))`. -/
example : IsPinv (fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 !![(1 : ℝ), 0; 0, 0])
    (fromBlocks 1 0 0 !![1, 0; 0, 0]) :=
  IsPinv.fromBlocks_zero ⟨by simp, by simp, by simp, by simp⟩
    (by refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp)

variable [DecidableEq n₁] [DecidableEq n₂] {P₁ : Matrix n₁ n₁ ℝ} {P₂ : Matrix n₂ n₂ ℝ}

/-- **The pseudoinverse of a block-diagonal symmetric matrix is
block-diagonal**: `diag(P₁, P₂)† = diag(P₁†, P₂†)`. -/
theorem symmPinv_fromBlocks_zero (hP : (fromBlocks P₁ 0 0 P₂).IsHermitian)
    (h₁ : P₁.IsHermitian) (h₂ : P₂.IsHermitian) :
    symmPinv hP = fromBlocks (symmPinv h₁) 0 0 (symmPinv h₂) :=
  (isPinv_symmPinv hP).unique ((isPinv_symmPinv h₁).fromBlocks_zero (isPinv_symmPinv h₂))

/-- With a positive definite second block the second entry is the inverse:
`diag(P₁, P₂)† = diag(P₁†, P₂⁻¹)`. -/
theorem symmPinv_fromBlocks_zero_of_posDef (hP : (fromBlocks P₁ 0 0 P₂).IsHermitian)
    (h₁ : P₁.IsHermitian) (h₂ : P₂.PosDef) :
    symmPinv hP = fromBlocks (symmPinv h₁) 0 0 P₂⁻¹ := by
  rw [symmPinv_fromBlocks_zero hP h₁ h₂.1, symmPinv_eq_inv h₂]

/-- The identity blocks satisfy the hypotheses: `diag(1, 1)† = diag(1†, 1⁻¹)`. -/
example :
    symmPinv (show (fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 1).IsHermitian by
        rw [fromBlocks_one]; exact isHermitian_one)
      = fromBlocks (symmPinv isHermitian_one) 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ :=
  symmPinv_fromBlocks_zero_of_posDef _ isHermitian_one PosDef.one

section Congruence

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **The energy on the range is invariant under a congruence.** If `M` has a
left inverse `N` (`N M = 1`) and `u ∈ ℛ(P)`, then
`(Mu)'(MPM')†(Mu) = u'P†u`: both sides are `z'Pz` for `u = Pz`. The matrix
`Q = MPM'` is passed with its own symmetry proof. -/
theorem quadForm_symmPinv_congr_of_mem_range {P : Matrix κ κ ℝ} (hP : P.IsHermitian)
    {M : Matrix ι κ ℝ} {N : Matrix κ ι ℝ} (hNM : N * M = 1)
    {Q : Matrix ι ι ℝ} (hQ : Q.IsHermitian) (hQ_eq : Q = M * P * Mᵀ)
    {u : κ → ℝ} (hu : ∃ z, u = P *ᵥ z) :
    quadForm (symmPinv hQ) (M *ᵥ u) = quadForm (symmPinv hP) u := by
  obtain ⟨z, rfl⟩ := hu
  subst hQ_eq
  have hMN : Mᵀ * Nᵀ = 1 := by rw [← transpose_mul, hNM, transpose_one]
  -- `Mu = (MPM')(N'z)`, an image point of `MPM'`
  have himage : M *ᵥ (P *ᵥ z) = (M * P * Mᵀ) *ᵥ (Nᵀ *ᵥ z) := by
    rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc (M * P), hMN, Matrix.mul_one]
  rw [himage, quadForm_symmPinv_image, quadForm_symmPinv_image, quadForm_mulVec,
    transpose_transpose]
  congr 1
  calc N * (M * P * Mᵀ) * Nᵀ = (N * M) * P * (Mᵀ * Nᵀ) := by simp only [Matrix.mul_assoc]
    _ = P := by rw [hNM, hMN, Matrix.one_mul, Matrix.mul_one]

/-- The invariance at the identity congruence: `u'P†u = u'P†u` for `u ∈ ℛ(P)`. -/
example (u : Fin 1 → ℝ) :
    quadForm (symmPinv (isHermitian_one : (1 : Matrix (Fin 1) (Fin 1) ℝ).IsHermitian))
        ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ u)
      = quadForm (symmPinv isHermitian_one) u :=
  quadForm_symmPinv_congr_of_mem_range isHermitian_one (Matrix.one_mul 1) isHermitian_one
    (by simp) ⟨u, by simp⟩

end Congruence

end Matrix
