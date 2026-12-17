/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/
import RawLeans.Matrix.Pseudoinverse
import RawLeans.Matrix.QuadFormBounds
/-!
# The support/kernel split of the eigenbasis

For a real symmetric matrix `P`, the orthonormal eigenbasis `U = [U₁ U₂]`
splits into the support columns `U₁ = hP.suppEigenvectors` (nonzero
eigenvalues) and the kernel columns `U₂ = hP.kerEigenvectors` (zero
eigenvalues). With `Σ̃ = hP.suppEigenvalueMatrix` the diagonal of nonzero
eigenvalues, this file proves `U₁ᵀU₁ = 1`, `U₂ᵀU₂ = 1`, `U₁ᵀU₂ = 0`,
`P = U₁ Σ̃ U₁ᵀ`, `P† = U₁ Σ̃⁻¹ U₁ᵀ`, the kernel as the span of `U₂`,
the range as `x ∈ ran(P) ↔ U₂ᵀx = 0`, and the bound of the pseudoinverse
form on the range by the smallest positive eigenvalue. The diagonal
`hP.suppEigenvalueMatrixInv` is the matrix inverse of `Σ̃`
(`suppEigenvalueMatrixInv_eq_inv`), and the kernel-column constraint `U₂ᵀx = 0`
is orthogonality to the kernel of `P`
(`kerEigenvectors_transpose_mulVec_eq_zero_iff`).
-/

namespace Matrix.IsHermitian

attribute [local instance] Classical.propDecidable

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ}

variable (hP : P.IsHermitian)

/-- Indices of nonzero eigenvalues (the support). -/
def SuppIdx : Type _ := {i : ι // hP.eigenvalues i ≠ 0}

/-- Indices of zero eigenvalues (the kernel block). -/
def KerIdx : Type _ := {i : ι // hP.eigenvalues i = 0}

/-- The support/kernel indices exist for any symmetric matrix, e.g. the identity. -/
example : Type := SuppIdx (isHermitian_one : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian)

/-- The support indices form a finite type. -/
noncomputable instance : Fintype (SuppIdx hP) := by
  unfold SuppIdx; infer_instance

/-- The kernel indices form a finite type. -/
noncomputable instance : Fintype (KerIdx hP) := by
  unfold KerIdx; infer_instance

/-- Equality of support indices is decided on the underlying index. -/
instance : DecidableEq (SuppIdx hP) := fun a b =>
  decidable_of_iff (a.1 = b.1) Subtype.ext_iff.symm

/-- Equality of kernel indices is decided on the underlying index. -/
instance : DecidableEq (KerIdx hP) := fun a b =>
  decidable_of_iff (a.1 = b.1) Subtype.ext_iff.symm

/-- The index partition as an equivalence. -/
private noncomputable def idxEquiv : SuppIdx hP ⊕ KerIdx hP ≃ ι where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun := fun i =>
    if h : hP.eigenvalues i ≠ 0 then Sum.inl ⟨i, h⟩
    else Sum.inr ⟨i, not_not.mp h⟩
  left_inv := by
    rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · change (if h : hP.eigenvalues i ≠ 0 then _ else _) = _
      simp [hi]; rfl
    · change (if h : hP.eigenvalues i ≠ 0 then _ else _) = _
      simp [hi]; rfl
  right_inv := by
    intro i
    by_cases h : hP.eigenvalues i ≠ 0
    · dsimp only; split_ifs; rfl
    · dsimp only; split_ifs; rfl

/-- Split a sum over `ι` along the support/kernel partition. -/
private lemma sum_split (f : ι → ℝ) :
    ∑ i, f i = (∑ j : SuppIdx hP, f j.1) + ∑ j : KerIdx hP, f j.1 := by
  rw [← Fintype.sum_equiv (idxEquiv hP) (fun s => f (idxEquiv hP s)) f
    (fun s => rfl)]
  rw [Fintype.sum_sum_type]
  rfl

/-- `Ufull hP` is the full orthonormal eigenvector matrix `U` of `P`
(`Matrix.IsHermitian.eigenvectorUnitary`, as a matrix). -/
local notation:max "Ufull" h:max => (Subtype.val (Matrix.IsHermitian.eigenvectorUnitary h))

/-- The support columns `U₁` of the eigenbasis. -/
noncomputable def suppEigenvectors : Matrix ι (SuppIdx hP) ℝ :=
  (Ufull hP).submatrix id Subtype.val

/-- The kernel columns `U₂` of the eigenbasis. -/
noncomputable def kerEigenvectors : Matrix ι (KerIdx hP) ℝ :=
  (Ufull hP).submatrix id Subtype.val

/-- Entries of `U₁` are entries of `U`. -/
private lemma U₁_apply (i : ι) (j : SuppIdx hP) : suppEigenvectors hP i j = Ufull hP i j.1 := rfl

/-- Entries of `U₂` are entries of `U`. -/
private lemma U₂_apply (i : ι) (j : KerIdx hP) : kerEigenvectors hP i j = Ufull hP i j.1 := rfl

/-- The reduced positive part `Σ̃` (diagonal of nonzero eigenvalues). -/
noncomputable def suppEigenvalueMatrix : Matrix (SuppIdx hP) (SuppIdx hP) ℝ :=
  diagonal (fun j => hP.eigenvalues j.1)

/-- Its inverse `Σ̃⁻¹`. -/
noncomputable def suppEigenvalueMatrixInv : Matrix (SuppIdx hP) (SuppIdx hP) ℝ :=
  diagonal (fun j => (hP.eigenvalues j.1)⁻¹)

/-- Orthonormality of the columns of `U`, entrywise: `Σₖ Uₖᵢ Uₖⱼ = δᵢⱼ`. -/
private lemma entry_orth (i j : ι) :
    ∑ k, Ufull hP k i * Ufull hP k j = if i = j then 1 else 0 := by
  have horth := congrFun (congrFun hP.eigenvectorUnitary_transpose_mul_self i) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.one_apply] at horth
  exact horth

/-- Any submatrix of the orthonormal `U` with injective column indexing
    has orthonormal columns. -/
private lemma submatrix_orth_cols {σ : Type*} [DecidableEq σ]
    {f : σ → ι} (hf : Function.Injective f) :
    ((Ufull hP).submatrix id f)ᵀ * (Ufull hP).submatrix id f = 1 := by
  ext j j'
  simp only [Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.submatrix_apply, id_eq, Matrix.one_apply]
  rw [entry_orth hP (f j) (f j')]
  by_cases h : j = j'
  · simp [h]
  · simp [h, show f j ≠ f j' from fun hc => h (hf hc)]

/-- `U₁ᵀU₁ = 1`. -/
lemma suppEigenvectors_transpose_mul_self : (suppEigenvectors hP)ᵀ * suppEigenvectors hP = 1 := by
  unfold suppEigenvectors; exact submatrix_orth_cols hP Subtype.val_injective

/-- `U₂ᵀU₂ = 1`. -/
lemma kerEigenvectors_transpose_mul_self : (kerEigenvectors hP)ᵀ * kerEigenvectors hP = 1 := by
  unfold kerEigenvectors; exact submatrix_orth_cols hP Subtype.val_injective

/-- `U₁ᵀU₂ = 0` — the two blocks are orthogonal. -/
lemma suppEigenvectors_transpose_mul_kerEigenvectors :
    (suppEigenvectors hP)ᵀ * kerEigenvectors hP = 0 := by
  ext j j'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, U₁_apply, U₂_apply,
    Matrix.zero_apply]
  rw [entry_orth hP j.1 j'.1]
  have hval_ne : j.1 ≠ j'.1 := by
    intro hc
    exact j.2 (hc ▸ j'.2)
  simp [hval_ne]

/-- Entry formula for `U · diag d · Uᵀ` over the full index. -/
private lemma full_entry (d : ι → ℝ) (i j : ι) :
    (Ufull hP * diagonal d * (Ufull hP)ᵀ) i j
      = ∑ k, d k * Ufull hP i k * Ufull hP j k := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  ring

/-- Entry formula for `U₁ · diag d · U₁ᵀ` over the support index. -/
private lemma supp_entry (d : SuppIdx hP → ℝ) (i j : ι) :
    (suppEigenvectors hP * diagonal d * (suppEigenvectors hP)ᵀ) i j
      = ∑ l : SuppIdx hP, d l * Ufull hP i l.1 * Ufull hP j l.1 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  simp only [U₁_apply]
  ring

/-- When `d` vanishes on kernel indices, the full spectral product
    `U diag(d) Uᵀ` reduces to `suppEigenvectors diag(d|supp) U₁ᵀ`. -/
private lemma full_diag_eq_supp_diag (d : ι → ℝ)
    (hker : ∀ j : KerIdx hP, d j.1 = 0) :
    Ufull hP * diagonal d * (Ufull hP)ᵀ
      = suppEigenvectors hP * diagonal (fun j : SuppIdx hP => d j.1) * (suppEigenvectors hP)ᵀ := by
  ext i j
  rw [full_entry hP d i j, supp_entry hP _ i j]
  rw [sum_split hP (fun k => d k * Ufull hP i k * Ufull hP j k)]
  -- kernel terms vanish because d = 0 on KerIdx
  have hker_zero : ∑ l : KerIdx hP, d l.1 * Ufull hP i l.1
      * Ufull hP j l.1 = 0 := by
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [hker l]; ring
  rw [hker_zero, add_zero]

/-- `P = U₁ Σ̃ U₁ᵀ`: the kernel columns drop out. -/
theorem eq_suppEigenvectors_mul_suppEigenvalueMatrix_mul_transpose :
    P = suppEigenvectors hP * suppEigenvalueMatrix hP * (suppEigenvectors hP)ᵀ := by
  conv_lhs => rw [hP.eq_eigenvectorUnitary_mul_diagonal_mul_transpose]
  exact full_diag_eq_supp_diag hP _ (fun j => j.2)

/-- `P† = U₁ Σ̃⁻¹ U₁ᵀ`. -/
theorem symmPinv_eq_suppEigenvectors_mul_suppEigenvalueMatrixInv_mul_transpose :
    symmPinv hP = suppEigenvectors hP * suppEigenvalueMatrixInv hP * (suppEigenvectors hP)ᵀ := by
  rw [symmPinv, hP.star_eigenvectorUnitary_eq_transpose]
  exact full_diag_eq_supp_diag hP _ (fun j => by rw [j.2]; exact _root_.inv_zero)

/-- For `P ≥ 0`, the inverse `Σ̃⁻¹` of the nonzero eigenvalues is positive
definite. -/
lemma _root_.Matrix.PosSemidef.posDef_suppEigenvalueMatrixInv (hpsd : P.PosSemidef) :
    (IsHermitian.suppEigenvalueMatrixInv hpsd.1).PosDef := by
  unfold IsHermitian.suppEigenvalueMatrixInv
  refine posDef_diagonal_iff.mpr fun j => ?_
  exact inv_pos.mpr
    (lt_of_le_of_ne (hpsd.eigenvalues_nonneg j.1) (Ne.symm j.2))

/-- The pseudoinverse form in support coordinates:
`quadForm P† (U₁α) = quadForm Σ̃⁻¹ α`. -/
theorem quadForm_symmPinv_suppEigenvectors_mulVec (α : SuppIdx hP → ℝ) :
    quadForm (symmPinv hP) (suppEigenvectors hP *ᵥ α)
      = quadForm (suppEigenvalueMatrixInv hP) α := by
  rw [quadForm_mulVec, symmPinv_eq_suppEigenvectors_mul_suppEigenvalueMatrixInv_mul_transpose]
  have hcancel : (suppEigenvectors hP)ᵀ
      * (suppEigenvectors hP * suppEigenvalueMatrixInv hP * (suppEigenvectors hP)ᵀ)
      * suppEigenvectors hP
      = suppEigenvalueMatrixInv hP := by
    calc (suppEigenvectors hP)ᵀ
          * (suppEigenvectors hP * suppEigenvalueMatrixInv hP * (suppEigenvectors hP)ᵀ)
          * suppEigenvectors hP
        = ((suppEigenvectors hP)ᵀ * suppEigenvectors hP) * suppEigenvalueMatrixInv hP
          * ((suppEigenvectors hP)ᵀ * suppEigenvectors hP) := by
          simp only [Matrix.mul_assoc]
      _ = suppEigenvalueMatrixInv hP := by
          rw [suppEigenvectors_transpose_mul_self, Matrix.one_mul, Matrix.mul_one]
  rw [hcancel]

/-- `U₁ᵀ(U₁ α) = α`. -/
private lemma U₁t_mulVec_U₁ (α : SuppIdx hP → ℝ) :
    (suppEigenvectors hP)ᵀ *ᵥ (suppEigenvectors hP *ᵥ α) = α := by
  rw [Matrix.mulVec_mulVec, suppEigenvectors_transpose_mul_self, Matrix.one_mulVec]

/-- `U₂ᵀ(U₁ α) = 0`. -/
private lemma U₂t_mulVec_U₁ (α : SuppIdx hP → ℝ) :
    (kerEigenvectors hP)ᵀ *ᵥ (suppEigenvectors hP *ᵥ α) = 0 := by
  rw [Matrix.mulVec_mulVec]
  have hU₂t_U₁ : (kerEigenvectors hP)ᵀ * suppEigenvectors hP = 0 := by
    have htransp := congrArg Matrix.transpose (suppEigenvectors_transpose_mul_kerEigenvectors hP)
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_zero] at htransp
  rw [hU₂t_U₁, Matrix.zero_mulVec]

/-- The support block reproduces range vectors: `U₁(U₁ᵀx) = x` for
`x ∈ ran(P)`. -/
lemma suppEigenvectors_mulVec_transpose_mulVec_of_mem_range {x : ι → ℝ}
    (hx : ∃ z, x = P *ᵥ z) :
    suppEigenvectors hP *ᵥ ((suppEigenvectors hP)ᵀ *ᵥ x) = x := by
  obtain ⟨z, rfl⟩ := hx
  have hPz_eq : P *ᵥ z
      = suppEigenvectors hP *ᵥ ((suppEigenvalueMatrix hP * (suppEigenvectors hP)ᵀ) *ᵥ z) := by
    rw [show P *ᵥ z = (suppEigenvectors hP * suppEigenvalueMatrix hP * (suppEigenvectors hP)ᵀ) *ᵥ z
      from congrFun (congrArg Matrix.mulVec
        (eq_suppEigenvectors_mul_suppEigenvalueMatrix_mul_transpose hP)) _]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hPz_eq, U₁t_mulVec_U₁]

/-- Membership in the range in `U₂` form: `x ∈ ran(P) ↔ U₂ᵀx = 0` —
for a symmetric `P`. -/
theorem mem_range_iff_kerEigenvectors_transpose_mulVec_eq_zero
    (x : ι → ℝ) :
    (∃ z, x = P *ᵥ z) ↔ (kerEigenvectors hP)ᵀ *ᵥ x = 0 := by
  constructor
  · rintro ⟨z, rfl⟩
    -- Stage 1: rewrite P as U₁ Σ̃ U₁ᵀ
    have hrewrite : (kerEigenvectors hP)ᵀ *ᵥ (P *ᵥ z) =
        (kerEigenvectors hP)ᵀ
          *ᵥ ((suppEigenvectors hP * suppEigenvalueMatrix hP * (suppEigenvectors hP)ᵀ) *ᵥ z) :=
      congrArg (fun M => (kerEigenvectors hP)ᵀ *ᵥ (M *ᵥ z))
        (eq_suppEigenvectors_mul_suppEigenvalueMatrix_mul_transpose hP)
    rw [hrewrite]
    -- Stage 2: reassociate to expose U₂ᵀ(U₁ ...)
    have hassoc : (suppEigenvectors hP * suppEigenvalueMatrix hP * (suppEigenvectors hP)ᵀ) *ᵥ z
        = suppEigenvectors hP *ᵥ (suppEigenvalueMatrix hP *ᵥ ((suppEigenvectors hP)ᵀ *ᵥ z)) := by
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hassoc, U₂t_mulVec_U₁]
  · intro hU₂t_zero
    set c : ι → ℝ := (Ufull hP)ᵀ *ᵥ x with hc
    have hx : x = Ufull hP *ᵥ c := by
      rw [hc, Matrix.mulVec_mulVec, hP.eigenvectorUnitary_mul_transpose_self,
        Matrix.one_mulVec]
    -- Stage 1: the kernel coordinates of c are zero (from U₂ᵀx = 0)
    have hker : ∀ j : KerIdx hP, c j.1 = 0 := by
      intro j
      have hentry := congrFun hU₂t_zero j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        U₂_apply, Pi.zero_apply] at hentry
      simp only [hc, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      exact hentry
    -- Witness: z = U₁(Σ̃⁻¹ c₁)
    refine ⟨suppEigenvectors hP
      *ᵥ (fun j => (hP.eigenvalues j.1)⁻¹ * c j.1), ?_⟩
    rw [show P *ᵥ (suppEigenvectors hP
        *ᵥ (fun j => (hP.eigenvalues j.1)⁻¹ * c j.1))
      = (suppEigenvectors hP * suppEigenvalueMatrix hP * (suppEigenvectors hP)ᵀ)
        *ᵥ (suppEigenvectors hP
          *ᵥ (fun j => (hP.eigenvalues j.1)⁻¹ * c j.1))
      from congrFun (congrArg Matrix.mulVec
        (eq_suppEigenvectors_mul_suppEigenvalueMatrix_mul_transpose hP)) _]
    -- Stage 2: reassociate to cancel U₁ᵀU₁
    have hassoc : (suppEigenvectors hP * suppEigenvalueMatrix hP * (suppEigenvectors hP)ᵀ)
        *ᵥ (suppEigenvectors hP *ᵥ (fun j => (hP.eigenvalues j.1)⁻¹ * c j.1))
        = suppEigenvectors hP *ᵥ (suppEigenvalueMatrix hP
          *ᵥ (fun j => (hP.eigenvalues j.1)⁻¹ * c j.1)) := by
      have hassoc_expand : (suppEigenvectors hP * suppEigenvalueMatrix hP * (suppEigenvectors hP)ᵀ)
          *ᵥ (suppEigenvectors hP
            *ᵥ (fun j => (hP.eigenvalues j.1)⁻¹ * c j.1))
          = (suppEigenvectors hP * suppEigenvalueMatrix hP)
            *ᵥ ((suppEigenvectors hP)ᵀ *ᵥ (suppEigenvectors hP
              *ᵥ (fun j => (hP.eigenvalues j.1)⁻¹ * c j.1))) := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hassoc_expand, U₁t_mulVec_U₁, Matrix.mulVec_mulVec]
    rw [hassoc]
    -- Stage 3: Σ̃ · Σ̃⁻¹ cancels (each eigenvalue times its inverse)
    have hsig_cancel : suppEigenvalueMatrix hP
        *ᵥ (fun j => (hP.eigenvalues j.1)⁻¹ * c j.1)
        = fun j => c j.1 := by
      funext j
      simp only [suppEigenvalueMatrix, mulVec_diagonal]
      rw [← mul_assoc, mul_inv_cancel₀ j.2, one_mul]
    rw [hsig_cancel, hx]
    funext i
    simp only [Matrix.mulVec, dotProduct, U₁_apply]
    rw [sum_split hP (fun k => Ufull hP i k * c k)]
    -- Stage 4: the kernel columns drop out (c_j = 0 for j ∈ KerIdx)
    have hker_zero : ∑ j : KerIdx hP, Ufull hP i j.1 * c j.1 = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [hker j]
      ring
    rw [hker_zero, add_zero]

/-- The kernel is spanned by the `U₂` columns: `Pu = 0 ↔ u = U₂w`
(any symmetric `P`). -/
theorem mulVec_eq_zero_iff_exists_kerEigenvectors (u : ι → ℝ) :
    P *ᵥ u = 0 ↔ ∃ w, u = kerEigenvectors hP *ᵥ w := by
  constructor
  · intro hPu_zero
    set c : ι → ℝ := (Ufull hP)ᵀ *ᵥ u with hc
    have hu : u = Ufull hP *ᵥ c := by
      rw [hc, Matrix.mulVec_mulVec, hP.eigenvectorUnitary_mul_transpose_self,
        Matrix.one_mulVec]
    -- Stage 1: Pu = 0 implies Λc = 0 (inject through U)
    have hLc : diagonal hP.eigenvalues *ᵥ c = 0 := by
      have hU_prod_zero : Ufull hP *ᵥ (diagonal hP.eigenvalues *ᵥ c) = 0 := by
        have hPu_expand : P *ᵥ u
            = Ufull hP *ᵥ (diagonal hP.eigenvalues *ᵥ c) := by
          -- expand `P` spectrally
          rw [hP.mulVec_eq_eigenvectorUnitary_mulVec, hP.star_eigenvectorUnitary_eq_transpose,
            ← hc]
        rw [← hPu_expand, hPu_zero]
      have hU_inject := congrArg (fun v => (Ufull hP)ᵀ *ᵥ v) hU_prod_zero
      simp only [Matrix.mulVec_mulVec, Matrix.mulVec_zero] at hU_inject
      rwa [← Matrix.mul_assoc, hP.eigenvectorUnitary_transpose_mul_self,
        Matrix.one_mul] at hU_inject
    -- Stage 2: each support coordinate is zero (λ_j ≠ 0 and λ_j · c_j = 0)
    have hsupp_zero : ∀ j : SuppIdx hP, c j.1 = 0 := by
      intro j
      have hLc_entry := congrFun hLc j.1
      rw [mulVec_diagonal] at hLc_entry
      simp only [Pi.zero_apply] at hLc_entry
      rcases mul_eq_zero.mp hLc_entry with h | h
      · exact absurd h j.2
      · exact h
    refine ⟨fun j => c j.1, ?_⟩
    rw [hu]
    funext i
    simp only [Matrix.mulVec, dotProduct, U₂_apply]
    rw [sum_split hP (fun k => Ufull hP i k * c k)]
    -- Stage 3: the support columns drop out (c_j = 0 for j ∈ SuppIdx)
    have hsupp_sum_zero : ∑ j : SuppIdx hP, Ufull hP i j.1 * c j.1 = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [hsupp_zero j]
      ring
    rw [hsupp_sum_zero, zero_add]
  · rintro ⟨w, rfl⟩
    rw [show P *ᵥ (kerEigenvectors hP *ᵥ w)
        = (suppEigenvectors hP * suppEigenvalueMatrix hP * (suppEigenvectors hP)ᵀ)
          *ᵥ (kerEigenvectors hP *ᵥ w)
      from congrFun (congrArg Matrix.mulVec
        (eq_suppEigenvectors_mul_suppEigenvalueMatrix_mul_transpose hP)) _]
    have hassoc : (suppEigenvectors hP * suppEigenvalueMatrix hP * (suppEigenvectors hP)ᵀ)
        *ᵥ (kerEigenvectors hP *ᵥ w)
        = (suppEigenvectors hP * suppEigenvalueMatrix hP)
          *ᵥ (((suppEigenvectors hP)ᵀ * kerEigenvectors hP) *ᵥ w) := by
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hassoc, suppEigenvectors_transpose_mul_kerEigenvectors, Matrix.zero_mulVec,
      Matrix.mulVec_zero]

/-! ### `λ̲(Σ̃₀)`: the smallest positive eigenvalue -/

/-- `λ̲₊(P)`: the smallest nonzero eigenvalue (junk `0` when
`P = 0`). -/
noncomputable def minPosEigenvalue : ℝ := ⨅ j : SuppIdx hP, hP.eigenvalues j.1

/-- `minPosEigenvalue` applies to any symmetric matrix, e.g. the identity. -/
noncomputable example : ℝ :=
  minPosEigenvalue (isHermitian_one : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian)

/-- `λ̲₊(P)` is at most every nonzero eigenvalue. -/
private lemma minPosEig_le (j : SuppIdx hP) : minPosEigenvalue hP ≤ hP.eigenvalues j.1 :=
  ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) j

/-- For `P ≥ 0`, the smallest positive eigenvalue `λ̲₊(P)` is nonnegative
(it is `0` only in the junk case `P = 0`). -/
lemma _root_.Matrix.PosSemidef.minPosEigenvalue_nonneg (hpsd : P.PosSemidef) :
    0 ≤ IsHermitian.minPosEigenvalue hpsd.1 := by
  rcases isEmpty_or_nonempty (IsHermitian.SuppIdx hpsd.1) with h | h
  · rw [IsHermitian.minPosEigenvalue, iInf_of_isEmpty]
    exact le_of_eq Real.sInf_empty.symm
  · exact le_ciInf fun j => hpsd.eigenvalues_nonneg j.1

/-- For `P ≥ 0, P ≠ 0`, the smallest positive eigenvalue is positive. -/
private lemma minPosEig_pos (hpsd : P.PosSemidef) [Nonempty (SuppIdx hpsd.1)] :
    0 < minPosEigenvalue hpsd.1 := by
  obtain ⟨j, hj⟩ := exists_eq_ciInf_of_finite
    (f := fun j : SuppIdx hpsd.1 => hpsd.1.eigenvalues j.1)
  rw [minPosEigenvalue, ← hj]
  exact lt_of_le_of_ne (hpsd.eigenvalues_nonneg j.1) (Ne.symm j.2)

/-- `‖α‖²_{Σ̃⁻¹} ≤ (1/λ̲₊(P))‖α‖²`. -/
private theorem quadForm_sigTildeInv_le (hpsd : P.PosSemidef)
    (α : SuppIdx hpsd.1 → ℝ) :
    quadForm (suppEigenvalueMatrixInv hpsd.1) α ≤ (minPosEigenvalue hpsd.1)⁻¹ * (α ⬝ᵥ α) := by
  rcases isEmpty_or_nonempty (SuppIdx hpsd.1) with hemp | hne
  · have hq_zero : quadForm (suppEigenvalueMatrixInv hpsd.1) α = 0 := by
      simp [quadForm, dotProduct]
    have hαα_zero : α ⬝ᵥ α = 0 := by simp [dotProduct]
    rw [hq_zero, hαα_zero, mul_zero]
  · have hpos := minPosEig_pos hpsd
    have hq : quadForm (suppEigenvalueMatrixInv hpsd.1) α
        = ∑ j, (hpsd.1.eigenvalues j.1)⁻¹ * α j ^ 2 := by
      unfold suppEigenvalueMatrixInv quadForm
      simp only [dotProduct, mulVec_diagonal]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hαα : α ⬝ᵥ α = ∑ j, α j ^ 2 := by
      simp only [dotProduct]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hq, hαα, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hlj : 0 < hpsd.1.eigenvalues j.1 :=
      lt_of_le_of_ne (hpsd.eigenvalues_nonneg j.1) (Ne.symm j.2)
    have hinv_le : (hpsd.1.eigenvalues j.1)⁻¹ ≤ (minPosEigenvalue hpsd.1)⁻¹ :=
      inv_anti₀ hpos (minPosEig_le hpsd.1 j)
    exact mul_le_mul_of_nonneg_right hinv_le (sq_nonneg _)

/-- On the range of a PSD matrix, the pseudoinverse form is controlled by the
smallest positive eigenvalue: `v'P†v ≤ (1/λ̲₊(P))‖v‖²` for `v ∈ ran(P)`. -/
theorem _root_.Matrix.PosSemidef.quadForm_symmPinv_le_of_range {n : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ}
    (hpsd : P.PosSemidef) {v : Fin n → ℝ} (hv : ∃ z, v = P *ᵥ z) :
    quadForm (symmPinv hpsd.1) v ≤ (IsHermitian.minPosEigenvalue hpsd.1)⁻¹ * (v ⬝ᵥ v) := by
  set α : IsHermitian.SuppIdx hpsd.1 → ℝ := (IsHermitian.suppEigenvectors hpsd.1)ᵀ *ᵥ v
  have hvα : IsHermitian.suppEigenvectors hpsd.1 *ᵥ α = v :=
    IsHermitian.suppEigenvectors_mulVec_transpose_mulVec_of_mem_range hpsd.1 hv
  have hvv : v ⬝ᵥ v = α ⬝ᵥ α := by
    conv_lhs => rw [← hvα]
    rw [mulVec_dotProduct_eq, Matrix.mulVec_mulVec, IsHermitian.suppEigenvectors_transpose_mul_self,
      Matrix.one_mulVec]
  have hq : quadForm (symmPinv hpsd.1) v
      = quadForm (IsHermitian.suppEigenvalueMatrixInv hpsd.1) α := by
    conv_lhs => rw [← hvα]
    exact IsHermitian.quadForm_symmPinv_suppEigenvectors_mulVec hpsd.1 α
  rw [hq, hvv]
  exact IsHermitian.quadForm_sigTildeInv_le hpsd α

end Matrix.IsHermitian

namespace Matrix.IsHermitian

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ} (hP : P.IsHermitian)

/-- `Σ̃⁻¹ Σ̃ = 1`: the nonzero eigenvalues are inverted entrywise. -/
lemma suppEigenvalueMatrixInv_mul_suppEigenvalueMatrix :
    suppEigenvalueMatrixInv hP * suppEigenvalueMatrix hP = 1 := by
  rw [suppEigenvalueMatrixInv, suppEigenvalueMatrix, diagonal_mul_diagonal, ← diagonal_one]
  exact congrArg diagonal (funext fun j => inv_mul_cancel₀ j.2)

/-- The library's `Σ̃⁻¹` is the matrix inverse of `Σ̃`. -/
theorem suppEigenvalueMatrixInv_eq_inv :
    suppEigenvalueMatrixInv hP = (suppEigenvalueMatrix hP)⁻¹ :=
  (inv_eq_left_inv (suppEigenvalueMatrixInv_mul_suppEigenvalueMatrix hP)).symm

/-- **The pseudoinverse through the support block**: `P† = U₁ Σ̃⁻¹ U₁ᵀ`, with
`Σ̃⁻¹` the matrix inverse of the `Σ̃` in `P = U₁ Σ̃ U₁ᵀ`. -/
theorem symmPinv_eq_suppEigenvectors_mul_inv_mul_transpose :
    symmPinv hP
      = suppEigenvectors hP * (suppEigenvalueMatrix hP)⁻¹ * (suppEigenvectors hP)ᵀ := by
  rw [← suppEigenvalueMatrixInv_eq_inv,
    symmPinv_eq_suppEigenvectors_mul_suppEigenvalueMatrixInv_mul_transpose]

/-- **The kernel-column constraint is orthogonality to the kernel**:
`U₂ᵀx = 0` iff `u ⬝ x = 0` for every `u` with `Pu = 0`. -/
theorem kerEigenvectors_transpose_mulVec_eq_zero_iff (x : ι → ℝ) :
    (kerEigenvectors hP)ᵀ *ᵥ x = 0 ↔ ∀ u, P *ᵥ u = 0 → u ⬝ᵥ x = 0 :=
  (mem_range_iff_kerEigenvectors_transpose_mulVec_eq_zero hP x).symm.trans
    (mem_range_iff_forall_ker hP x)

/-- For the identity the support block is everything and `Σ̃⁻¹ Σ̃ = 1`. -/
example :
    suppEigenvalueMatrixInv (isHermitian_one : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian)
      * suppEigenvalueMatrix isHermitian_one = 1 :=
  suppEigenvalueMatrixInv_mul_suppEigenvalueMatrix _

/-- For the identity the kernel is trivial, so `U₂ᵀx = 0` for every `x`. -/
example (x : Fin 2 → ℝ) :
    (kerEigenvectors (isHermitian_one : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian))ᵀ *ᵥ x = 0 :=
  (kerEigenvectors_transpose_mulVec_eq_zero_iff _ x).mpr fun u hu => by
    rw [one_mulVec] at hu
    rw [hu, zero_dotProduct]

end Matrix.IsHermitian
