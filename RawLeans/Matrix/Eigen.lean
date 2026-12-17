import RawLeans.Matrix.Complexify
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Algebra.Algebra.Spectrum.Basic

/-!
# Eigenpairs and spectra of matrices

* `Matrix.mem_spectrum_of_mulVec_eq_smul` and
  `Matrix.exists_mulVec_eq_smul_of_mem_spectrum`: eigenpairs of a complex
  matrix and membership in `spectrum ℂ`;
* `Matrix.det_ne_zero_of_zero_notMem_spectrum`: a real matrix whose
  complexification does not have `0` in its spectrum is invertible;
* `Matrix.PosDef.complexify_mulVec_eq_zero`: the complexification of a real
  positive definite matrix has trivial kernel;
* `Matrix.spectrum_transpose`: a matrix and its transpose have the same
  spectrum;
* `Matrix.spectrum_complexify_submatrix_equiv`: the complexified spectrum is
  invariant under a symmetric reindexing.
-/

namespace Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- An eigenpair of a complex matrix puts the eigenvalue in `spectrum ℂ`. -/
lemma mem_spectrum_of_mulVec_eq_smul {A : Matrix ι ι ℂ} {μ : ℂ}
    {v : ι → ℂ} (hv : v ≠ 0) (h : A *ᵥ v = μ • v) :
    μ ∈ spectrum ℂ A := by
  rw [← Matrix.spectrum_toLin']
  refine Module.End.hasEigenvalue_iff_mem_spectrum.mp ?_
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := v) ⟨?_, hv⟩
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
  exact h

/-- Conversely, every point of `spectrum ℂ A` is an eigenvalue: it has a
nonzero eigenvector. -/
lemma exists_mulVec_eq_smul_of_mem_spectrum {A : Matrix ι ι ℂ} {μ : ℂ}
    (h : μ ∈ spectrum ℂ A) :
    ∃ v : ι → ℂ, v ≠ 0 ∧ A *ᵥ v = μ • v := by
  rw [← Matrix.spectrum_toLin'] at h
  obtain ⟨v, hv⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr h).exists_hasEigenvector
  exact ⟨v, hv.2, by simpa [Matrix.toLin'_apply] using hv.apply_eq_smul⟩

/-- A real matrix whose complexified spectrum misses `0` has nonzero
determinant. -/
lemma det_ne_zero_of_zero_notMem_spectrum {M : Matrix ι ι ℝ}
    (h : (0 : ℂ) ∉ spectrum ℂ (complexify M)) : M.det ≠ 0 := by
  intro hdet
  obtain ⟨v, hvne, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have h1 : complexify M *ᵥ complexifyVec v
      = (0 : ℂ) • complexifyVec v := by
    rw [complexify_mulVec, hv, zero_smul]
    funext i
    simp [complexifyVec]
  have h2 : complexifyVec v ≠ 0 := by
    intro h0
    apply hvne
    funext i
    have h3 := congrFun h0 i
    simpa [complexifyVec] using h3
  exact h (mem_spectrum_of_mulVec_eq_smul h2 h1)

omit [DecidableEq ι] [Fintype κ] in
/-- A complexified positive definite matrix has trivial kernel. -/
lemma PosDef.complexify_mulVec_eq_zero {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {u : ι → ℂ} (h : complexify M *ᵥ u = 0) : u = 0 := by
  classical
  have hre : M *ᵥ (fun j => (u j).re) = 0 := by
    funext i
    have h0 : (complexify M *ᵥ u) i = 0 := by rw [h]; rfl
    have h1 := complexify_mulVec_re M u i
    rw [h0] at h1
    simpa using h1.symm
  have him : M *ᵥ (fun j => (u j).im) = 0 := by
    funext i
    have h0 : (complexify M *ᵥ u) i = 0 := by rw [h]; rfl
    have h1 := complexify_mulVec_im M u i
    rw [h0] at h1
    simpa using h1.symm
  have hzr : (fun j => (u j).re) = 0 := by
    refine Matrix.PosDef.eq_zero_of_quadForm_eq_zero hM ?_
    rw [quadForm, hre, dotProduct_zero]
  have hzi : (fun j => (u j).im) = 0 := by
    refine Matrix.PosDef.eq_zero_of_quadForm_eq_zero hM ?_
    rw [quadForm, him, dotProduct_zero]
  funext j
  refine Complex.ext ?_ ?_
  · exact congrFun hzr j
  · exact congrFun hzi j

omit [Fintype κ] in
/-- A square matrix and its transpose have the same spectrum (they have the
same characteristic polynomial). -/
lemma spectrum_transpose {K : Type*} [Field K] (A : Matrix ι ι K) :
    spectrum K Aᵀ = spectrum K A := by
  ext μ
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.mem_spectrum_iff_isRoot_charpoly,
    Matrix.charpoly_transpose]

omit [Fintype κ] in
/-- Membership form of `Matrix.spectrum_transpose`. -/
lemma mem_spectrum_transpose_iff {K : Type*} [Field K] {A : Matrix ι ι K}
    {μ : K} : μ ∈ spectrum K Aᵀ ↔ μ ∈ spectrum K A := by
  rw [Matrix.spectrum_transpose]

/-- The complexified spectrum is invariant under a symmetric
reindexing. -/
lemma spectrum_complexify_submatrix_equiv {ι2 : Type*} [Fintype ι2] [DecidableEq ι2]
    (e : ι ≃ ι2) (M : Matrix ι ι ℝ) :
    spectrum ℂ (complexify (M.submatrix ⇑e.symm ⇑e.symm))
      = spectrum ℂ (complexify M) := by
  have h1 : complexify (M.submatrix ⇑e.symm ⇑e.symm)
      = (Matrix.reindexAlgEquiv ℂ ℂ e) (complexify M) := by
    rw [Matrix.coe_reindexAlgEquiv]
    rfl
  rw [h1, AlgEquiv.spectrum_eq]

end Matrix
