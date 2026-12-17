/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Diagonalizable matrices and Jordan chains

A square matrix `M` over a field is diagonalizable, `M = P D P⁻¹` with `D`
diagonal and `P` invertible, exactly when it has no Jordan chain of length two:
whenever `M w = μ w` and `M v = μ v + w`, the vector `w` is zero. The forward
direction holds over any field; the converse needs the eigenvalues in the field
(algebraically closed).

* `Matrix.eq_zero_of_jordanChain`: a diagonalizable matrix has no Jordan chain
  of length two.
* `Matrix.exists_eq_mul_diagonal_mul_inv`: over an algebraically closed field,
  a matrix with no Jordan chain of length two is diagonalizable. The
  generalized eigenspaces are eigenspaces, so the eigenspaces span
  (`Module.End.iSup_maxGenEigenspace_eq_top`), and a basis collected from them
  (`DirectSum.IsInternal.collectedBasis`) is an eigenbasis.
* `Matrix.exists_eq_mul_diagonal_mul_inv_iff`: the equivalence.
* `Matrix.exists_eq_mul_diagonal_mul_inv_transpose_iff`: `Mᵀ` is diagonalizable
  exactly when `M` is.
-/

namespace Matrix

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- **A diagonalizable matrix has no Jordan chain of length two**: if
`M = P D P⁻¹` with `D = diag(d)`, `M w = μ w` and `M v = μ v + w`, then `w = 0`.
In the eigenbasis the chain reads `dᵢ zᵢ = μ zᵢ` and `dᵢ uᵢ = μ uᵢ + zᵢ`
(`z = P⁻¹ w`, `u = P⁻¹ v`), so every `zᵢ` vanishes. -/
theorem eq_zero_of_jordanChain {M P : Matrix ι ι K} {d : ι → K} (hP : IsUnit P.det)
    (hM : M = P * diagonal d * P⁻¹) {μ : K} {v w : ι → K} (hw : M *ᵥ w = μ • w)
    (hv : M *ᵥ v = μ • v + w) : w = 0 := by
  -- `P⁻¹ M = D P⁻¹`
  have hPM : P⁻¹ * M = diagonal d * P⁻¹ := by
    rw [hM, ← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul P hP, Matrix.one_mul]
  -- the chain in the eigenbasis: `D z = μ z` and `D u = μ u + z`
  have hz : diagonal d *ᵥ (P⁻¹ *ᵥ w) = μ • (P⁻¹ *ᵥ w) := by
    have h := congrArg (P⁻¹ *ᵥ ·) hw
    rwa [mulVec_mulVec, hPM, ← mulVec_mulVec, mulVec_smul] at h
  have hu : diagonal d *ᵥ (P⁻¹ *ᵥ v) = μ • (P⁻¹ *ᵥ v) + P⁻¹ *ᵥ w := by
    have h := congrArg (P⁻¹ *ᵥ ·) hv
    rwa [mulVec_mulVec, hPM, ← mulVec_mulVec, mulVec_add, mulVec_smul] at h
  have hz0 : P⁻¹ *ᵥ w = 0 := by
    funext i
    have hzi := congrFun hz i
    have hui := congrFun hu i
    rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hzi
    rw [mulVec_diagonal, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hui
    by_cases hdi : d i = μ
    · rw [hdi] at hui
      simpa using hui
    · have h : (d i - μ) * (P⁻¹ *ᵥ w) i = 0 := by rw [sub_mul, hzi, sub_self]
      exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hdi)
  calc w = P *ᵥ (P⁻¹ *ᵥ w) := by rw [mulVec_mulVec, mul_nonsing_inv P hP, one_mulVec]
  _ = 0 := by rw [hz0, mulVec_zero]

/-- **No Jordan chain of length two makes a matrix diagonalizable** (over an
algebraically closed field). With `f = M` as an endomorphism, the absence of
chains gives `ker (f − μ)ᵏ = ker (f − μ)` for every `k`, so each generalized
eigenspace is an eigenspace; the generalized eigenspaces span, hence so do the
eigenspaces, which are independent. A basis collected from the eigenspaces is
an eigenbasis `b`, and `P = [b₁ ⋯ bₙ]` satisfies `M P = P D`. -/
theorem exists_eq_mul_diagonal_mul_inv [IsAlgClosed K] {M : Matrix ι ι K}
    (h : ∀ (μ : K) (v w : ι → K), M *ᵥ w = μ • w → M *ᵥ v = μ • v + w → w = 0) :
    ∃ (P : Matrix ι ι K) (d : ι → K), IsUnit P.det ∧ M = P * diagonal d * P⁻¹ := by
  classical
  set f : Module.End K (ι → K) := toLin' M
  have hf : ∀ x, f x = M *ᵥ x := fun x => toLin'_apply M x
  -- each generalized eigenspace is an eigenspace
  have hgen : ∀ μ : K, f.maxGenEigenspace μ ≤ f.eigenspace μ := by
    intro μ x hx
    obtain ⟨k, hk⟩ := (f.mem_maxGenEigenspace μ x).mp hx
    rw [Module.End.mem_eigenspace_iff]
    -- `(f − μ)ᵏ x = 0 ⇒ (f − μ) x = 0`, by induction on `k`
    suffices hind : ∀ (k : ℕ) (x : ι → K), ((f - μ • 1) ^ k) x = 0 → (f - μ • 1) x = 0 by
      have h1 := hind k x hk
      rw [LinearMap.sub_apply, sub_eq_zero] at h1
      simpa using h1
    intro k
    induction k with
    | zero => intro x hx; simp only [pow_zero, Module.End.one_apply] at hx; rw [hx, map_zero]
    | succ k ih =>
      intro x hx
      rw [pow_succ, Module.End.mul_apply] at hx
      -- the chain `v = x`, `w = (f − μ) x`
      have hw := ih _ hx
      have hchain : ∀ y : ι → K, (f - μ • 1) y = M *ᵥ y - μ • y := fun y => by
        simp [hf]
      rw [hchain] at hw ⊢
      refine h μ x (M *ᵥ x - μ • x) ?_ (by abel)
      rw [hchain, sub_eq_zero] at hw
      exact hw
  -- the eigenspaces span and are independent
  have htop : ⨆ μ, f.eigenspace μ = ⊤ :=
    eq_top_iff.mpr ((Module.End.iSup_maxGenEigenspace_eq_top f).ge.trans (iSup_mono hgen))
  have hint : DirectSum.IsInternal f.eigenspace :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top f.eigenspaces_iSupIndep htop
  -- an eigenbasis, indexed by `ι`
  set b₀ := hint.collectedBasis fun μ => Module.finBasis K (f.eigenspace μ)
  have : Finite ((μ : K) × Fin (Module.finrank K (f.eigenspace μ))) :=
    Module.Finite.finite_basis b₀
  let _ : Fintype ((μ : K) × Fin (Module.finrank K (f.eigenspace μ))) :=
    Fintype.ofFinite _
  have hcard : Fintype.card ((μ : K) × Fin (Module.finrank K (f.eigenspace μ)))
      = Fintype.card ι := by
    rw [← Module.finrank_eq_card_basis b₀, Module.finrank_fintype_fun_eq_card]
  set e := Fintype.equivOfCardEq hcard
  set b := b₀.reindex e
  have hb : ∀ i, M *ᵥ b i = (e.symm i).1 • b i := fun i => by
    have hmem : b₀ (e.symm i) ∈ f.eigenspace (e.symm i).1 := hint.collectedBasis_mem _ (e.symm i)
    rw [Module.End.mem_eigenspace_iff, hf] at hmem
    rw [Module.Basis.reindex_apply]
    exact hmem
  -- `P = [b₁ ⋯ bₙ]`
  set P : Matrix ι ι K := Matrix.of fun r c => b c r
  set d : ι → K := fun i => (e.symm i).1
  have hPunit : IsUnit P := by
    rw [← linearIndependent_cols_iff_isUnit]
    exact b.linearIndependent
  have hPdet : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hPunit
  have hMP : M * P = P * diagonal d := by
    ext r c
    rw [mul_diagonal]
    have h1 := congrFun (hb c) r
    rw [Pi.smul_apply, smul_eq_mul] at h1
    calc (M * P) r c = (M *ᵥ b c) r := by
          simp only [Matrix.mul_apply, mulVec, dotProduct, P, of_apply]
    _ = P r c * d c := by rw [h1, mul_comm]; rfl
  refine ⟨P, d, hPdet, ?_⟩
  rw [← hMP, Matrix.mul_assoc, mul_nonsing_inv P hPdet, Matrix.mul_one]

/-- **Diagonalizable exactly when there is no Jordan chain of length two**
(over an algebraically closed field). -/
theorem exists_eq_mul_diagonal_mul_inv_iff [IsAlgClosed K] {M : Matrix ι ι K} :
    (∃ (P : Matrix ι ι K) (d : ι → K), IsUnit P.det ∧ M = P * diagonal d * P⁻¹) ↔
      ∀ (μ : K) (v w : ι → K), M *ᵥ w = μ • w → M *ᵥ v = μ • v + w → w = 0 := by
  refine ⟨?_, exists_eq_mul_diagonal_mul_inv⟩
  rintro ⟨P, d, hP, hM⟩ μ v w hw hv
  exact eq_zero_of_jordanChain hP hM hw hv

/-- **`Mᵀ` is diagonalizable exactly when `M` is**: `Mᵀ = P D P⁻¹` gives
`M = (Pᵀ)⁻¹ D Pᵀ`. -/
theorem exists_eq_mul_diagonal_mul_inv_transpose_iff {M : Matrix ι ι K} :
    (∃ (P : Matrix ι ι K) (d : ι → K), IsUnit P.det ∧ Mᵀ = P * diagonal d * P⁻¹) ↔
      ∃ (P : Matrix ι ι K) (d : ι → K), IsUnit P.det ∧ M = P * diagonal d * P⁻¹ := by
  -- one direction for every matrix, applied to `M` and to `Mᵀ`
  have key : ∀ N : Matrix ι ι K, (∃ (P : Matrix ι ι K) (d : ι → K), IsUnit P.det ∧
      Nᵀ = P * diagonal d * P⁻¹) →
      ∃ (P : Matrix ι ι K) (d : ι → K), IsUnit P.det ∧ N = P * diagonal d * P⁻¹ := by
    rintro N ⟨P, d, hP, hN⟩
    have hPt : IsUnit Pᵀ.det := by rwa [det_transpose]
    refine ⟨(Pᵀ)⁻¹, d, isUnit_nonsing_inv_det _ hPt, ?_⟩
    rw [nonsing_inv_nonsing_inv _ hPt, ← transpose_transpose N, hN, transpose_mul, transpose_mul,
      diagonal_transpose, transpose_nonsing_inv, Matrix.mul_assoc]
  refine ⟨key M, fun h => key Mᵀ ?_⟩
  rwa [transpose_transpose]

end Matrix
