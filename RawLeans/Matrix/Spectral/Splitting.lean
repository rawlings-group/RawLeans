/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/
import RawLeans.Matrix.StableSplit
import RawLeans.Matrix.Eigen
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Projection
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Real spectral subspaces of a real matrix

Let `P` be a test on complex numbers that is closed under conjugation (for
example `1 < ‖μ‖`). The roots of the characteristic polynomial of a real
matrix `A` split into those that pass `P` and those that fail it
(`Matrix.charpolyFactor`, in `RawLeans.Matrix.StableSplit`). This file
turns that split into a real invariant decomposition of the state space.

* `Matrix.realCharpolyFactor A P`: for a real `A` and a conjugation-closed
  `P`, the selected factor with real coefficients (`map_realCharpolyFactor`);
  `χ_A` is the product of the real factors for `P` and `¬P`, which are
  coprime.
* `Matrix.spectralSubspace A P = ker p_P(A)`: the real `A`-invariant subspace
  carrying the eigenvalues that pass `P`. The subspaces for `P` and for `¬P`
  are complementary (`isCompl_spectralSubspace`).
* `Matrix.exists_coords_of_isCompl`, `Matrix.exists_blockTriangular_of_isCompl`,
  `Matrix.exists_blockDiagonal_of_isCompl`: coordinates adapted to a direct sum
  `V ⊕ W`, and the block forms of `A` in them when `V` (and `W`) is invariant.
* `Matrix.exists_spectral_blockDiagonal`: a real change of coordinates brings
  `A` to `diag(A₁, A₂)` with every eigenvalue of `A₁` passing `P` and every
  eigenvalue of `A₂` failing it; `Matrix.exists_spectral_blockTriangular` does
  the same over an arbitrary complement, with a coupling block.
* `Matrix.stableSubspace_le_spectralSubspace` and
  `Matrix.stableSubspace_eq_spectralSubspace`: the stable subspace of
  `RawLeans.Matrix.StableSplit` is the spectral subspace of the open
  unit disc.
* Changes of coordinates with a two-sided inverse `T⁺`, also between index
  types: `Matrix.charpoly_conj_of_mul_eq_one`, `Matrix.pow_conj_of_mul_eq_one`,
  `Matrix.aeval_conj_of_mul_eq_one`, `Matrix.spectrum_complexify_conj`, and
  `Matrix.mem_spectralSubspace_conj_iff` (spectral subspaces move with the
  coordinates).
* Block-triangular matrices: `Matrix.exists_aeval_fromBlocks_zero₂₁` (a
  polynomial of `[[A, B], [0, D]]` is block upper-triangular),
  `Matrix.eq_zero_of_aeval_mulVec_eq_zero` (`p(M)` is injective when no
  eigenvalue of `M` is a root of `p`), `Matrix.realCharpolyFactor_dvd`, and
  the spectral subspace of `[[A, B], [0, D]]` for a test that every
  eigenvalue of `D` fails (`Matrix.spectralSubspace_fromBlocks_inr_eq_zero`,
  `Matrix.sumElim_zero_mem_spectralSubspace_fromBlocks`).
* `Matrix.dotOrthogonal`, `Matrix.isCompl_dotOrthogonal`: the dot-product
  orthogonal complement, a complement of every subspace.
-/

namespace Matrix

open Polynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The real factor -/

section Real

open Classical in
/-- The real polynomial whose complexification is `charpolyFactor (complexify A) P`,
when there is one (always, for a conjugation-closed `P`), and `0` otherwise. -/
noncomputable def realCharpolyFactor (A : Matrix ι ι ℝ) (P : ℂ → Prop) [DecidablePred P] :
    ℝ[X] :=
  if h : charpolyFactor (complexify A) P ∈ lifts Complex.ofRealHom then
    ((mem_lifts _).mp h).choose
  else 0

variable (A : Matrix ι ι ℝ) (P : ℂ → Prop) [DecidablePred P]
  (hP : ∀ μ, P (starRingEnd ℂ μ) ↔ P μ)

include hP in
/-- The real factor complexifies to the selected factor. -/
lemma map_realCharpolyFactor :
    (realCharpolyFactor A P).map Complex.ofRealHom = charpolyFactor (complexify A) P := by
  have hlifts : charpolyFactor (complexify A) P ∈ lifts Complex.ofRealHom := by
    rw [lifts_iff_coeff_lifts]
    intro n
    have hconj := congrArg (coeff · n) (charpolyFactor_complexify_map_conj A P hP)
    simp only [coeff_map] at hconj
    exact ⟨_, Complex.conj_eq_iff_re.mp hconj⟩
  unfold realCharpolyFactor
  rw [dif_pos hlifts]
  exact ((mem_lifts _).mp hlifts).choose_spec

omit [DecidablePred P] in
include hP in
/-- The complement of a conjugation-closed test is conjugation-closed. -/
lemma not_conj_iff : ∀ μ, (¬ P (starRingEnd ℂ μ)) ↔ ¬ P μ := fun μ => not_congr (hP μ)

include hP in
/-- **The real factorization** `χ_A = p_P · p_{¬P}`. -/
lemma realCharpolyFactor_mul_not :
    realCharpolyFactor A P * realCharpolyFactor A (fun μ => ¬ P μ) = A.charpoly := by
  refine Polynomial.map_injective (f := Complex.ofRealHom) (RingHom.injective _) ?_
  rw [Polynomial.map_mul, map_realCharpolyFactor A P hP,
    map_realCharpolyFactor A _ (not_conj_iff P hP), charpolyFactor_mul_charpolyFactor_not,
    charpoly_complexify]

include hP in
/-- The real factors for `P` and `¬P` are coprime. -/
lemma isCoprime_realCharpolyFactor_not :
    IsCoprime (realCharpolyFactor A P) (realCharpolyFactor A fun μ => ¬ P μ) := by
  rw [← isCoprime_map Complex.ofRealHom, map_realCharpolyFactor A P hP,
    map_realCharpolyFactor A _ (not_conj_iff P hP)]
  exact isCoprime_charpolyFactor_not _ _

/-- Complexification commutes with evaluating a real polynomial. -/
lemma complexify_aeval (M : Matrix ι ι ℝ) (p : ℝ[X]) :
    complexify (aeval M p) = aeval (complexify M) (p.map Complex.ofRealHom) := by
  -- complexification is the `ℝ`-algebra map `ℝ ↪ ℂ` applied entrywise
  have hf : ∀ N : Matrix ι ι ℝ, complexify N = (Algebra.ofId ℝ ℂ).mapMatrix N := fun N => rfl
  rw [hf, ← aeval_algHom_apply, ← hf]
  exact (aeval_map_algebraMap ℂ (complexify M) p).symm

/-- An eigenvalue of `A` that `p(A)` kills on its eigenvector is a root of
`p`: if `A v = μ v` with `v ≠ 0` and `p(A) v = 0`, then `p(μ) = 0`. -/
lemma isRoot_of_aeval_mulVec_eq_zero {p : ℝ[X]} {μ : ℂ} {v : ι → ℂ} (hv : v ≠ 0)
    (hAv : complexify A *ᵥ v = μ • v) (hpv : complexify (aeval A p) *ᵥ v = 0) :
    (p.map Complex.ofRealHom).IsRoot μ := by
  rw [complexify_aeval, aeval_mulVec_of_mulVec_eq_smul hAv] at hpv
  exact (smul_eq_zero.mp hpv).resolve_right hv

/-! ### The spectral subspace -/

/-- **The spectral subspace** of `A` for the test `P`: the kernel of the real
factor `p_P(A)`. For a conjugation-closed `P` it is the real invariant
subspace carrying the eigenvalues of `A` that pass `P`. -/
noncomputable def spectralSubspace : Submodule ℝ (ι → ℝ) :=
  LinearMap.ker (aeval A (realCharpolyFactor A P)).mulVecLin

variable {A P} in
/-- Membership in the spectral subspace: `p_P(A) x = 0`. -/
lemma mem_spectralSubspace {x : ι → ℝ} :
    x ∈ spectralSubspace A P ↔ aeval A (realCharpolyFactor A P) *ᵥ x = 0 := Iff.rfl

/-- A polynomial in `A` commutes with `A`. -/
lemma aeval_mul_self_comm (p : ℝ[X]) : aeval A p * A = A * aeval A p := by
  calc aeval A p * A = aeval A (p * X) := by rw [map_mul, aeval_X]
  _ = aeval A (X * p) := by rw [mul_comm]
  _ = A * aeval A p := by rw [map_mul, aeval_X]

/-- The spectral subspace is `A`-invariant. -/
lemma mulVec_mem_spectralSubspace {x : ι → ℝ} (hx : x ∈ spectralSubspace A P) :
    A *ᵥ x ∈ spectralSubspace A P := by
  rw [mem_spectralSubspace, mulVec_mulVec, aeval_mul_self_comm, ← mulVec_mulVec,
    mem_spectralSubspace.mp hx, mulVec_zero]

/-- The kernel of a polynomial in a matrix is the kernel of the polynomial in
the linear map `x ↦ A x`. -/
lemma ker_aeval_mulVecLin (p : ℝ[X]) :
    LinearMap.ker (aeval A p).mulVecLin = LinearMap.ker (aeval (toLin' A) p) := by
  congr 1
  have h := aeval_algHom_apply (toLinAlgEquiv' (R := ℝ) (n := ι)) A p
  refine LinearMap.ext fun v => ?_
  rw [show toLin' A = toLinAlgEquiv' A from rfl, h, toLinAlgEquiv'_apply, mulVecLin_apply]

include hP in
/-- **The spectral subspaces for `P` and `¬P` are complementary**: the kernels
of the coprime real factors of `χ_A` split the space (Cayley–Hamilton). -/
theorem isCompl_spectralSubspace :
    IsCompl (spectralSubspace A P) (spectralSubspace A fun μ => ¬ P μ) := by
  have hcop := isCoprime_realCharpolyFactor_not A P hP
  unfold spectralSubspace
  rw [ker_aeval_mulVecLin, ker_aeval_mulVecLin]
  refine ⟨disjoint_ker_aeval_of_isCoprime _ hcop, codisjoint_iff.mpr ?_⟩
  rw [sup_ker_aeval_eq_ker_aeval_mul_of_coprime _ hcop, realCharpolyFactor_mul_not A P hP,
    ← ker_aeval_mulVecLin, aeval_self_charpoly]
  ext x
  simp

/-! ### Adapted coordinates and the block forms -/

/-- **Coordinates adapted to a direct sum** `V ⊕ W = ℝ^ι`: a change of
coordinates `T` with two-sided inverse `T⁺` whose first (second) block of
columns is a basis of `V` (`W`). The map `T` reads off the coordinates in that
basis, so it sends `V` into the first block of coordinates and `W` into the
second. -/
theorem exists_coords_of_isCompl {V W : Submodule ℝ (ι → ℝ)} (hVW : IsCompl V W) :
    ∃ (k l : ℕ) (T : Matrix (Fin k ⊕ Fin l) ι ℝ) (Tinv : Matrix ι (Fin k ⊕ Fin l) ℝ),
      T * Tinv = 1 ∧ Tinv * T = 1 ∧
      (∀ j, (fun x => Tinv x (Sum.inl j)) ∈ V) ∧ (∀ j, (fun x => Tinv x (Sum.inr j)) ∈ W) ∧
      (∀ x ∈ V, ∀ i, (T *ᵥ x) (Sum.inr i) = 0) ∧ (∀ x ∈ W, ∀ i, (T *ᵥ x) (Sum.inl i) = 0) := by
  classical
  -- the adapted basis: a basis of `V` followed by a basis of `W`
  set bV := Module.finBasis ℝ V
  set bW := Module.finBasis ℝ W
  set b : Module.Basis (Fin (Module.finrank ℝ V) ⊕ Fin (Module.finrank ℝ W)) ℝ (ι → ℝ) :=
    (bV.prod bW).map (Submodule.prodEquivOfIsCompl V W hVW)
  have hb_inl : ∀ j, b (Sum.inl j) = (bV j : ι → ℝ) := fun j => by
    simp [b, Submodule.coe_prodEquivOfIsCompl']
  have hb_inr : ∀ j, b (Sum.inr j) = (bW j : ι → ℝ) := fun j => by
    simp [b, Submodule.coe_prodEquivOfIsCompl']
  -- the coordinates of a vector of `V` in the `W` block vanish, and conversely
  have hrepr_V : ∀ x ∈ V, ∀ i, b.repr x (Sum.inr i) = 0 := fun x hx i => by
    rw [Module.Basis.map_repr, LinearEquiv.trans_apply,
      show x = ((⟨x, hx⟩ : V) : ι → ℝ) from rfl,
      Submodule.prodEquivOfIsCompl_symm_apply_left, Module.Basis.prod_repr_inr]
    simp
  have hrepr_W : ∀ x ∈ W, ∀ i, b.repr x (Sum.inl i) = 0 := fun x hx i => by
    rw [Module.Basis.map_repr, LinearEquiv.trans_apply,
      show x = ((⟨x, hx⟩ : W) : ι → ℝ) from rfl,
      Submodule.prodEquivOfIsCompl_symm_apply_right, Module.Basis.prod_repr_inl]
    simp
  set T := LinearMap.toMatrix (Pi.basisFun ℝ ι) b LinearMap.id
  set Tinv := LinearMap.toMatrix b (Pi.basisFun ℝ ι) LinearMap.id
  have hTTinv : T * Tinv = 1 := by
    rw [← LinearMap.toMatrix_comp, LinearMap.id_comp, LinearMap.toMatrix_id]
  have hTinvT : Tinv * T = 1 := by
    rw [← LinearMap.toMatrix_comp, LinearMap.id_comp, LinearMap.toMatrix_id]
  -- `T` computes coordinates, and the columns of `T⁺` are the basis vectors
  have hT_repr : ∀ x, T *ᵥ x = b.repr x := fun x => by
    have h := LinearMap.toMatrix_mulVec_repr (Pi.basisFun ℝ ι) b LinearMap.id x
    have hstd : ⇑((Pi.basisFun ℝ ι).repr x) = x := funext fun j => by simp
    rwa [LinearMap.id_apply, hstd] at h
  have hcol : ∀ c, (fun x => Tinv x c) = b c := fun c => by
    funext x
    simp [Tinv, LinearMap.toMatrix_id_eq_basis_toMatrix, Module.Basis.toMatrix_apply]
  refine ⟨_, _, T, Tinv, hTTinv, hTinvT, fun j => ?_, fun j => ?_, fun x hx i => ?_,
    fun x hx i => ?_⟩
  · rw [hcol, hb_inl]
    exact (bV j).2
  · rw [hcol, hb_inr]
    exact (bW j).2
  · rw [hT_repr]
    exact hrepr_V x hx i
  · rw [hT_repr]
    exact hrepr_W x hx i

omit [DecidableEq ι] in
/-- An entry of `T A T⁺` is a coordinate of the image under `A` of a column of
`T⁺`: `(T A T⁺)ᵣ꜀ = (T (A t꜀))ᵣ`. -/
lemma conj_apply_eq_mulVec_col {α : Type*} (T : Matrix α ι ℝ)
    (Tinv : Matrix ι α ℝ) (r c : α) :
    (T * A * Tinv) r c = (T *ᵥ (A *ᵥ fun x => Tinv x c)) r := by
  simp only [mul_apply, mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

/-- **The block-triangular form over a complement**: coordinates adapted to an
`A`-invariant subspace `V` and any complement `W` turn `A` into
`[[A₁, A₁₂], [0, A₂]]`. The coupling block `A₁₂` records how `A` moves `W`
off itself, and vanishes when `W` is invariant as well. -/
theorem exists_blockTriangular_of_isCompl {V W : Submodule ℝ (ι → ℝ)} (hVW : IsCompl V W)
    (hV : ∀ x ∈ V, A *ᵥ x ∈ V) :
    ∃ (k l : ℕ) (T : Matrix (Fin k ⊕ Fin l) ι ℝ) (Tinv : Matrix ι (Fin k ⊕ Fin l) ℝ)
      (A₁ : Matrix (Fin k) (Fin k) ℝ) (A₁₂ : Matrix (Fin k) (Fin l) ℝ)
      (A₂ : Matrix (Fin l) (Fin l) ℝ),
      T * Tinv = 1 ∧ Tinv * T = 1 ∧ T * A * Tinv = fromBlocks A₁ A₁₂ 0 A₂ ∧
      (∀ j, (fun x => Tinv x (Sum.inl j)) ∈ V) ∧ (∀ j, (fun x => Tinv x (Sum.inr j)) ∈ W) ∧
      (∀ x ∈ V, ∀ i, (T *ᵥ x) (Sum.inr i) = 0) := by
  obtain ⟨k, l, T, Tinv, hTTinv, hTinvT, hcolV, hcolW, hkillV, -⟩ := exists_coords_of_isCompl hVW
  -- the `(2,1)` block vanishes because `A` keeps `V`
  have h21 : (T * A * Tinv).toBlocks₂₁ = 0 := by
    funext i j
    simp only [toBlocks₂₁, of_apply, conj_apply_eq_mulVec_col]
    exact hkillV _ (hV _ (hcolV j)) i
  refine ⟨k, l, T, Tinv, (T * A * Tinv).toBlocks₁₁, (T * A * Tinv).toBlocks₁₂,
    (T * A * Tinv).toBlocks₂₂, hTTinv, hTinvT, ?_, hcolV, hcolW, hkillV⟩
  rw [← h21, fromBlocks_toBlocks]

/-- A basis adapted to two complementary `A`-invariant subspaces turns `A` into
a block-diagonal matrix: a change of coordinates `T`, with two-sided inverse
`T⁺` whose first (second) block of columns lies in `V` (`W`), and
`T A T⁺ = diag(A₁, A₂)`. -/
theorem exists_blockDiagonal_of_isCompl {V W : Submodule ℝ (ι → ℝ)} (hVW : IsCompl V W)
    (hV : ∀ x ∈ V, A *ᵥ x ∈ V) (hW : ∀ x ∈ W, A *ᵥ x ∈ W) :
    ∃ (k l : ℕ) (T : Matrix (Fin k ⊕ Fin l) ι ℝ) (Tinv : Matrix ι (Fin k ⊕ Fin l) ℝ)
      (A₁ : Matrix (Fin k) (Fin k) ℝ) (A₂ : Matrix (Fin l) (Fin l) ℝ),
      T * Tinv = 1 ∧ Tinv * T = 1 ∧ T * A * Tinv = fromBlocks A₁ 0 0 A₂ ∧
      (∀ j, (fun x => Tinv x (Sum.inl j)) ∈ V) ∧ (∀ j, (fun x => Tinv x (Sum.inr j)) ∈ W) := by
  obtain ⟨k, l, T, Tinv, hTTinv, hTinvT, hcolV, hcolW, hkillV, hkillW⟩ :=
    exists_coords_of_isCompl hVW
  -- both off-diagonal blocks vanish by invariance
  have h21 : (T * A * Tinv).toBlocks₂₁ = 0 := by
    funext i j
    simp only [toBlocks₂₁, of_apply, conj_apply_eq_mulVec_col]
    exact hkillV _ (hV _ (hcolV j)) i
  have h12 : (T * A * Tinv).toBlocks₁₂ = 0 := by
    funext i j
    simp only [toBlocks₁₂, of_apply, conj_apply_eq_mulVec_col]
    exact hkillW _ (hW _ (hcolW j)) i
  refine ⟨k, l, T, Tinv, (T * A * Tinv).toBlocks₁₁, (T * A * Tinv).toBlocks₂₂, hTTinv, hTinvT,
    ?_, hcolV, hcolW⟩
  rw [← h12, ← h21, fromBlocks_toBlocks]

omit [Fintype ι] [DecidableEq ι] in
/-- A matrix whose first block of columns vanishes kills every vector
supported on the first block. -/
private lemma mulVec_elim_zero_right {α β : Type*} [Fintype α] [Fintype β]
    {N : Matrix ι (α ⊕ β) ℝ} (hN : ∀ x j, N x (Sum.inl j) = 0) (w : α → ℂ) :
    complexify N *ᵥ Sum.elim w 0 = 0 := by
  funext x
  simp [mulVec, dotProduct, Fintype.sum_sum_type, complexify_apply, hN]

omit [Fintype ι] [DecidableEq ι] in
/-- A matrix whose second block of columns vanishes kills every vector
supported on the second block. -/
private lemma mulVec_elim_zero_left {α β : Type*} [Fintype α] [Fintype β]
    {N : Matrix ι (α ⊕ β) ℝ} (hN : ∀ x j, N x (Sum.inr j) = 0) (w : β → ℂ) :
    complexify N *ᵥ Sum.elim (0 : α → ℂ) w = 0 := by
  funext x
  simp [mulVec, dotProduct, Fintype.sum_sum_type, complexify_apply, hN]

omit [DecidablePred P] in
include hP in
/-- **The real spectral block-diagonal form**: a real change of coordinates
brings `A` to `diag(A₁, A₂)`, where every eigenvalue of `A₁` passes the
conjugation-closed test `P` and every eigenvalue of `A₂` fails it. -/
theorem exists_spectral_blockDiagonal :
    ∃ (k l : ℕ) (T : Matrix (Fin k ⊕ Fin l) ι ℝ) (Tinv : Matrix ι (Fin k ⊕ Fin l) ℝ)
      (A₁ : Matrix (Fin k) (Fin k) ℝ) (A₂ : Matrix (Fin l) (Fin l) ℝ),
      T * Tinv = 1 ∧ Tinv * T = 1 ∧ T * A * Tinv = fromBlocks A₁ 0 0 A₂ ∧
      (∀ μ ∈ spectrum ℂ (complexify A₁), P μ) ∧
      (∀ μ ∈ spectrum ℂ (complexify A₂), ¬ P μ) := by
  classical
  obtain ⟨k, l, T, Tinv, A₁, A₂, hTTinv, hTinvT, hblk, hcolV, hcolW⟩ :=
    exists_blockDiagonal_of_isCompl A (isCompl_spectralSubspace A P hP)
      (fun _ => mulVec_mem_spectralSubspace A P) (fun _ => mulVec_mem_spectralSubspace A _)
  -- `A T⁺ = T⁺ diag(A₁, A₂)`, so `T⁺` carries block eigenvectors to eigenvectors of `A`
  have hintertwine : complexify A * complexify Tinv
      = complexify Tinv * fromBlocks (complexify A₁) 0 0 (complexify A₂) := by
    have h : A * Tinv = Tinv * fromBlocks A₁ 0 0 A₂ := by
      rw [← hblk, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hTinvT, Matrix.one_mul]
    rw [← complexify_mul, h, complexify_mul]
    congr 1
    rw [complexify, fromBlocks_map]
    simp [complexify]
  have heigen : ∀ v : Fin k ⊕ Fin l → ℂ, ∀ μ : ℂ,
      fromBlocks (complexify A₁) 0 0 (complexify A₂) *ᵥ v = μ • v →
      complexify A *ᵥ (complexify Tinv *ᵥ v) = μ • (complexify Tinv *ᵥ v) := by
    intro v μ hv
    rw [mulVec_mulVec, hintertwine, ← mulVec_mulVec, hv, mulVec_smul]
  have hTinv_ne : ∀ v : Fin k ⊕ Fin l → ℂ, v ≠ 0 → complexify Tinv *ᵥ v ≠ 0 := by
    intro v hv0 h
    apply hv0
    have h1 := congrArg (complexify T *ᵥ ·) h
    simpa only [mulVec_mulVec, ← complexify_mul, hTTinv, complexify_one, one_mulVec,
      mulVec_zero] using h1
  -- each column of `T⁺` in a block is killed by that block's real factor
  have hkill : ∀ (Q : ℂ → Prop) [DecidablePred Q] (c : Fin k ⊕ Fin l),
      (fun x => Tinv x c) ∈ spectralSubspace A Q →
      ∀ x, (aeval A (realCharpolyFactor A Q) * Tinv) x c = 0 := by
    intro Q _ c hc x
    have h := congrFun (mem_spectralSubspace.mp hc) x
    simpa [mul_apply, mulVec, dotProduct] using h
  refine ⟨k, l, T, Tinv, A₁, A₂, hTTinv, hTinvT, hblk, ?_, ?_⟩
  · intro μ hμ
    obtain ⟨w, hw0, hw⟩ := exists_mulVec_eq_smul_of_mem_spectrum hμ
    have hblkw : fromBlocks (complexify A₁) 0 0 (complexify A₂) *ᵥ Sum.elim w 0
        = μ • Sum.elim w 0 := by
      funext i
      rcases i with i | i <;> simp [fromBlocks_mulVec, hw]
    have hv0 : Sum.elim w (0 : Fin l → ℂ) ≠ 0 := fun h => hw0 (by
      funext j
      simpa using congrFun h (Sum.inl j))
    have hpv : complexify (aeval A (realCharpolyFactor A P)) *ᵥ (complexify Tinv *ᵥ Sum.elim w 0)
        = 0 := by
      rw [mulVec_mulVec, ← complexify_mul]
      exact mulVec_elim_zero_right (fun x j => hkill P _ (hcolV j) x) w
    have hroot := isRoot_of_aeval_mulVec_eq_zero A (hTinv_ne _ hv0) (heigen _ _ hblkw) hpv
    rw [map_realCharpolyFactor A P hP] at hroot
    exact of_isRoot_charpolyFactor hroot
  · intro μ hμ
    obtain ⟨w, hw0, hw⟩ := exists_mulVec_eq_smul_of_mem_spectrum hμ
    have hblkw : fromBlocks (complexify A₁) 0 0 (complexify A₂) *ᵥ Sum.elim (0 : Fin k → ℂ) w
        = μ • Sum.elim (0 : Fin k → ℂ) w := by
      funext i
      rcases i with i | i <;> simp [fromBlocks_mulVec, hw]
    have hv0 : Sum.elim (0 : Fin k → ℂ) w ≠ 0 := fun h => hw0 (by
      funext j
      simpa using congrFun h (Sum.inr j))
    have hpv : complexify (aeval A (realCharpolyFactor A fun μ => ¬ P μ))
        *ᵥ (complexify Tinv *ᵥ Sum.elim (0 : Fin k → ℂ) w) = 0 := by
      rw [mulVec_mulVec, ← complexify_mul]
      exact mulVec_elim_zero_left (fun x j => hkill _ _ (hcolW j) x) w
    have hroot := isRoot_of_aeval_mulVec_eq_zero A (hTinv_ne _ hv0) (heigen _ _ hblkw) hpv
    rw [map_realCharpolyFactor A _ (not_conj_iff P hP)] at hroot
    exact of_isRoot_charpolyFactor (P := fun μ => ¬ P μ) hroot

/-! ### The stable subspace is a spectral subspace -/

/-- The open unit disc is closed under conjugation. -/
lemma norm_lt_one_conj_iff : ∀ μ : ℂ, ‖starRingEnd ℂ μ‖ < 1 ↔ ‖μ‖ < 1 := fun μ => by
  rw [Complex.norm_conj]

/-- The closed unit disc is closed under conjugation. -/
lemma norm_le_one_conj_iff : ∀ μ : ℂ, ‖starRingEnd ℂ μ‖ ≤ 1 ↔ ‖μ‖ ≤ 1 := fun μ => by
  rw [Complex.norm_conj]

omit [Fintype ι] [DecidableEq ι] in
/-- A real matrix `N` is zero when its complexification is zero. -/
private lemma eq_zero_of_complexify_eq_zero {N : Matrix ι ι ℝ} (h : complexify N = 0) :
    N = 0 :=
  complexify_injective (by rw [h, complexify_zero])

variable {A P} in
include hP in
/-- **The stable subspace lies in every spectral subspace that contains the
open unit disc**: if every `μ` with `‖μ‖ < 1` passes `P`, then
`stableSubspace A ≤ spectralSubspace A P`. -/
theorem stableSubspace_le_spectralSubspace (hdisc : ∀ μ : ℂ, ‖μ‖ < 1 → P μ) :
    stableSubspace A ≤ spectralSubspace A P := by
  -- the stable factor divides the selected factor, and it kills the stable projection
  have hdvd : charpolyStable (complexify A) ∣ charpolyFactor (complexify A) P :=
    Multiset.prod_dvd_prod_of_le (Multiset.map_le_map
      (Multiset.monotone_filter_right _ fun μ hμ => hdisc μ hμ))
  obtain ⟨r, hr⟩ := hdvd
  have hkill : aeval A (realCharpolyFactor A P) * stabProj A = 0 := by
    refine eq_zero_of_complexify_eq_zero ?_
    rw [complexify_mul, complexify_aeval, map_realCharpolyFactor A P hP, hr, mul_comm, map_mul,
      Matrix.mul_assoc, aeval_charpolyStable_mul_stabProj, Matrix.mul_zero]
  rintro x ⟨y, rfl⟩
  rw [mem_spectralSubspace, mulVecLin_apply, mulVec_mulVec, hkill, zero_mulVec]

/-- **The stable subspace is the spectral subspace of the open unit disc.** -/
theorem stableSubspace_eq_spectralSubspace :
    stableSubspace A = spectralSubspace A (fun μ => ‖μ‖ < 1) := by
  refine le_antisymm (stableSubspace_le_spectralSubspace norm_lt_one_conj_iff fun _ h => h) ?_
  intro x hx
  -- `x = Ps x + Pa x`, where `Pa x` lies in both spectral subspaces, hence vanishes
  have hPa_anti : aeval A (realCharpolyFactor A fun μ => ¬ ‖μ‖ < 1) * antiProj A = 0 := by
    refine eq_zero_of_complexify_eq_zero ?_
    rw [complexify_mul, complexify_aeval,
      map_realCharpolyFactor A _ (not_conj_iff (fun μ => ‖μ‖ < 1) norm_lt_one_conj_iff),
      ← charpolyAntistable_eq_charpolyFactor, aeval_charpolyAntistable_mul_antiProj]
  have hPs : stabProj A *ᵥ x ∈ spectralSubspace A (fun μ => ‖μ‖ < 1) :=
    stableSubspace_le_spectralSubspace norm_lt_one_conj_iff (fun _ h => h) ⟨x, rfl⟩
  have hsplit : x = stabProj A *ᵥ x + antiProj A *ᵥ x := by
    rw [← add_mulVec, stabProj_add_antiProj, one_mulVec]
  have hPa_mem : antiProj A *ᵥ x ∈ spectralSubspace A (fun μ => ‖μ‖ < 1) := by
    have h : antiProj A *ᵥ x = x - stabProj A *ᵥ x := by
      rw [eq_sub_iff_add_eq, add_comm, ← add_mulVec, stabProj_add_antiProj, one_mulVec]
    rw [h]
    exact Submodule.sub_mem _ hx hPs
  have hPa_mem' : antiProj A *ᵥ x ∈ spectralSubspace A (fun μ => ¬ ‖μ‖ < 1) := by
    rw [mem_spectralSubspace, mulVec_mulVec, hPa_anti, zero_mulVec]
  have hPa_zero : antiProj A *ᵥ x = 0 :=
    (Submodule.disjoint_def.mp (isCompl_spectralSubspace A _ norm_lt_one_conj_iff).disjoint)
      _ hPa_mem hPa_mem'
  rw [hsplit, hPa_zero, add_zero]
  exact ⟨x, rfl⟩

/-! ### Change of coordinates -/

omit [DecidableEq ι] in
/-- **The characteristic polynomial is a similarity invariant**, also between
index types: `χ(T M T⁺) = χ(M)` for a two-sided inverse `T⁺`. -/
theorem charpoly_conj_of_mul_eq_one {ι' K : Type*} [Fintype ι'] [DecidableEq ι'] [DecidableEq ι]
    [Field K] [CharZero K] {T : Matrix ι' ι K} {Tinv : Matrix ι ι' K}
    (hT : Tinv * T = 1) (hT' : T * Tinv = 1) (M : Matrix ι ι K) :
    (T * M * Tinv).charpoly = M.charpoly := by
  -- the two index types have the same size: compare traces of `T T⁺` and `T⁺ T`
  have hcard : Fintype.card ι = Fintype.card ι' := by
    have h := trace_mul_comm T Tinv
    rw [hT, hT', trace_one, trace_one] at h
    exact_mod_cast h.symm
  have h := charpoly_mul_comm' (T * M) Tinv
  rw [show Tinv * (T * M) = M by rw [← Matrix.mul_assoc, hT, Matrix.one_mul], hcard] at h
  exact mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) h

omit [DecidableEq ι] in
/-- **Powers conjugate**: `(T M T⁺)ʲ = T Mʲ T⁺` for a two-sided inverse `T⁺`,
also between index types. -/
lemma pow_conj_of_mul_eq_one {ι' R : Type*} [Fintype ι'] [DecidableEq ι'] [DecidableEq ι]
    [CommRing R] {T : Matrix ι' ι R} {Tinv : Matrix ι ι' R} (hT : Tinv * T = 1)
    (hT' : T * Tinv = 1) (M : Matrix ι ι R) (j : ℕ) :
    (T * M * Tinv) ^ j = T * M ^ j * Tinv := by
  induction j with
  | zero => rw [pow_zero, pow_zero, Matrix.mul_one, hT']
  | succ j ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Tinv T, hT, Matrix.one_mul]

/-- A polynomial in `T M T⁺` is `T p(M) T⁺`. -/
lemma aeval_conj_of_mul_eq_one {ι' : Type*} [Fintype ι'] [DecidableEq ι'] {T : Matrix ι' ι ℝ}
    {Tinv : Matrix ι ι' ℝ} (hT : Tinv * T = 1) (hT' : T * Tinv = 1) (M : Matrix ι ι ℝ)
    (p : ℝ[X]) :
    aeval (T * M * Tinv) p = T * aeval M p * Tinv := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, Matrix.mul_add, Matrix.add_mul]
  | monomial n a =>
    rw [aeval_monomial, aeval_monomial, pow_conj_of_mul_eq_one hT hT',
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul]

include hP in
/-- **Spectral subspaces move with the coordinates**: for a two-sided inverse
`T⁺`, `x` lies in the spectral subspace of `T A T⁺` exactly when `T⁺ x` lies
in that of `A`. -/
theorem mem_spectralSubspace_conj_iff {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    {T : Matrix ι' ι ℝ} {Tinv : Matrix ι ι' ℝ} (hT : Tinv * T = 1) (hT' : T * Tinv = 1)
    (x : ι' → ℝ) :
    x ∈ spectralSubspace (T * A * Tinv) P ↔ Tinv *ᵥ x ∈ spectralSubspace A P := by
  -- the selected factor depends on `A` only through its characteristic polynomial
  have hchar : (complexify (T * A * Tinv)).charpoly = (complexify A).charpoly := by
    rw [complexify_mul, complexify_mul]
    refine charpoly_conj_of_mul_eq_one ?_ ?_ _
    · rw [← complexify_mul, hT, complexify_one]
    · rw [← complexify_mul, hT', complexify_one]
  have hfactor : realCharpolyFactor (T * A * Tinv) P = realCharpolyFactor A P := by
    refine Polynomial.map_injective (f := Complex.ofRealHom) (RingHom.injective _) ?_
    rw [map_realCharpolyFactor _ P hP, map_realCharpolyFactor A P hP]
    unfold charpolyFactor
    rw [hchar]
  rw [mem_spectralSubspace, mem_spectralSubspace, hfactor, aeval_conj_of_mul_eq_one hT hT',
    ← mulVec_mulVec, ← mulVec_mulVec]
  constructor
  · intro h
    have h' := congrArg (Tinv *ᵥ ·) h
    simp only [mulVec_zero] at h'
    rwa [mulVec_mulVec, hT, one_mulVec] at h'
  · intro h
    rw [h, mulVec_zero]

/-- An eigenvalue of `P N P⁺` is an eigenvalue of `N`: an eigenvector `w`
of the former gives the eigenvector `P⁺w` of the latter. -/
lemma spectrum_complexify_conj_subset {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    {P : Matrix ι' ι ℝ} {Pinv : Matrix ι ι' ℝ} (hP : Pinv * P = 1)
    (hP' : P * Pinv = 1) (N : Matrix ι ι ℝ) :
    spectrum ℂ (complexify (P * N * Pinv)) ⊆ spectrum ℂ (complexify N) := by
  intro μ hμ
  obtain ⟨w, hw0, hw⟩ := exists_mulVec_eq_smul_of_mem_spectrum hμ
  have hPPinv : complexify P * complexify Pinv = 1 := by
    rw [← complexify_mul, hP', complexify_one]
  have hPinvP : complexify Pinv * complexify P = 1 := by
    rw [← complexify_mul, hP, complexify_one]
  refine mem_spectrum_of_mulVec_eq_smul (v := complexify Pinv *ᵥ w) ?_ ?_
  · -- `P (P⁺ w) = w ≠ 0`
    intro h0
    apply hw0
    have h1 := congrArg (complexify P *ᵥ ·) h0
    simpa only [mulVec_mulVec, hPPinv, one_mulVec, mulVec_zero] using h1
  · -- `N (P⁺ w) = P⁺ (P N P⁺) w = μ P⁺ w`
    have h1 := congrArg (complexify Pinv *ᵥ ·) hw
    simp only [complexify_mul, mulVec_mulVec, mulVec_smul] at h1
    rw [← h1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPinvP, Matrix.one_mul, mulVec_mulVec]

/-- **Similar matrices have the same spectrum**: `σ(T M T⁺) = σ(M)` for a
two-sided inverse `T⁺`, also between index types. -/
theorem spectrum_complexify_conj {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    {T : Matrix ι' ι ℝ} {Tinv : Matrix ι ι' ℝ} (hT : Tinv * T = 1) (hT' : T * Tinv = 1)
    (M : Matrix ι ι ℝ) :
    spectrum ℂ (complexify (T * M * Tinv)) = spectrum ℂ (complexify M) := by
  refine subset_antisymm (spectrum_complexify_conj_subset hT hT' M) ?_
  have hM : Tinv * (T * M * Tinv) * T = M := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Tinv T, hT, Matrix.one_mul, Matrix.mul_one]
  calc spectrum ℂ (complexify M) = spectrum ℂ (complexify (Tinv * (T * M * Tinv) * T)) := by
        rw [hM]
    _ ⊆ spectrum ℂ (complexify (T * M * Tinv)) := spectrum_complexify_conj_subset hT' hT _

end Real

end Matrix

namespace Matrix

open Polynomial

/-! ### Polynomials of a block-triangular matrix -/

section Blocks

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- **Polynomials of a block upper-triangular matrix**: `p([[A, B], [0, D]])`
is `[[p(A), E], [0, p(D)]]` for some coupling block `E`. -/
theorem exists_aeval_fromBlocks_zero₂₁ (A : Matrix α α ℝ) (B : Matrix α β ℝ) (D : Matrix β β ℝ)
    (p : ℝ[X]) :
    ∃ E : Matrix α β ℝ, aeval (fromBlocks A B 0 D) p = fromBlocks (aeval A p) E 0 (aeval D p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨E, hE⟩ := hp
    obtain ⟨F, hF⟩ := hq
    exact ⟨E + F, by rw [map_add, map_add, map_add, hE, hF, fromBlocks_add, add_zero]⟩
  | monomial n a =>
    -- the powers are block upper-triangular with the powers of the diagonal blocks
    have hpow : ∃ E : Matrix α β ℝ, fromBlocks A B 0 D ^ n = fromBlocks (A ^ n) E 0 (D ^ n) := by
      induction n with
      | zero => exact ⟨0, by rw [pow_zero, pow_zero, pow_zero, fromBlocks_one]⟩
      | succ n ih =>
        obtain ⟨E, hE⟩ := ih
        refine ⟨A ^ n * B + E * D, ?_⟩
        rw [pow_succ, hE, fromBlocks_multiply, pow_succ, pow_succ]
        simp
    obtain ⟨E, hE⟩ := hpow
    refine ⟨a • E, ?_⟩
    simp only [aeval_monomial, hE, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
      Matrix.one_mul, fromBlocks_smul, smul_zero]

/-- **Polynomials of a block-diagonal matrix**: `p(diag(A, D)) = diag(p(A), p(D))`. -/
theorem aeval_fromBlocks_diagonal (A : Matrix α α ℝ) (D : Matrix β β ℝ) (p : ℝ[X]) :
    aeval (fromBlocks A 0 0 D) p = fromBlocks (aeval A p) 0 0 (aeval D p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq, fromBlocks_add, add_zero, add_zero]
  | monomial n a =>
    have hpow : fromBlocks A 0 0 D ^ n = fromBlocks (A ^ n) 0 0 (D ^ n) := by
      induction n with
      | zero => rw [pow_zero, pow_zero, pow_zero, fromBlocks_one]
      | succ n ih =>
        rw [pow_succ, ih, fromBlocks_multiply, pow_succ, pow_succ]
        simp
    simp only [aeval_monomial, hpow, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
      Matrix.one_mul, fromBlocks_smul, smul_zero]

/-- **`p(M)` is injective when no eigenvalue of `M` is a root of `p`**: then
`p` and `χ_M` are coprime, and a Bezout identity `u p + v χ_M = 1` evaluates
to `u(M) p(M) = 1` by Cayley–Hamilton. -/
theorem eq_zero_of_aeval_mulVec_eq_zero {M : Matrix α α ℝ} {p : ℝ[X]}
    (hp : ∀ μ ∈ spectrum ℂ (complexify M), ¬ (p.map Complex.ofRealHom).IsRoot μ)
    {x : α → ℝ} (hx : aeval M p *ᵥ x = 0) : x = 0 := by
  have hcop : IsCoprime p M.charpoly := by
    rw [← isCoprime_map Complex.ofRealHom, ← charpoly_complexify,
      isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := ℂ) ℂ]
    intro μ
    by_cases hμ : μ ∈ spectrum ℂ (complexify M)
    · exact Or.inl (hp μ hμ)
    · exact Or.inr fun h => hμ (mem_spectrum_iff_isRoot_charpoly.mpr h)
  obtain ⟨u, v, huv⟩ := hcop
  have hinv : aeval M u * aeval M p = 1 := by
    have h := congrArg (aeval M) huv
    rwa [map_add, map_mul, map_mul, aeval_self_charpoly, Matrix.mul_zero, add_zero,
      map_one] at h
  calc x = (aeval M u * aeval M p) *ᵥ x := by rw [hinv, one_mulVec]
  _ = 0 := by rw [← mulVec_mulVec, hx, mulVec_zero]

end Blocks

/-! ### The selected factor on blocks -/

section Factor

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  (P : ℂ → Prop) [DecidablePred P] (hP : ∀ μ, P (starRingEnd ℂ μ) ↔ P μ)

include hP in
/-- Every complex root of the real selected factor passes the test. -/
lemma of_isRoot_map_realCharpolyFactor {A : Matrix α α ℝ} {μ : ℂ}
    (h : ((realCharpolyFactor A P).map Complex.ofRealHom).IsRoot μ) : P μ := by
  rw [map_realCharpolyFactor A P hP] at h
  exact of_isRoot_charpolyFactor h

include hP in
/-- **The selected factors divide each other when the characteristic
polynomials do**: `χ_A ∣ χ_M` gives `p_P^A ∣ p_P^M`. -/
theorem realCharpolyFactor_dvd {A : Matrix α α ℝ} {M : Matrix β β ℝ}
    (h : A.charpoly ∣ M.charpoly) : realCharpolyFactor A P ∣ realCharpolyFactor M P := by
  have hmonic : (realCharpolyFactor A P).Monic := by
    rw [← Polynomial.monic_map_iff (f := Complex.ofRealHom), map_realCharpolyFactor A P hP]
    exact charpolyFactor_monic _ _
  rw [← Polynomial.map_dvd_map Complex.ofRealHom Complex.ofReal_injective hmonic,
    map_realCharpolyFactor A P hP, map_realCharpolyFactor M P hP]
  -- the roots of `χ_A` are among those of `χ_M`, with multiplicity
  refine Multiset.prod_dvd_prod_of_le (Multiset.map_le_map (Multiset.filter_le_filter P ?_))
  refine Polynomial.roots.le_of_dvd (complexify M).charpoly_monic.ne_zero ?_
  rw [charpoly_complexify, charpoly_complexify]
  exact Polynomial.map_dvd _ h

variable {P}
variable {A : Matrix α α ℝ} {B : Matrix α β ℝ} {D : Matrix β β ℝ}

include hP in
/-- **The spectral subspace of a block-triangular matrix lies in the first
block** when every eigenvalue of the second diagonal block fails the test:
`p_P(M) x = 0` gives `p_P(D) x₂ = 0`, and `p_P(D)` is injective. -/
theorem spectralSubspace_fromBlocks_inr_eq_zero (hD : ∀ μ ∈ spectrum ℂ (complexify D), ¬ P μ)
    {x : α ⊕ β → ℝ} (hx : x ∈ spectralSubspace (fromBlocks A B 0 D) P) :
    x ∘ Sum.inr = 0 := by
  obtain ⟨E, hE⟩ := exists_aeval_fromBlocks_zero₂₁ A B D
    (realCharpolyFactor (fromBlocks A B 0 D) P)
  rw [mem_spectralSubspace, hE] at hx
  -- the second block of `p_P(M) x = 0`
  have hx₂ : aeval D (realCharpolyFactor (fromBlocks A B 0 D) P) *ᵥ (x ∘ Sum.inr) = 0 := by
    funext i
    have h := congrFun hx (Sum.inr i)
    simpa [fromBlocks_mulVec] using h
  exact eq_zero_of_aeval_mulVec_eq_zero
    (fun μ hμ hroot => hD μ hμ (of_isRoot_map_realCharpolyFactor P hP hroot)) hx₂

include hP in
/-- **The spectral subspace of the first diagonal block lifts**: if
`x₁ ∈ spectralSubspace A P`, then `(x₁, 0)` lies in the spectral subspace of
`[[A, B], [0, D]]`, because `p_P^A` divides `p_P^M`. -/
theorem sumElim_zero_mem_spectralSubspace_fromBlocks {x₁ : α → ℝ}
    (hx : x₁ ∈ spectralSubspace A P) :
    Sum.elim x₁ 0 ∈ spectralSubspace (fromBlocks A B 0 D) P := by
  obtain ⟨q, hq⟩ := realCharpolyFactor_dvd P hP (M := fromBlocks A B 0 D)
    ⟨D.charpoly, charpoly_fromBlocks_zero₂₁ A B D⟩
  obtain ⟨E, hE⟩ := exists_aeval_fromBlocks_zero₂₁ A B D
    (realCharpolyFactor (fromBlocks A B 0 D) P)
  -- `p_P^M(A) x₁ = q(A) p_P^A(A) x₁ = 0`
  have hx₁ : aeval A (realCharpolyFactor (fromBlocks A B 0 D) P) *ᵥ x₁ = 0 := by
    rw [hq, mul_comm, map_mul, ← mulVec_mulVec, mem_spectralSubspace.mp hx, mulVec_zero]
  rw [mem_spectralSubspace, hE]
  funext i
  rcases i with i | i <;> simp [fromBlocks_mulVec, hx₁]

end Factor

/-! ### The dot-product orthogonal complement -/

section Orthogonal

variable {ι : Type*} [Fintype ι]

/-- The **dot-product orthogonal complement** of a subspace `V` of `ι → ℝ`:
the vectors `w` with `v ⬝ w = 0` for every `v ∈ V`. -/
def dotOrthogonal (V : Submodule ℝ (ι → ℝ)) : Submodule ℝ (ι → ℝ) where
  carrier := {w | ∀ v ∈ V, v ⬝ᵥ w = 0}
  add_mem' ha hb v hv := by rw [dotProduct_add, ha v hv, hb v hv, add_zero]
  zero_mem' _ _ := dotProduct_zero _
  smul_mem' c w hw v hv := by rw [dotProduct_smul, hw v hv, smul_zero]

/-- The orthogonal complement of the zero subspace is everything. -/
example : dotOrthogonal (⊥ : Submodule ℝ (Fin 2 → ℝ)) = ⊤ := by
  ext w
  simp only [Submodule.mem_top, iff_true]
  intro v hv
  rw [(Submodule.mem_bot ℝ).mp hv, zero_dotProduct]

/-- **The orthogonal complement is a complement**: `ι → ℝ` with the dot
product is the Euclidean space, where `V ⊕ Vᗮ` is the whole space. -/
theorem isCompl_dotOrthogonal (V : Submodule ℝ (ι → ℝ)) : IsCompl V (dotOrthogonal V) := by
  -- the same vectors, with the dot product as inner product
  set e : (ι → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ ι := (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm
  have hinner : ∀ x y : ι → ℝ, inner ℝ (e x) (e y) = x ⬝ᵥ y := fun x y => by
    change WithLp.ofLp (e y) ⬝ᵥ star (WithLp.ofLp (e x)) = x ⬝ᵥ y
    simp [e, dotProduct_comm]
  set VE := Submodule.map e.toLinearMap V
  have hcompl := (Submodule.orderIsoMapComap e).symm.isCompl (Submodule.isCompl_orthogonal VE)
  simp only [Submodule.orderIsoMapComap_symm_apply] at hcompl
  have hV : Submodule.comap e.toLinearMap VE = V :=
    Submodule.comap_map_eq_of_injective e.injective _
  have hVperp : Submodule.comap e.toLinearMap VEᗮ = dotOrthogonal V := by
    ext w
    rw [Submodule.mem_comap, Submodule.mem_orthogonal]
    constructor
    · intro h v hv
      have hvw := h (e v) (Submodule.mem_map_of_mem hv)
      rwa [LinearEquiv.coe_coe, hinner] at hvw
    · intro h u hu
      obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hu
      change inner ℝ (e v) (e w) = 0
      rw [hinner]
      exact h v hv
  rwa [hV, hVperp] at hcompl

end Orthogonal

/-! ### The block-triangular spectral form -/

section Triangular

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (P : ℂ → Prop)
  [DecidablePred P] (hP : ∀ μ, P (starRingEnd ℂ μ) ↔ P μ)

include hP in
/-- **The real spectral block-triangular form over a complement**: for any
complement `W` of the real spectral subspace `spectralSubspace A P`, a real
change of coordinates adapted to `spectralSubspace A P ⊕ W` brings `A` to
`[[A₁, A₁₂], [0, A₂]]`, where every eigenvalue of `A₁` passes the
conjugation-closed test `P` and every eigenvalue of `A₂` fails it. In these
coordinates `p_P(A₁) = 0` (the first block spans the kernel of `p_P(A)`) and
`p_{¬P}(A₂) = 0` (the range of `p_{¬P}(A)` lies in that kernel). -/
theorem exists_spectral_blockTriangular (W : Submodule ℝ (ι → ℝ))
    (hW : IsCompl (spectralSubspace A P) W) :
    ∃ (m n : ℕ) (T : Matrix (Fin m ⊕ Fin n) ι ℝ) (Tinv : Matrix ι (Fin m ⊕ Fin n) ℝ)
      (A₁ : Matrix (Fin m) (Fin m) ℝ) (A₁₂ : Matrix (Fin m) (Fin n) ℝ)
      (A₂ : Matrix (Fin n) (Fin n) ℝ),
      T * Tinv = 1 ∧ Tinv * T = 1 ∧ T * A * Tinv = fromBlocks A₁ A₁₂ 0 A₂ ∧
      (∀ j, (fun x => Tinv x (Sum.inr j)) ∈ W) ∧
      (∀ μ ∈ spectrum ℂ (complexify A₁), P μ) ∧
      (∀ μ ∈ spectrum ℂ (complexify A₂), ¬ P μ) := by
  classical
  obtain ⟨m, n, T, Tinv, A₁, A₁₂, A₂, hTTinv, hTinvT, htri, hcolV, hcolW, hkillV⟩ :=
    exists_blockTriangular_of_isCompl A hW (fun _ => mulVec_mem_spectralSubspace A P)
  -- a polynomial of the block form is the conjugate of the polynomial of `A`
  have hpoly : ∀ p : ℝ[X], ∃ E, T * aeval A p * Tinv = fromBlocks (aeval A₁ p) E 0 (aeval A₂ p) :=
    fun p => by
      rw [← aeval_conj_of_mul_eq_one hTinvT hTTinv, htri]
      exact exists_aeval_fromBlocks_zero₂₁ A₁ A₁₂ A₂ p
  -- `p_P(A₁) = 0`: the leading columns of `T⁺` lie in `ker p_P(A)`
  have hA₁ : aeval A₁ (realCharpolyFactor A P) = 0 := by
    obtain ⟨E, hE⟩ := hpoly (realCharpolyFactor A P)
    funext i j
    have h := congrFun (congrFun hE (Sum.inl i)) (Sum.inl j)
    rw [conj_apply_eq_mulVec_col, mem_spectralSubspace.mp (hcolV j), mulVec_zero] at h
    simpa using h.symm
  -- `p_{¬P}(A₂) = 0`: `p_P(A) p_{¬P}(A) = χ_A(A) = 0`, so `p_{¬P}(A)` maps into `ker p_P(A)`
  have hA₂ : aeval A₂ (realCharpolyFactor A fun μ => ¬ P μ) = 0 := by
    obtain ⟨E, hE⟩ := hpoly (realCharpolyFactor A fun μ => ¬ P μ)
    have hrange : ∀ y, aeval A (realCharpolyFactor A fun μ => ¬ P μ) *ᵥ y
        ∈ spectralSubspace A P := fun y => by
      rw [mem_spectralSubspace, mulVec_mulVec, ← map_mul, realCharpolyFactor_mul_not A P hP,
        aeval_self_charpoly, zero_mulVec]
    funext i j
    have h := congrFun (congrFun hE (Sum.inr i)) (Sum.inr j)
    rw [conj_apply_eq_mulVec_col, hkillV _ (hrange _) i] at h
    simpa using h.symm
  -- an eigenvalue of a block is a root of the polynomial that kills the block
  have hroot : ∀ {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (Q : ℂ → Prop) [DecidablePred Q],
      (∀ μ, Q (starRingEnd ℂ μ) ↔ Q μ) → aeval M (realCharpolyFactor A Q) = 0 →
      ∀ μ ∈ spectrum ℂ (complexify M), Q μ := by
    intro k M Q _ hQ hM μ hμ
    obtain ⟨w, hw0, hw⟩ := exists_mulVec_eq_smul_of_mem_spectrum hμ
    have h := isRoot_of_aeval_mulVec_eq_zero M hw0 hw
      (p := realCharpolyFactor A Q) (by rw [hM, complexify_zero, zero_mulVec])
    exact of_isRoot_map_realCharpolyFactor Q hQ h
  exact ⟨m, n, T, Tinv, A₁, A₁₂, A₂, hTTinv, hTinvT, htri, hcolW,
    hroot A₁ P hP hA₁, hroot A₂ _ (not_conj_iff P hP) hA₂⟩

end Triangular

end Matrix
