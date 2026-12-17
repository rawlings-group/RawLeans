/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/
import RawLeans.LinearSystems.Reachability
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# The stabilizability staircase of a pair `(A, G)`

An orthonormal basis adapted to the stabilizable subspace
`V₁ = reachable ⊔ stable` of a real pair `(A, G)`, over any finite index type,
turns the pair into the block-triangular stabilizability canonical form, with
matrices indexed by `Fin n₁ ⊕ Fin n₂`:

* `stairA_toBlocks₂₁`, `stairG_inr_eq_zero`: `A` is block upper triangular
  and `G` enters only the first block;
* `stair_stabilizable`: the first block `(A₁, G₁)` is stabilizable;
* `stairA₂_antistable`: every eigenvalue of the second block `A₂` satisfies
  `1 ≤ |μ|`;
* `mem_stabilizableSubspace_iff_inr`: the stabilizable subspace is exactly the
  first block of coordinates.

The coordinate change `stairW` is orthogonal (`stairW_row_eq_basis`). The
structural facts follow by polynomial calculus with the spectral projections.
`Estimation.GeneralSystem` uses this construction for its pair `(A, G)`.
-/

set_option linter.style.header false

namespace LinearSystems

namespace Staircase

open Matrix Filter Module

open scoped Matrix.Norms.Operator RealInnerProductSpace

variable {ι κ π : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype π] [DecidableEq π] (A : Matrix ι ι ℝ) (G : Matrix ι κ ℝ)

/-! ### The orthogonal staircase

The canonical form is *orthogonal*: the stabilizable
subspace `V₁` and its orthogonal complement, each carrying an
orthonormal basis, so that "only the second block participates" is a
norm-free statement. We realize the dot product as the inner product of
`EuclideanSpace ℝ ι` (the `ℓ²` structure on the same vectors),
take `compSub := V₁ᗮ` pulled back, and orthonormal bases of both blocks. -/

/-- `ℝⁿ` with its Euclidean (dot-product) inner product, as a linear
equivalence of the same vectors. -/
private noncomputable def toE : (ι → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ ι :=
  (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm

omit [DecidableEq ι] in
private lemma inner_toE (x y : ι → ℝ) : inner ℝ (toE x) (toE y) = x ⬝ᵥ y := by
  change WithLp.ofLp (toE y) ⬝ᵥ star (WithLp.ofLp (toE x)) = x ⬝ᵥ y
  simp [toE, dotProduct_comm]

private lemma dot_toE_symm (a b : EuclideanSpace ℝ ι) :
    toE.symm a ⬝ᵥ toE.symm b = inner ℝ a b := by
  rw [← inner_toE]
  simp

/-- The stabilizable subspace in the Euclidean structure. -/
private noncomputable def stabE : Submodule ℝ (EuclideanSpace ℝ ι) :=
  Submodule.map (toE (ι := ι)).toLinearMap (stabilizableSubspace A G)

/-- **The orthogonal complement of the stabilizable subspace**, in
`ℝⁿ`: the second block of the canonical form. -/
private noncomputable def compSub : Submodule ℝ (ι → ℝ) :=
  Submodule.comap (toE (ι := ι)).toLinearMap ((stabE A G))ᗮ

omit [DecidableEq κ] in
private lemma mem_stabE_iff (x : ι → ℝ) : toE x ∈ (stabE A G) ↔ x ∈ (stabilizableSubspace A G) := by
  unfold stabE
  rw [Submodule.mem_map_equiv]
  simp

/-- The stabilizable dimension `n₁`. -/
noncomputable def stabDim : ℕ := Module.finrank ℝ (stabilizableSubspace A G)

/-- The antistable dimension `n₂`. -/
noncomputable def uucDim : ℕ := Module.finrank ℝ (compSub A G)

/-- Orthonormal basis of the stabilizable block. -/
private noncomputable def onb₁ : OrthonormalBasis (Fin (stabDim A G)) ℝ (stabE A G) :=
  have finrank_stabE : Module.finrank ℝ (stabE A G) = (stabDim A G) := by
    exact LinearEquiv.finrank_map_eq toE _
  (stdOrthonormalBasis ℝ (stabE A G)).reindex (finCongr finrank_stabE)
/-- Orthonormal basis of the antistable (orthogonal-complement) block. -/
private noncomputable def onb₂ : OrthonormalBasis (Fin (uucDim A G)) ℝ ((stabE A G))ᗮ :=
  have finrank_stabE_orth : Module.finrank ℝ ((stabE A G))ᗮ = (uucDim A G) := by
    unfold uucDim compSub
    rw [Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]
  (stdOrthonormalBasis ℝ ((stabE A G))ᗮ).reindex (finCongr finrank_stabE_orth)
/-- The staircase vectors: the two orthonormal bases pulled back to `ℝⁿ`. -/
noncomputable def stairVec : Fin (stabDim A G) ⊕ Fin (uucDim A G) → (ι → ℝ) :=
  Sum.elim (fun i => toE.symm ((onb₁ A G) i : EuclideanSpace ℝ ι))
    (fun j => toE.symm ((onb₂ A G) j : EuclideanSpace ℝ ι))

private lemma stairVec_inl_mem (i : Fin (stabDim A G)) :
    (stairVec A G) (Sum.inl i) ∈ (stabilizableSubspace A G) := by
  rw [← (mem_stabE_iff A G)]
  simp [stairVec]

omit [DecidableEq κ] in
/-- **Orthonormality** of the staircase vectors (dot product). -/
lemma stairVec_dot (i j : Fin (stabDim A G) ⊕ Fin (uucDim A G)) :
    (stairVec A G) i ⬝ᵥ (stairVec A G) j = if i = j then 1 else 0 := by
  rcases i with i | i <;> rcases j with j | j
  · simp only [stairVec, Sum.elim_inl, dot_toE_symm,
      Sum.inl.injEq]
    exact orthonormal_iff_ite.mp (onb₁ A G).orthonormal i j
  · simp only [stairVec, Sum.elim_inl, Sum.elim_inr, dot_toE_symm, reduceCtorEq,
      if_false]
    exact Submodule.inner_right_of_mem_orthogonal ((onb₁ A G) i).2 ((onb₂ A G) j).2
  · simp only [stairVec, Sum.elim_inl, Sum.elim_inr, dot_toE_symm, reduceCtorEq,
      if_false]
    rw [real_inner_comm]
    exact Submodule.inner_right_of_mem_orthogonal ((onb₁ A G) j).2 ((onb₂ A G) i).2
  · simp only [stairVec, Sum.elim_inr, dot_toE_symm,
      Sum.inr.injEq]
    exact orthonormal_iff_ite.mp (onb₂ A G).orthonormal i j

private lemma stairVec_linearIndependent : LinearIndependent ℝ (stairVec A G) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h := congrArg (fun v => (stairVec A G) j ⬝ᵥ v) hg
  simp only [dotProduct_sum, dotProduct_smul, stairVec_dot, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, dotProduct_zero] at h
  exact h

/-- **The orthonormal staircase basis** of `ℝⁿ`. -/
noncomputable def staircaseBasis :
    Basis (Fin (stabDim A G) ⊕ Fin (uucDim A G)) ℝ (ι → ℝ) :=
  have isCompl_stab_comp : IsCompl (stabilizableSubspace A G) (compSub A G) := by
    -- Push the Euclidean orthogonal complementarity back through `toE`.
    have hCompl_E := Submodule.isCompl_orthogonal
      (K := (stabE A G))
    have hCompl_pulled :=
      (Submodule.orderIsoMapComap (toE (ι := ι))).symm.isCompl hCompl_E
    simp only [Submodule.orderIsoMapComap_symm_apply] at hCompl_pulled
    have hcomap_stabE : Submodule.comap (toE (ι := ι)).toLinearMap (stabE A G)
        = (stabilizableSubspace A G) := by
      unfold stabE
      exact Submodule.comap_map_eq_of_injective (toE (ι := ι)).injective _
    rw [hcomap_stabE] at hCompl_pulled
    exact hCompl_pulled
  have rk1_add_rk2 : (stabDim A G) + (uucDim A G) = Fintype.card ι := by
    have hsum := Submodule.finrank_add_eq_of_isCompl isCompl_stab_comp
    rw [Module.finrank_fintype_fun_eq_card] at hsum
    exact hsum
  Basis.mk (stairVec_linearIndependent A G) (by
    rw [(stairVec_linearIndependent A G).span_eq_top_of_card_eq_finrank' (by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, rk1_add_rk2,
        Module.finrank_fintype_fun_eq_card])])
/-- The staircase basis vectors are the staircase vectors `stairVec`. -/
lemma staircaseBasis_apply (i : Fin (stabDim A G) ⊕ Fin (uucDim A G)) :
    (staircaseBasis A G) i = (stairVec A G) i := by
  unfold staircaseBasis
  rw [Basis.coe_mk]

/-- **Coordinates are dot products** — the orthonormal expansion. -/
lemma staircaseBasis_repr_eq_dot (x : ι → ℝ) (i : Fin (stabDim A G) ⊕ Fin (uucDim A G)) :
    (staircaseBasis A G).repr x i = (staircaseBasis A G) i ⬝ᵥ x := by
  conv_rhs => rw [← (staircaseBasis A G).sum_repr x]
  simp only [dotProduct_sum, dotProduct_smul, staircaseBasis_apply, stairVec_dot,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

/-- Coordinates in the second block vanish on the stabilizable
subspace. -/
private lemma staircaseBasis_repr_inr_eq_zero {x : ι → ℝ}
    (hx : x ∈ (stabilizableSubspace A G)) (i : Fin (uucDim A G)) :
    (staircaseBasis A G).repr x (Sum.inr i) = 0 := by
  have stairVec_inr_mem : ∀ (j : Fin (uucDim A G)), (stairVec A G) (Sum.inr j) ∈ (compSub A G) := by
    intro j
    have honb₂ := ((onb₂ A G) j).2
    unfold compSub
    rw [Submodule.mem_comap]
    simp [stairVec]
  -- `compSub` is the pull-back of `V₁ᗮ`, i.e. dot-orthogonality to `stabilizableSubspace`.
  have mem_compSub_iff : ∀ (v : ι → ℝ),
      v ∈ (compSub A G) ↔ ∀ u ∈ (stabilizableSubspace A G), u ⬝ᵥ v = 0 := by
    intro v
    unfold compSub
    rw [Submodule.mem_comap, Submodule.mem_orthogonal]
    constructor
    · intro hOrth u hu
      have hInner := hOrth (toE u) (((mem_stabE_iff A G) u).mpr hu)
      simp only [LinearEquiv.coe_coe] at hInner
      rwa [inner_toE] at hInner
    · intro hDot w hw
      obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hw
      simp only [LinearEquiv.coe_coe]
      rw [inner_toE]
      exact hDot u hu
  rw [staircaseBasis_repr_eq_dot, staircaseBasis_apply, dotProduct_comm]
  exact (mem_compSub_iff _).mp (stairVec_inr_mem i) x hx

/-- The first-block basis vectors lie in the stabilizable subspace. -/
lemma staircaseBasis_inl_mem (i : Fin (stabDim A G)) :
    (staircaseBasis A G) (Sum.inl i) ∈ (stabilizableSubspace A G) := by
  rw [staircaseBasis_apply]
  exact (stairVec_inl_mem A G) i

/-- The staircase form of the dynamics. -/
noncomputable def stairA :
    Matrix (Fin (stabDim A G) ⊕ Fin (uucDim A G)) (Fin (stabDim A G) ⊕ Fin (uucDim A G)) ℝ :=
  LinearMap.toMatrix (staircaseBasis A G) (staircaseBasis A G) A.mulVecLin

/-- The staircase form of the noise input. -/
noncomputable def stairG :
    Matrix (Fin (stabDim A G) ⊕ Fin (uucDim A G)) κ ℝ :=
  LinearMap.toMatrix (Pi.basisFun ℝ κ) (staircaseBasis A G)
    G.mulVecLin

/-- The staircase form of the output map. -/
noncomputable def stairC (C : Matrix π ι ℝ) :
    Matrix π (Fin (stabDim A G) ⊕ Fin (uucDim A G)) ℝ :=
  LinearMap.toMatrix (staircaseBasis A G) (Pi.basisFun ℝ π)
    C.mulVecLin

/-- Block-triangularity: the `(2,1)` block of the staircase dynamics
vanishes. -/
lemma stairA_toBlocks₂₁ : (stairA A G).toBlocks₂₁ = 0 := by
  funext i j
  change (stairA A G) (Sum.inr i) (Sum.inl j) = 0
  unfold stairA
  rw [LinearMap.toMatrix_apply]
  rw [Matrix.mulVecLin_apply]
  exact (staircaseBasis_repr_inr_eq_zero A G)
    (mulVec_mem_stabilizableSubspace ((staircaseBasis_inl_mem A G) j)) i

/-- The noise enters only the stabilizable block. -/
lemma stairG_inr_eq_zero (i : Fin (uucDim A G)) (j : κ) :
    (stairG A G) (Sum.inr i) j = 0 := by
  unfold stairG
  rw [LinearMap.toMatrix_apply]
  rw [Matrix.mulVecLin_apply]
  refine (staircaseBasis_repr_inr_eq_zero A G) ?_ i
  exact mulVec_mem_stabilizableSubspace_of_input _

/-! ### The matrix-level intertwiner -/

/-- The coordinate map as a matrix: `W x = repr x`. -/
noncomputable def stairW : Matrix (Fin (stabDim A G) ⊕ Fin (uucDim A G)) ι ℝ :=
  LinearMap.toMatrix (Pi.basisFun ℝ ι) (staircaseBasis A G)
    LinearMap.id

/-- Its inverse: back to standard coordinates. -/
noncomputable def stairWinv : Matrix ι (Fin (stabDim A G) ⊕ Fin (uucDim A G)) ℝ :=
  LinearMap.toMatrix (staircaseBasis A G) (Pi.basisFun ℝ ι)
    LinearMap.id

/-- `W W⁻¹ = 1`: the coordinate change `W` is invertible with inverse `stairWinv`. -/
lemma stairW_mul_stairWinv : (stairW A G) * (stairWinv A G) = 1 := by
  unfold stairW stairWinv
  rw [← LinearMap.toMatrix_comp (v₂ := Pi.basisFun ℝ ι),
    LinearMap.id_comp, LinearMap.toMatrix_id]

/-- `W⁻¹ W = 1`: the coordinate change `W` is invertible with inverse `stairWinv`. -/
lemma stairWinv_mul_stairW : (stairWinv A G) * (stairW A G) = 1 := by
  unfold stairW stairWinv
  rw [← LinearMap.toMatrix_comp (v₂ := (staircaseBasis A G)),
    LinearMap.id_comp, LinearMap.toMatrix_id]

private lemma toMatrix_basisFun_mulVecLin {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (M : Matrix α β ℝ) :
    LinearMap.toMatrix (Pi.basisFun ℝ β) (Pi.basisFun ℝ α)
      M.mulVecLin = M := by
  rw [show LinearMap.toMatrix (Pi.basisFun ℝ β)
      (Pi.basisFun ℝ α) = LinearMap.toMatrix' from rfl,
    ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin']

/-- The staircase state matrix is the conjugate of `A`: `Ã W = W A`. -/
lemma stairA_conj : (stairA A G) * (stairW A G) = (stairW A G) * A := by
  -- Both sides equal `toMatrix (basisFun, staircaseBasis) A.mulVecLin`.
  have hlhs : (stairA A G) * (stairW A G)
      = LinearMap.toMatrix (Pi.basisFun ℝ ι) (staircaseBasis A G)
        A.mulVecLin := by
    unfold stairA stairW
    rw [← LinearMap.toMatrix_comp (v₂ := (staircaseBasis A G)),
      LinearMap.comp_id]
  have hrhs : (stairW A G) * A
      = LinearMap.toMatrix (Pi.basisFun ℝ ι) (staircaseBasis A G)
        A.mulVecLin := by
    calc (stairW A G) * A
        = (stairW A G) * LinearMap.toMatrix (Pi.basisFun ℝ ι) (Pi.basisFun ℝ ι)
            A.mulVecLin := by rw [toMatrix_basisFun_mulVecLin]
      _ = _ := by
        unfold stairW
        rw [← LinearMap.toMatrix_comp (v₂ := Pi.basisFun ℝ ι), LinearMap.id_comp]
  rw [hlhs, hrhs]

/-- The staircase noise matrix is `G̃ = W G`. -/
lemma stairG_eq : (stairG A G) = (stairW A G) * G := by
  -- Both sides equal `toMatrix (basisFun, staircaseBasis) G.mulVecLin`.
  have hrhs : (stairW A G) * G
      = LinearMap.toMatrix (Pi.basisFun ℝ κ) (staircaseBasis A G)
        G.mulVecLin := by
    calc (stairW A G) * G
        = (stairW A G) * LinearMap.toMatrix (Pi.basisFun ℝ κ) (Pi.basisFun ℝ ι)
            G.mulVecLin := by rw [toMatrix_basisFun_mulVecLin]
      _ = _ := by
        unfold stairW
        rw [← LinearMap.toMatrix_comp (v₂ := Pi.basisFun ℝ ι), LinearMap.id_comp]
  rw [hrhs]
  rfl

/-- The staircase output matrix is `C̃ = C W⁻¹`. -/
lemma stairC_eq (C : Matrix π ι ℝ) : (stairC A G C) = C * (stairWinv A G) := by
  -- Both sides equal `toMatrix (staircaseBasis, basisFun) C.mulVecLin`.
  have hrhs : C * (stairWinv A G)
      = LinearMap.toMatrix (staircaseBasis A G) (Pi.basisFun ℝ π)
        C.mulVecLin := by
    unfold stairWinv
    conv_lhs => rw [show C = LinearMap.toMatrix (Pi.basisFun ℝ ι)
      (Pi.basisFun ℝ π) C.mulVecLin from
      (toMatrix_basisFun_mulVecLin C).symm]
    rw [← LinearMap.toMatrix_comp (v₂ := Pi.basisFun ℝ ι),
      LinearMap.comp_id]
  rw [hrhs]
  rfl

/-! ### Polynomial calculus across the intertwiner -/

/-- Intertwining passes to polynomials. -/
private lemma aeval_intertwine {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {M' : Matrix α α ℂ}
    {M : Matrix β β ℂ} {Q : Matrix α β ℂ}
    (h : M' * Q = Q * M) (q : Polynomial ℂ) :
    Polynomial.aeval M' q * Q = Q * Polynomial.aeval M q := by
  induction q using Polynomial.induction_on' with
  | add q r hq hr =>
    rw [map_add, map_add, Matrix.add_mul, Matrix.mul_add, hq, hr]
  | monomial d a =>
    have hpow : ∀ j : ℕ, M' ^ j * Q = Q * M ^ j := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        calc M' ^ (j + 1) * Q = M' * (M' ^ j * Q) := by
              rw [pow_succ']
              simp only [Matrix.mul_assoc]
        _ = M' * (Q * M ^ j) := by rw [ih]
        _ = (M' * Q) * M ^ j := by simp only [Matrix.mul_assoc]
        _ = (Q * M) * M ^ j := by rw [h]
        _ = Q * M ^ (j + 1) := by
            rw [pow_succ']
            simp only [Matrix.mul_assoc]
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul]
    rw [hpow]

/-- Polynomials of a block-triangular matrix are block-triangular with
polynomial diagonal blocks. -/
private lemma aeval_fromBlocks_triangular {k l : ℕ}
    (B₁₁ : Matrix (Fin k) (Fin k) ℂ) (B₁₂ : Matrix (Fin k) (Fin l) ℂ)
    (B₂₂ : Matrix (Fin l) (Fin l) ℂ) (q : Polynomial ℂ) :
    ∃ X : Matrix (Fin k) (Fin l) ℂ,
      Polynomial.aeval (Matrix.fromBlocks B₁₁ B₁₂ 0 B₂₂) q
        = Matrix.fromBlocks (Polynomial.aeval B₁₁ q) X 0
            (Polynomial.aeval B₂₂ q) := by
  induction q using Polynomial.induction_on' with
  | add q r hq hr =>
    obtain ⟨X, hX⟩ := hq
    obtain ⟨Y, hY⟩ := hr
    refine ⟨X + Y, ?_⟩
    rw [map_add, map_add, map_add, hX, hY, Matrix.fromBlocks_add,
      add_zero]
  | monomial d a =>
    have hpow : ∀ j : ℕ, ∃ Z : Matrix (Fin k) (Fin l) ℂ,
        Matrix.fromBlocks B₁₁ B₁₂ 0 B₂₂ ^ j
          = Matrix.fromBlocks (B₁₁ ^ j) Z 0 (B₂₂ ^ j) := by
      intro j
      induction j with
      | zero =>
        refine ⟨0, ?_⟩
        rw [pow_zero, pow_zero, pow_zero, ← Matrix.fromBlocks_one]
      | succ j ih =>
        obtain ⟨Z, hZ⟩ := ih
        refine ⟨B₁₁ * Z + B₁₂ * B₂₂ ^ j, ?_⟩
        rw [pow_succ', hZ, pow_succ', pow_succ',
          Matrix.fromBlocks_multiply]
        congr 1 <;> simp
    obtain ⟨Z, hZ⟩ := hpow d
    refine ⟨a • Z, ?_⟩
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mul, Matrix.one_mul]
    rw [hZ]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.fromBlocks]

/-! ### Structural facts of the staircase blocks -/

/-- Action form of the intertwiner: `W` computes staircase
coordinates. -/
lemma stairW_mulVec (x : ι → ℝ) :
    (stairW A G) *ᵥ x = fun i => (staircaseBasis A G).repr x i := by
  have hMulVec := LinearMap.toMatrix_mulVec_repr (Pi.basisFun ℝ ι)
    (staircaseBasis A G) LinearMap.id x
  rw [LinearMap.id_apply] at hMulVec
  have hbasisFun_repr : ⇑((Pi.basisFun ℝ ι).repr x) = x := by
    funext j
    simp
  rw [hbasisFun_repr] at hMulVec
  exact hMulVec

/-! ### Orthonormality: the intertwiner's rows are the basis -/

/-- The rows of `W` are the (orthonormal) staircase vectors: the dual basis
of an orthonormal basis is itself. -/
lemma stairW_row_eq_basis (i : Fin (stabDim A G) ⊕ Fin (uucDim A G)) :
    (fun j => (stairW A G) i j) = (staircaseBasis A G) i := by
  funext j
  have hrepr_col := congrFun ((stairW_mulVec A G) (Pi.single j 1)) i
  rw [Matrix.mulVec_single_one, Matrix.col_apply] at hrepr_col
  rw [hrepr_col, staircaseBasis_repr_eq_dot]
  simp [dotProduct, Pi.single_apply]

/-- **Norm-free antistable coordinates**: `‖Wᵀ(0,w)‖₂² = ‖w‖₂²`. -/
lemma transposeW_elim_dot_self (w : Fin (uucDim A G) → ℝ) :
    ((stairW A G)ᵀ *ᵥ Sum.elim (0 : Fin (stabDim A G) → ℝ) w)
      ⬝ᵥ ((stairW A G)ᵀ *ᵥ Sum.elim (0 : Fin (stabDim A G) → ℝ) w) = w ⬝ᵥ w := by
  have transposeW_elim_eq_sum : ∀ (w : Fin (uucDim A G) → ℝ),
      (stairW A G)ᵀ *ᵥ Sum.elim (0 : Fin (stabDim A G) → ℝ) w =
        ∑ j, w j • (staircaseBasis A G) (Sum.inr j) := by
    intro w
    funext k
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, zero_add, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← congrFun ((stairW_row_eq_basis A G) (Sum.inr j)) k]
    ring
  rw [transposeW_elim_eq_sum]
  simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, staircaseBasis_apply, stairVec_dot, Sum.inr.injEq, mul_ite,
    mul_one, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp [dotProduct]

/-- The transformed stable projection. -/
private noncomputable def stairPs :
    Matrix (Fin (stabDim A G) ⊕ Fin (uucDim A G)) (Fin (stabDim A G) ⊕ Fin (uucDim A G)) ℝ :=
  (stairW A G) * stabProj A * (stairWinv A G)

/-- The transformed antistable projection. -/
private noncomputable def stairPa :
    Matrix (Fin (stabDim A G) ⊕ Fin (uucDim A G)) (Fin (stabDim A G) ⊕ Fin (uucDim A G)) ℝ :=
  (stairW A G) * antiProj A * (stairWinv A G)

/-- Entry form of block triangularity. -/
lemma stairA_inr_inl (i : Fin (uucDim A G)) (j : Fin (stabDim A G)) :
    (stairA A G) (Sum.inr i) (Sum.inl j) = 0 := by
  have h := congrFun (congrFun (stairA_toBlocks₂₁ A G) i) j
  simpa [Matrix.toBlocks₂₁] using h

/-- The complexified staircase matrix in block form. -/
lemma stairA_c_blocks :
    complexify (stairA A G) = Matrix.fromBlocks
      (complexify (stairA A G).toBlocks₁₁) (complexify (stairA A G).toBlocks₁₂)
      0 (complexify (stairA A G).toBlocks₂₂) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.fromBlocks, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
      Matrix.toBlocks₂₂, stairA_inr_inl]

/-- The conjugation `Ã W = W A`, over `ℂ`. -/
lemma stairA_c_comm :
    complexify (stairA A G) * complexify (stairW A G)
      = complexify (stairW A G) * complexify A := by
  rw [← complexify_mul, ← complexify_mul, stairA_conj]

/-- The `inr` rows of the staircase stable projection vanish: `stabProj` lands
in the stabilizable subspace, whose second-block coordinates are zero. -/
private lemma stairPs_inr_row (i : Fin (uucDim A G)) (j : Fin (stabDim A G) ⊕ Fin (uucDim A G)) :
    (stairPs A G) (Sum.inr i) j = 0 := by
  have hPs_col : (stairPs A G) *ᵥ Pi.single j 1
      = (stairW A G) *ᵥ (stabProj A *ᵥ ((stairWinv A G) *ᵥ Pi.single j 1)) := by
    unfold stairPs
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hstab_mem : stabProj A *ᵥ ((stairWinv A G) *ᵥ Pi.single j 1)
      ∈ (stabilizableSubspace A G) :=
    Submodule.mem_sup_right ⟨(stairWinv A G) *ᵥ Pi.single j 1, rfl⟩
  have hentry_zero : ((stairPs A G) *ᵥ Pi.single j 1) (Sum.inr i) = 0 := by
    rw [hPs_col, stairW_mulVec]
    exact (staircaseBasis_repr_inr_eq_zero A G) hstab_mem i
  rw [Matrix.mulVec_single_one] at hentry_zero
  exact hentry_zero

/-- Complexified corollary: applied to any vector, the `inr` block of
`stairPs_c *ᵥ z` vanishes. -/
private lemma stairPs_c_mulVec_inr (z : (Fin (stabDim A G) ⊕ Fin (uucDim A G)) → ℂ)
    (i : Fin (uucDim A G)) : (complexify (stairPs A G) *ᵥ z) (Sum.inr i) = 0 := by
  simp [Matrix.mulVec, dotProduct, (stairPs_inr_row A G)]

/-- Every eigenvalue of the second diagonal block is antistable
(`1 ≤ |μ|`). -/
theorem stairA₂_antistable :
    ∀ μ ∈ spectrum ℂ (complexify (stairA A G).toBlocks₂₂), 1 ≤ ‖μ‖ := by
  have stairPs_add_stairPa : (stairPs A G) + (stairPa A G) = 1 := by
    unfold stairPs stairPa
    rw [← Matrix.add_mul, ← Matrix.mul_add, stabProj_add_antiProj,
      Matrix.mul_one, stairW_mul_stairWinv]
  have stairPa_add_stairPs : (stairPa A G) + (stairPs A G) = 1 := by
    rw [add_comm]; exact stairPs_add_stairPa
  intro μ hμ
  by_contra hlt
  push Not at hlt  -- push negation: `hlt : ‖μ‖ < 1`
  -- stage: extract an eigenvector `v` for `μ` in the second diagonal block.
  have hspec : μ ∈ spectrum ℂ
      (Matrix.toLin' (complexify (stairA A G).toBlocks₂₂)) := by
    rw [Matrix.spectrum_toLin']
    exact hμ
  obtain ⟨v, hv⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr
    hspec).exists_hasEigenvector
  have hAv : complexify (stairA A G).toBlocks₂₂ *ᵥ v = μ • v := by
    have hEig := hv.apply_eq_smul
    rwa [Matrix.toLin'_apply] at hEig
  have hvne : v ≠ 0 := hv.2
  -- stage: lift `v` to the second block of the full space as `y = (0, v)`.
  set y : (Fin (stabDim A G) ⊕ Fin (uucDim A G)) → ℂ := Sum.elim 0 v with hy
  -- stage: `stairPa` fixes the second block of `y`, since `stairPa = 1 - stairPs`
  --        and the `inr` rows of `stairPs` vanish.
  have hPay : ∀ i, (complexify (stairPa A G) *ᵥ y) (Sum.inr i) = v i := by
    intro i
    have hPa_eq_one_sub_Ps : complexify (stairPa A G) = 1 - complexify (stairPs A G) := by
      rw [eq_sub_iff_add_eq, ← complexify_one, ← complexify_add,
        stairPa_add_stairPs]
    rw [hPa_eq_one_sub_Ps, Matrix.sub_mulVec, Pi.sub_apply, Matrix.one_mulVec,
      (stairPs_c_mulVec_inr A G), sub_zero]
    simp [hy]
  -- stage: transfer the identity `charpolyAntistable(A) * antiProj(A) = 0`
  --        through the intertwiner to `charpolyAntistable(stairA) * stairPa = 0`.
  have hann : Polynomial.aeval (complexify (stairA A G))
      (charpolyAntistable (complexify A)) * complexify (stairPa A G) = 0 := by
    have hstairPa_conj : complexify (stairPa A G) = complexify (stairW A G)
        * complexify (antiProj A) * complexify (stairWinv A G) := by
      unfold stairPa
      rw [← complexify_mul, ← complexify_mul]
    rw [hstairPa_conj]
    calc Polynomial.aeval (complexify (stairA A G))
          (charpolyAntistable (complexify A))
          * (complexify (stairW A G) * complexify (antiProj A)
            * complexify (stairWinv A G))
        = (Polynomial.aeval (complexify (stairA A G))
            (charpolyAntistable (complexify A)) * complexify (stairW A G))
          * (complexify (antiProj A) * complexify (stairWinv A G)) := by
          simp only [Matrix.mul_assoc]
      _ = (complexify (stairW A G) * Polynomial.aeval (complexify A)
            (charpolyAntistable (complexify A)))
          * (complexify (antiProj A) * complexify (stairWinv A G)) := by
          rw [aeval_intertwine (stairA_c_comm A G)]
      _ = complexify (stairW A G)
          * ((Polynomial.aeval (complexify A)
              (charpolyAntistable (complexify A)) * complexify (antiProj A))
            * complexify (stairWinv A G)) := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by
          rw [aeval_charpolyAntistable_mul_antiProj, Matrix.zero_mul, Matrix.mul_zero]
  -- stage: apply the annihilator to `y` and restrict to the second block,
  --        using block-triangularity of polynomials in `stairA_c`.
  have hann_on_y : Polynomial.aeval (complexify (stairA A G))
      (charpolyAntistable (complexify A)) *ᵥ (complexify (stairPa A G) *ᵥ y) = 0 := by
    rw [Matrix.mulVec_mulVec, hann, Matrix.zero_mulVec]
  obtain ⟨X, hX⟩ := aeval_fromBlocks_triangular
    (complexify (stairA A G).toBlocks₁₁) (complexify (stairA A G).toBlocks₁₂)
    (complexify (stairA A G).toBlocks₂₂) (charpolyAntistable (complexify A))
  rw [(stairA_c_blocks A G), hX] at hann_on_y
  have hantiPoly_v : Polynomial.aeval (complexify (stairA A G).toBlocks₂₂)
      (charpolyAntistable (complexify A)) *ᵥ v = 0 := by
    funext i
    have hann_inr := congrFun hann_on_y (Sum.inr i)
    rw [Matrix.fromBlocks_mulVec] at hann_inr
    simp only [Sum.elim_inr, Matrix.zero_mulVec,
      Pi.zero_apply, zero_add] at hann_inr
    have hPay_restrict : ((complexify (stairPa A G) *ᵥ y) ∘ Sum.inr) = v := by
      funext k
      exact hPay k
    rw [hPay_restrict] at hann_inr
    exact hann_inr
  -- stage: eigenvalue calculus forces `charpolyAntistable(μ) = 0`, contradicting `‖μ‖ < 1`.
  rw [aeval_mulVec_of_mulVec_eq_smul hAv] at hantiPoly_v
  have hantiPoly_root : Polynomial.eval μ (charpolyAntistable (complexify A)) = 0 := by
    by_contra hne
    exact hvne (by
      rcases smul_eq_zero.mp hantiPoly_v with hval | hv_zero
      · exact absurd hval hne
      · exact hv_zero)
  exact not_norm_lt_one_of_isRoot_charpolyAntistable (Polynomial.IsRoot.def.mpr hantiPoly_root) hlt

/-! ### Stabilizability of the first block -/

private lemma dot_mulVec_transpose {α β : Type*} [Fintype α] [Fintype β]
    (φ : α → ℂ) (M : Matrix α β ℂ) (w : β → ℂ) :
    φ ⬝ᵥ (M *ᵥ w) = (Mᵀ *ᵥ φ) ⬝ᵥ w := by
  rw [Matrix.dotProduct_mulVec]
  congr 1
  rw [← Matrix.transpose_transpose M, Matrix.vecMul_transpose,
    Matrix.transpose_transpose]

/-- The noise input restricted to the first block. -/
noncomputable def stairG₁ : Matrix (Fin (stabDim A G)) κ ℝ :=
  (stairG A G).submatrix Sum.inl id

/-- The complex first-block coordinates of a real vector. -/
private lemma coordsC_eq (x : ι → ℝ) :
    (fun i => ((staircaseBasis A G).repr x (Sum.inl i) : ℂ))
      = fun i => (complexify (stairW A G) *ᵥ complexifyVec x) (Sum.inl i) := by
  funext i
  rw [complexify_mulVec, stairW_mulVec]
  rfl

/-- The first-block pairing functional, as an additive map. -/
private noncomputable def pairAddHom (φ : Fin (stabDim A G) → ℂ) :
    (ι → ℝ) →+ ℂ where
  toFun x := φ ⬝ᵥ fun i => ((staircaseBasis A G).repr x (Sum.inl i) : ℂ)
  map_zero' := by
    simp [dotProduct]
  map_add' x y := by
    simp only [map_add, Finsupp.add_apply, Complex.ofReal_add,
      dotProduct, mul_add]
    rw [Finset.sum_add_distrib]

/-- Left eigenvectors orthogonal to the noise kill each reachability
term. -/
private lemma pair_reach_term {μ : ℂ} {φ : Fin (stabDim A G) → ℂ}
    (hAφ : (complexify (stairA A G).toBlocks₁₁)ᵀ *ᵥ φ = μ • φ)
    (hGφ : (complexify (stairG₁ A G))ᵀ *ᵥ φ = 0)
    (k : ℕ) (u : κ → ℝ) :
    (pairAddHom A G) φ ((A ^ k * G) *ᵥ u) = 0 := by
  -- The intertwiner passes to arbitrary powers of `A`.
  have stairW_mul_pow : ∀ (j : ℕ), (stairW A G) * A ^ j = (stairA A G) ^ j * (stairW A G) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      calc (stairW A G) * A ^ (j + 1)
          = ((stairW A G) * A ^ j) * A := by
            rw [pow_succ, Matrix.mul_assoc]
        _ = (stairA A G) ^ j * ((stairW A G) * A) := by
            rw [ih, Matrix.mul_assoc]
        _ = (stairA A G) ^ j * ((stairA A G) * (stairW A G)) := by
            rw [← stairA_conj]
        _ = (stairA A G) ^ (j + 1) * (stairW A G) := by
            rw [pow_succ, Matrix.mul_assoc]
  -- Powers of `stairA_c` inherit block-triangularity from `stairA_c` itself.
  have stairA_c_pow_blocks : ∀ (k : ℕ),
      ∃ X : Matrix (Fin (stabDim A G)) (Fin (uucDim A G)) ℂ, complexify (stairA A G) ^ k
        = Matrix.fromBlocks (complexify (stairA A G).toBlocks₁₁ ^ k) X 0
          (complexify (stairA A G).toBlocks₂₂ ^ k) := by
    intro k
    obtain ⟨X, hX⟩ := aeval_fromBlocks_triangular
      (complexify (stairA A G).toBlocks₁₁) (complexify (stairA A G).toBlocks₁₂)
      (complexify (stairA A G).toBlocks₂₂) (Polynomial.X ^ k)
    refine ⟨X, ?_⟩
    rw [map_pow, Polynomial.aeval_X] at hX
    rw [(stairA_c_blocks A G), hX, map_pow, map_pow, Polynomial.aeval_X,
      Polynomial.aeval_X]
  -- The noise enters only the first block: `stairG_c *ᵥ u` has `inr` block zero,
  -- while its `inl` block is definitionally `stairG₁_c *ᵥ u`.
  have stairG_c_mulVec_inr : ∀ (u : κ → ℂ) (i : Fin (uucDim A G)),
      (complexify (stairG A G) *ᵥ u) (Sum.inr i) = 0 := by
    intro u i
    simp [Matrix.mulVec, dotProduct, stairG_inr_eq_zero]
  change φ ⬝ᵥ (fun i =>
    ((staircaseBasis A G).repr ((A ^ k * G) *ᵥ u) (Sum.inl i) : ℂ)) = 0
  rw [coordsC_eq]
  -- stage: rewrite `W ·ᵥ (A^k G u)` as `stairA^k ·ᵥ (stairG ·ᵥ u)` after complexifying.
  have hstairW_mul_reach : (stairW A G) * (A ^ k * G) = (stairA A G) ^ k * (stairG A G) := by
    rw [← Matrix.mul_assoc, stairW_mul_pow, Matrix.mul_assoc,
      ← stairG_eq]
  have hreach_coord : complexify (stairW A G) *ᵥ complexifyVec ((A ^ k * G) *ᵥ u)
      = complexify (stairA A G) ^ k
          *ᵥ (complexify (stairG A G) *ᵥ complexifyVec u) := by
    calc complexify (stairW A G) *ᵥ complexifyVec ((A ^ k * G) *ᵥ u)
        = complexify (stairW A G)
            *ᵥ (complexify (A ^ k * G) *ᵥ complexifyVec u) := by
          conv_rhs => rw [complexify_mulVec]
      _ = complexify ((stairW A G) * (A ^ k * G))
            *ᵥ complexifyVec u := by
          rw [Matrix.mulVec_mulVec, ← complexify_mul]
      _ = complexify ((stairA A G) ^ k * (stairG A G)) *ᵥ complexifyVec u := by
          rw [hstairW_mul_reach]
      _ = complexify (stairA A G) ^ k
            *ᵥ (complexify (stairG A G) *ᵥ complexifyVec u) := by
          rw [complexify_mul, complexify_pow, Matrix.mulVec_mulVec]
  simp only [hreach_coord]
  -- stage: collapse to the first block using triangularity and vanishing of `inr` noise.
  obtain ⟨X, hX⟩ := stairA_c_pow_blocks k
  simp only [hX, Matrix.fromBlocks_mulVec, Sum.elim_inl]
  have hg_inr : ((complexify (stairG A G) *ᵥ complexifyVec u) ∘ Sum.inr)
      = (0 : Fin (uucDim A G) → ℂ) :=
    funext fun i => stairG_c_mulVec_inr _ i
  have hg_inl : ((complexify (stairG A G) *ᵥ complexifyVec u) ∘ Sum.inl)
      = complexify (stairG₁ A G) *ᵥ complexifyVec u := rfl
  simp only [hg_inr, hg_inl, Matrix.mulVec_zero, add_zero]
  change φ ⬝ᵥ (complexify (stairA A G).toBlocks₁₁ ^ k
    *ᵥ (complexify (stairG₁ A G) *ᵥ complexifyVec u)) = 0
  -- stage: transpose‐pair with `φ` and use both left-eigenvector hypotheses.
  rw [dot_mulVec_transpose]
  have hAφ_pow := aeval_mulVec_of_mulVec_eq_smul hAφ (Polynomial.X ^ k)
  rw [map_pow, Polynomial.aeval_X, Polynomial.eval_pow,
    Polynomial.eval_X] at hAφ_pow
  rw [Matrix.transpose_pow, hAφ_pow, smul_dotProduct,
    dot_mulVec_transpose, hGφ, zero_dotProduct, smul_zero]

/-- Left eigenvectors at antistable eigenvalues kill the stable
subspace coordinates. -/
private lemma pair_stable {μ : ℂ} {φ : Fin (stabDim A G) → ℂ} (hμ : 1 ≤ ‖μ‖)
    (hAφ : (complexify (stairA A G).toBlocks₁₁)ᵀ *ᵥ φ = μ • φ)
    {s : ι → ℝ} (hs : s ∈ stableSubspace A) :
    (pairAddHom A G) φ s = 0 := by
  change φ ⬝ᵥ (fun i =>
    ((staircaseBasis A G).repr s (Sum.inl i) : ℂ)) = 0
  rw [coordsC_eq]
  set ξ : (Fin (stabDim A G) ⊕ Fin (uucDim A G)) → ℂ :=
    complexify (stairW A G) *ᵥ complexifyVec s with hξ_def
  -- stage: since `s = stabProj A ·ᵥ w`, the stable factor annihilates `s`.
  obtain ⟨w, hw⟩ := hs
  have hstab_annihilates_s : Polynomial.aeval (complexify A)
      (charpolyStable (complexify A)) *ᵥ complexifyVec s = 0 := by
    have hs_as_proj : complexifyVec s
        = complexify (stabProj A) *ᵥ complexifyVec w := by
      rw [← hw, show (stabProj A).mulVecLin w = stabProj A *ᵥ w
        from rfl, ← complexify_mulVec]
    rw [hs_as_proj, Matrix.mulVec_mulVec, aeval_charpolyStable_mul_stabProj,
      Matrix.zero_mulVec]
  -- stage: transfer the annihilation through the intertwiner to `ξ = W_c ·ᵥ s`.
  have hstab_annihilates_ξ : Polynomial.aeval (complexify (stairA A G))
      (charpolyStable (complexify A)) *ᵥ ξ = 0 := by
    rw [hξ_def, Matrix.mulVec_mulVec, aeval_intertwine (stairA_c_comm A G),
      ← Matrix.mulVec_mulVec, hstab_annihilates_s, Matrix.mulVec_zero]
  -- stage: `s` is in `stableSubspace ⊂ stabilizableSubspace`, so its `inr` coordinates vanish.
  have hξ_inr_zero : (ξ ∘ Sum.inr) = 0 := by
    funext i
    change ξ (Sum.inr i) = 0
    have hW_s_inr_zero : ((stairW A G) *ᵥ s) (Sum.inr i) = 0 := by
      rw [stairW_mulVec]
      exact (staircaseBasis_repr_inr_eq_zero A G)
        (Submodule.mem_sup_right ⟨w, hw⟩) i
    rw [hξ_def, complexify_mulVec]
    change (((stairW A G) *ᵥ s) (Sum.inr i) : ℂ) = 0
    rw [hW_s_inr_zero, Complex.ofReal_zero]
  -- stage: restrict the annihilation to the first block via block-triangularity.
  obtain ⟨X, hX⟩ := aeval_fromBlocks_triangular
    (complexify (stairA A G).toBlocks₁₁) (complexify (stairA A G).toBlocks₁₂)
    (complexify (stairA A G).toBlocks₂₂) (charpolyStable (complexify A))
  rw [(stairA_c_blocks A G), hX] at hstab_annihilates_ξ
  have hstab_annihilates_ξ_inl : Polynomial.aeval (complexify (stairA A G).toBlocks₁₁)
      (charpolyStable (complexify A)) *ᵥ (ξ ∘ Sum.inl) = 0 := by
    funext i
    have hann_row := congrFun hstab_annihilates_ξ (Sum.inl i)
    rw [Matrix.fromBlocks_mulVec] at hann_row
    simp only [Sum.elim_inl, Pi.add_apply] at hann_row
    rw [hξ_inr_zero, Matrix.mulVec_zero] at hann_row
    simpa using hann_row
  -- stage: pair with the left eigenvector; `charpolyStable(μ) ≠ 0` since `‖μ‖ ≥ 1`.
  have hpair : φ ⬝ᵥ (Polynomial.aeval (complexify (stairA A G).toBlocks₁₁)
      (charpolyStable (complexify A)) *ᵥ (ξ ∘ Sum.inl)) = 0 := by
    rw [hstab_annihilates_ξ_inl]
    simp [dotProduct]
  rw [dot_mulVec_transpose, aeval_transpose,
    aeval_mulVec_of_mulVec_eq_smul hAφ, smul_dotProduct] at hpair
  have hstabPoly_nonzero : Polynomial.eval μ (charpolyStable (complexify A)) ≠ 0 := by
    intro hroot
    have hnorm_lt := norm_lt_one_of_isRoot_charpolyStable (Polynomial.IsRoot.def.mpr hroot)
    linarith
  rcases smul_eq_zero.mp hpair with hstabPoly_root | hdot_zero
  · exact absurd hstabPoly_root hstabPoly_nonzero
  · exact hdot_zero

/-- The first staircase block `(A₁, G₁)` is stabilizable. -/
theorem stair_stabilizable :
    IsStabilizable (complexify (stairA A G).toBlocks₁₁)
      (complexify (stairG₁ A G)) := by
  intro μ φ hμ hAφ hGφ
  -- stage: `φ` annihilates the whole stabilizable subspace (reach + stable summand-wise).
  have pairAddHom_vanishes_on_stab :
      ∀ x ∈ (stabilizableSubspace A G), (pairAddHom A G) φ x = 0 := by
    intro x hx
    obtain ⟨r, hr, s, hs, hrs⟩ := Submodule.mem_sup.mp hx
    rw [← hrs, map_add]
    have hpair_reach : (pairAddHom A G) φ r = 0 := by
      obtain ⟨us, hus⟩ := hr
      rw [← hus, reachMap_apply, map_sum]
      exact Finset.sum_eq_zero fun j _ => (pair_reach_term A G) hAφ hGφ _ _
    rw [hpair_reach, (pair_stable A G) hμ hAφ hs, add_zero]
  -- stage: evaluate at the first-block basis vector; the coordinate is `φ j`.
  funext j
  have hstab_basis :=
    pairAddHom_vanishes_on_stab ((staircaseBasis A G) (Sum.inl j))
      ((staircaseBasis_inl_mem A G) j)
  have hpair_basis : (pairAddHom A G) φ ((staircaseBasis A G) (Sum.inl j)) = φ j := by
    change φ ⬝ᵥ (fun i => ((staircaseBasis A G).repr
      ((staircaseBasis A G) (Sum.inl j)) (Sum.inl i) : ℂ)) = φ j
    simp [dotProduct, Basis.repr_self, Finsupp.single_apply,
      Sum.inl.injEq, apply_ite (Complex.ofReal)]
  rw [hpair_basis] at hstab_basis
  change φ j = 0
  exact hstab_basis

/-- The pulled-back test vector annihilates the stabilizable
subspace. -/
lemma transposeW_elim_mem_unstableUncontrollableSubspace (v₂ : Fin (uucDim A G) → ℝ) :
    (stairW A G)ᵀ *ᵥ Sum.elim 0 v₂ ∈ (unstableUncontrollableSubspace A G) := by
  intro u hu
  rw [dotProduct_mulVec_eq, Matrix.transpose_transpose, stairW_mulVec]
  simp [dotProduct, Fintype.sum_sum_type,
    (staircaseBasis_repr_inr_eq_zero A G) hu]

/-! ### Second-block coordinates as membership in the stabilizable subspace -/

/-- Membership in the stabilizable subspace is vanishing of the
second-block coordinates. -/
lemma mem_stabilizableSubspace_iff_inr (x : ι → ℝ) :
    x ∈ (stabilizableSubspace A G) ↔ ∀ i, ((stairW A G) *ᵥ x) (Sum.inr i) = 0 := by
  -- Reconstruct `x` from its coordinates; when `inr` coords vanish, only the
  -- first-block basis vectors — all in `stabilizableSubspace` — contribute.
  have mem_of_repr_inr_eq_zero : ∀ {x : ι → ℝ} (hx : ∀ i,
      (staircaseBasis A G).repr x (Sum.inr i) = 0), x ∈ (stabilizableSubspace A G) := by
    intro x hx
    rw [← (staircaseBasis A G).sum_repr x, Fintype.sum_sum_type]
    refine Submodule.add_mem _ ?_ ?_
    · refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      rw [staircaseBasis_apply]
      exact (stairVec_inl_mem A G) i
    · refine Submodule.sum_mem _ fun i _ => ?_
      rw [hx i, zero_smul]
      exact Submodule.zero_mem _
  constructor
  · intro hx i
    rw [stairW_mulVec]
    exact (staircaseBasis_repr_inr_eq_zero A G) hx i
  · intro hx
    refine mem_of_repr_inr_eq_zero fun i => ?_
    have hrepr := hx i
    rw [stairW_mulVec] at hrepr
    exact hrepr

/-- The staircase state matrix is the similarity transform `W A W⁻¹`. -/
lemma stairA_eq : (stairA A G) = (stairW A G) * A * (stairWinv A G) := by
  have h := (stairA_conj A G)
  calc (stairA A G) = (stairA A G) * ((stairW A G) * (stairWinv A G)) := by
        rw [stairW_mul_stairWinv, Matrix.mul_one]
    _ = ((stairA A G) * (stairW A G)) * (stairWinv A G) := by
        rw [Matrix.mul_assoc]
    _ = ((stairW A G) * A) * (stairWinv A G) := by rw [h]
    _ = (stairW A G) * A * (stairWinv A G) := rfl

end Staircase

end LinearSystems
