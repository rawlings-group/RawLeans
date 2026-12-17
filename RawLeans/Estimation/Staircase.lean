import RawLeans.Estimation.System
import RawLeans.LinearSystems.Staircase

/-!
# The stabilizability staircase of a general system

The staircase of `RawLeans.LinearSystems.Staircase`, applied to the
pair `(A, G)` of a general system (and its output map `C`). An orthonormal
basis adapted to the stabilizable subspace `V₁ = reachable ⊔ stable` turns the
system into the block-triangular stabilizability canonical form, with matrices
indexed by `Fin n₁ ⊕ Fin n₂`. Each name here is the bare-pair construction or
fact at `(S.A, S.G)`.
-/

namespace Estimation

namespace GeneralSystem

open Matrix LinearSystems Module

variable {n m p : ℕ} (S : GeneralSystem n m p)

/-- The stabilizable dimension `n₁`. -/
noncomputable abbrev stabDim : ℕ :=
  Staircase.stabDim S.A S.G

/-- The antistable dimension `n₂`. -/
noncomputable abbrev uucDim : ℕ :=
  Staircase.uucDim S.A S.G

/-- The staircase vectors: the two orthonormal bases pulled back to `ℝⁿ`. -/
noncomputable abbrev stairVec : Fin S.stabDim ⊕ Fin S.uucDim → (Fin n → ℝ) :=
  Staircase.stairVec S.A S.G

/-- **Orthonormality** of the staircase vectors (dot product). -/
lemma stairVec_dot (i j : Fin S.stabDim ⊕ Fin S.uucDim) :
    S.stairVec i ⬝ᵥ S.stairVec j = if i = j then 1 else 0 :=
  Staircase.stairVec_dot S.A S.G i j

/-- **The orthonormal staircase basis** of `ℝⁿ`. -/
noncomputable abbrev staircaseBasis :
    Basis (Fin S.stabDim ⊕ Fin S.uucDim) ℝ (Fin n → ℝ) :=
  Staircase.staircaseBasis S.A S.G

/-- The staircase basis vectors are the staircase vectors `stairVec`. -/
lemma staircaseBasis_apply (i : Fin S.stabDim ⊕ Fin S.uucDim) :
    S.staircaseBasis i = S.stairVec i :=
  Staircase.staircaseBasis_apply S.A S.G i

/-- **Coordinates are dot products** — the orthonormal expansion. -/
lemma staircaseBasis_repr_eq_dot (x : Fin n → ℝ) (i : Fin S.stabDim ⊕ Fin S.uucDim) :
    S.staircaseBasis.repr x i = S.staircaseBasis i ⬝ᵥ x :=
  Staircase.staircaseBasis_repr_eq_dot S.A S.G x i

/-- The first-block basis vectors lie in the stabilizable subspace. -/
lemma staircaseBasis_inl_mem (i : Fin S.stabDim) :
    S.staircaseBasis (Sum.inl i) ∈ S.stabilizableSubspace :=
  Staircase.staircaseBasis_inl_mem S.A S.G i

/-- The staircase form of the dynamics. -/
noncomputable abbrev stairA :
    Matrix (Fin S.stabDim ⊕ Fin S.uucDim) (Fin S.stabDim ⊕ Fin S.uucDim) ℝ :=
  Staircase.stairA S.A S.G

/-- The staircase form of the noise input. -/
noncomputable abbrev stairG :
    Matrix (Fin S.stabDim ⊕ Fin S.uucDim) (Fin m) ℝ :=
  Staircase.stairG S.A S.G

/-- The staircase form of the output map. -/
noncomputable abbrev stairC :
    Matrix (Fin p) (Fin S.stabDim ⊕ Fin S.uucDim) ℝ :=
  Staircase.stairC S.A S.G S.C

/-- Block-triangularity: the `(2,1)` block of the staircase dynamics
vanishes. -/
lemma stairA_toBlocks₂₁ : S.stairA.toBlocks₂₁ = 0 :=
  Staircase.stairA_toBlocks₂₁ S.A S.G

/-- The noise enters only the stabilizable block. -/
lemma stairG_inr_eq_zero (i : Fin S.uucDim) (j : Fin m) :
    S.stairG (Sum.inr i) j = 0 :=
  Staircase.stairG_inr_eq_zero S.A S.G i j

/-- The coordinate map as a matrix: `W x = repr x`. -/
noncomputable abbrev stairW : Matrix (Fin S.stabDim ⊕ Fin S.uucDim) (Fin n) ℝ :=
  Staircase.stairW S.A S.G

/-- Its inverse: back to standard coordinates. -/
noncomputable abbrev stairWinv : Matrix (Fin n) (Fin S.stabDim ⊕ Fin S.uucDim) ℝ :=
  Staircase.stairWinv S.A S.G

/-- `W W⁻¹ = 1`: the coordinate change `W` is invertible with inverse `stairWinv`. -/
lemma stairW_mul_stairWinv : S.stairW * S.stairWinv = 1 :=
  Staircase.stairW_mul_stairWinv S.A S.G

/-- `W⁻¹ W = 1`: the coordinate change `W` is invertible with inverse `stairWinv`. -/
lemma stairWinv_mul_stairW : S.stairWinv * S.stairW = 1 :=
  Staircase.stairWinv_mul_stairW S.A S.G

/-- The staircase state matrix is the conjugate of `A`: `Ã W = W A`. -/
lemma stairA_conj : S.stairA * S.stairW = S.stairW * S.A :=
  Staircase.stairA_conj S.A S.G

/-- The staircase noise matrix is `G̃ = W G`. -/
lemma stairG_eq : S.stairG = S.stairW * S.G :=
  Staircase.stairG_eq S.A S.G

/-- The staircase output matrix is `C̃ = C W⁻¹`. -/
lemma stairC_eq : S.stairC = S.C * S.stairWinv :=
  Staircase.stairC_eq S.A S.G S.C

/-- Action form of the intertwiner: `W` computes staircase
coordinates. -/
lemma stairW_mulVec (x : Fin n → ℝ) :
    S.stairW *ᵥ x = fun i => S.staircaseBasis.repr x i :=
  Staircase.stairW_mulVec S.A S.G x

/-- The rows of `W` are the (orthonormal) staircase vectors: the dual basis
of an orthonormal basis is itself. -/
lemma stairW_row_eq_basis (i : Fin S.stabDim ⊕ Fin S.uucDim) :
    (fun j => S.stairW i j) = S.staircaseBasis i :=
  Staircase.stairW_row_eq_basis S.A S.G i

/-- **Norm-free antistable coordinates**: `‖Wᵀ(0,w)‖₂² = ‖w‖₂²`. -/
lemma transposeW_elim_dot_self (w : Fin S.uucDim → ℝ) :
    (S.stairWᵀ *ᵥ Sum.elim (0 : Fin S.stabDim → ℝ) w)
      ⬝ᵥ (S.stairWᵀ *ᵥ Sum.elim (0 : Fin S.stabDim → ℝ) w) = w ⬝ᵥ w :=
  Staircase.transposeW_elim_dot_self S.A S.G w

/-- Entry form of block triangularity. -/
lemma stairA_inr_inl (i : Fin S.uucDim) (j : Fin S.stabDim) :
    S.stairA (Sum.inr i) (Sum.inl j) = 0 :=
  Staircase.stairA_inr_inl S.A S.G i j

/-- The complexified staircase matrix in block form. -/
lemma stairA_c_blocks :
    complexify S.stairA = Matrix.fromBlocks
      (complexify S.stairA.toBlocks₁₁) (complexify S.stairA.toBlocks₁₂)
      0 (complexify S.stairA.toBlocks₂₂) :=
  Staircase.stairA_c_blocks S.A S.G

/-- The conjugation `Ã W = W A`, over `ℂ`. -/
lemma stairA_c_comm :
    complexify S.stairA * complexify S.stairW
      = complexify S.stairW * complexify S.A :=
  Staircase.stairA_c_comm S.A S.G

/-- Every eigenvalue of the second diagonal block is antistable
(`1 ≤ |μ|`). -/
theorem stairA₂_antistable :
    ∀ μ ∈ spectrum ℂ (complexify S.stairA.toBlocks₂₂), 1 ≤ ‖μ‖ :=
  Staircase.stairA₂_antistable S.A S.G

/-- The noise input restricted to the first block. Stated by its body, which
is definitionally `Staircase.stairG₁ S.A S.G`, so that unfolding it gives the
rows of `S.stairG`. -/
noncomputable abbrev stairG₁ : Matrix (Fin S.stabDim) (Fin m) ℝ :=
  S.stairG.submatrix Sum.inl id

/-- The first staircase block `(A₁, G₁)` is stabilizable. -/
theorem stair_stabilizable :
    IsStabilizable (complexify S.stairA.toBlocks₁₁)
      (complexify S.stairG₁) :=
  Staircase.stair_stabilizable S.A S.G

/-- The pulled-back test vector annihilates the stabilizable
subspace. -/
lemma transposeW_elim_mem_unstableUncontrollableSubspace (v₂ : Fin S.uucDim → ℝ) :
    S.stairWᵀ *ᵥ Sum.elim 0 v₂ ∈ S.unstableUncontrollableSubspace :=
  Staircase.transposeW_elim_mem_unstableUncontrollableSubspace S.A S.G v₂

/-- Membership in the stabilizable subspace is vanishing of the
second-block coordinates. -/
lemma mem_stabilizableSubspace_iff_inr (x : Fin n → ℝ) :
    x ∈ S.stabilizableSubspace ↔ ∀ i, (S.stairW *ᵥ x) (Sum.inr i) = 0 :=
  Staircase.mem_stabilizableSubspace_iff_inr S.A S.G x

/-- The staircase state matrix is the similarity transform `W A W⁻¹`. -/
lemma stairA_eq : S.stairA = S.stairW * S.A * S.stairWinv :=
  Staircase.stairA_eq S.A S.G

end GeneralSystem

end Estimation
