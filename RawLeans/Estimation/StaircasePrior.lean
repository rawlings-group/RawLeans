import RawLeans.Estimation.Staircase

/-!
# The prior in staircase coordinates

The prior covariance `Σ₀` read in the orthonormal staircase coordinates
of `(A, G)`, `stairSig = W Σ₀ Wᵀ`, and the quadratic form of its second
(antistable) block.
-/

namespace Estimation

namespace GeneralSystem

open Matrix LinearSystems Filter Module

open scoped Matrix.Norms.Operator RealInnerProductSpace

variable {n m p : ℕ} (S : GeneralSystem n m p)

/-- The prior covariance in staircase coordinates. -/
noncomputable def stairSig :
    Matrix (Fin S.stabDim ⊕ Fin S.uucDim) (Fin S.stabDim ⊕ Fin S.uucDim) ℝ :=
  S.stairW * S.Sig0 * S.stairWᵀ

/-- The staircase prior covariance `W Σ₀ Wᵀ` is positive semidefinite. -/
lemma stairSig_posSemidef : S.stairSig.PosSemidef := by
  have h := S.hSig0.mul_mul_conjTranspose_same S.stairW
  rwa [show S.stairWᴴ = S.stairWᵀ from
    Matrix.conjTranspose_eq_transpose_of_trivial _] at h

private lemma quadForm_elim_zero {k l : ℕ}
    (M : Matrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) ℝ) (v : Fin l → ℝ) :
    quadForm M (Sum.elim 0 v) = quadForm M.toBlocks₂₂ v := by
  unfold quadForm
  simp [dotProduct, Matrix.mulVec, Matrix.toBlocks₂₂,
    Fintype.sum_sum_type]

/-- The second-block quadratic form of the staircase prior, pulled back
to the original coordinates. -/
lemma stairSig₂_quadForm (v₂ : Fin S.uucDim → ℝ) :
    quadForm S.stairSig.toBlocks₂₂ v₂
      = quadForm S.Sig0 (S.stairWᵀ *ᵥ Sum.elim 0 v₂) := by
  rw [quadForm_mulVec, Matrix.transpose_transpose,
    ← quadForm_elim_zero]
  rfl


/-- The columns of `Winv` in the first block are the adapted basis
vectors. -/
lemma stairWinv_col_inl (i : Fin S.stabDim) :
    (fun j => S.stairWinv j (Sum.inl i))
      = S.staircaseBasis (Sum.inl i) := by
  have h1 := LinearMap.toMatrix_mulVec_repr S.staircaseBasis
    (Pi.basisFun ℝ (Fin n)) LinearMap.id (S.staircaseBasis (Sum.inl i))
  rw [LinearMap.id_apply, Basis.repr_self] at h1
  have h2 : ⇑(Finsupp.single (α := Fin S.stabDim ⊕ Fin S.uucDim)
      (Sum.inl i) (1 : ℝ)) = Pi.single (Sum.inl i) 1 := by
    funext j
    rw [Finsupp.single_apply, Pi.single_apply]
    simp [eq_comm]
  rw [h2] at h1
  have h3 : ⇑((Pi.basisFun ℝ (Fin n)).repr
      (S.staircaseBasis (Sum.inl i))) = S.staircaseBasis (Sum.inl i) := by
    funext j
    simp
  rw [h3] at h1
  funext j
  have h5 : (S.stairWinv *ᵥ Pi.single (Sum.inl i) 1) j
      = S.staircaseBasis (Sum.inl i) j := congrFun h1 j
  rw [Matrix.mulVec_single_one] at h5
  exact h5

/-- Second-block coordinates of the transpose intertwiner are injective:
`Wᵀ (0 ⊕ v₂) = 0` forces `v₂ = 0`. -/
lemma transposeW_elim_eq_zero {v₂ : Fin S.uucDim → ℝ}
    (h : S.stairWᵀ *ᵥ Sum.elim 0 v₂ = 0) : v₂ = 0 := by
  have h1 : S.stairWinvᵀ * S.stairWᵀ = 1 := by
    rw [← Matrix.transpose_mul, stairW_mul_stairWinv,
      Matrix.transpose_one]
  have h2 : (Sum.elim 0 v₂ : (Fin S.stabDim ⊕ Fin S.uucDim) → ℝ) = 0 := by
    have h3 := congrArg (fun w => S.stairWinvᵀ *ᵥ w) h
    simpa [Matrix.mulVec_mulVec, h1] using h3
  funext i
  exact congrFun h2 (Sum.inr i)

end GeneralSystem

end Estimation
