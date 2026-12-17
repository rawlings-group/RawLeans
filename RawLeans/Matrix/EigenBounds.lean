import RawLeans.Matrix.Pseudoinverse
import RawLeans.Matrix.QuadFormBounds
import RawLeans.Matrix.SpectralSupport

/-!
# Extreme eigenvalues and Rayleigh bounds

The extreme eigenvalues `eigMin`/`eigMax` of a real symmetric matrix and the
Rayleigh bounds `λ̲(P)‖x‖² ≤ x'Px ≤ λ̄(P)‖x‖²`, with the Euclidean square norm
written as the dot product `‖x‖₂² = x ⬝ᵥ x`; the inverse relation
`λ̲(P⁻¹) = 1/λ̄(P)`; a positive lower constant `eigMinPos`; and the range bound
`x ⬝ᵥ x ≤ λ̄(P)·x'P†x` through the pseudoinverse.
-/

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ}

/-- `λ̄(P)`: the largest eigenvalue (junk `0` for an empty index). -/
noncomputable def eigMax (hP : P.IsHermitian) : ℝ :=
  ⨆ i, hP.eigenvalues i

/-- `λ̲(P)`: the smallest eigenvalue (junk `0` for an empty index). -/
noncomputable def eigMin (hP : P.IsHermitian) : ℝ :=
  ⨅ i, hP.eigenvalues i

/-- `eigMax` and `eigMin` apply to any symmetric matrix, e.g. the identity. -/
noncomputable example : ℝ × ℝ :=
  (eigMax (isHermitian_one : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian),
    eigMin (isHermitian_one : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian))

/-- Every eigenvalue of a symmetric matrix is at least `λ̲(P)`. -/
lemma eigMin_le_eigenvalue (hP : P.IsHermitian) (i : ι) :
    eigMin hP ≤ hP.eigenvalues i :=
  ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) i

/-- Every eigenvalue of a symmetric matrix is at most `λ̄(P)`. -/
lemma eigenvalue_le_eigMax (hP : P.IsHermitian) (i : ι) :
    hP.eigenvalues i ≤ eigMax hP :=
  le_ciSup (Set.Finite.bddAbove (Set.finite_range _)) i

/-- On a nonempty index, `λ̲(P) > 0` for `P > 0`. -/
private lemma eigMin_pos (hP : P.PosDef) (hn : Nonempty ι) : 0 < eigMin hP.1 := by
  have := hn
  have hpos : ∀ i, 0 < hP.1.eigenvalues i := fun i => hP.eigenvalues_pos i
  obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := hP.1.eigenvalues)
  rw [eigMin, ← hi]
  exact hpos i

/-- On a nonempty index, `λ̄(P) ≥ 0` for `P ≥ 0`. -/
private lemma eigMax_nonneg_of_nonempty (hP : P.PosSemidef) (hn : Nonempty ι) :
    0 ≤ eigMax hP.1 := by
  obtain ⟨i⟩ := hn
  exact le_trans (hP.eigenvalues_nonneg i) (eigenvalue_le_eigMax hP.1 i)

/-- **Rayleigh lower bound**: `λ̲(P)‖x‖₂² ≤ x'Px` for symmetric `P`, with
`‖x‖₂² = x ⬝ᵥ x`. -/
theorem eigMin_dotProduct_le_quadForm (hP : P.IsHermitian)
    (x : ι → ℝ) : eigMin hP * (x ⬝ᵥ x) ≤ quadForm P x := by
  -- in the spectral coordinates `c = U*x`: `x'Px = ∑ λᵢ cᵢ²` and `x ⬝ᵥ x = ∑ cᵢ²`
  rw [quadForm, hP.dotProduct_mulVec_eq_sum_eigenvalues, hP.dotProduct_self_eq_sum_sq,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (eigMin_le_eigenvalue hP i) (sq_nonneg _)

/-- **Rayleigh upper bound**: `x'Px ≤ λ̄(P)‖x‖₂²` for symmetric `P`. -/
theorem quadForm_le_eigMax_dotProduct (hP : P.IsHermitian)
    (x : ι → ℝ) : quadForm P x ≤ eigMax hP * (x ⬝ᵥ x) := by
  rw [quadForm, hP.dotProduct_mulVec_eq_sum_eigenvalues, hP.dotProduct_self_eq_sum_sq,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (eigenvalue_le_eigMax hP i) (sq_nonneg _)

/-- **The Rayleigh quotient attains `λ̲(P)`**, at the eigenvector `U e_{i₀}`
of the smallest eigenvalue. -/
theorem exists_unit_quadForm_eq_eigMin (hP : P.IsHermitian) [Nonempty ι] :
    ∃ x : ι → ℝ, x ⬝ᵥ x = 1 ∧ quadForm P x = eigMin hP := by
  obtain ⟨i₀, hi₀⟩ := exists_eq_ciInf_of_finite (f := hP.eigenvalues)
  refine ⟨(hP.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ Pi.single i₀ 1, ?_, ?_⟩
  · rw [hP.dotProduct_self_eq_sum_sq, hP.star_eigenvectorUnitary_mulVec_mulVec]
    simp [Pi.single_apply]
  · rw [quadForm, hP.dotProduct_mulVec_eq_sum_eigenvalues,
      hP.star_eigenvectorUnitary_mulVec_mulVec, eigMin, ← hi₀]
    simp [Pi.single_apply]

/-- The quadratic form of `P⁻¹ = U diag(λ⁻¹) U*` in spectral coordinates, `P > 0`. -/
private lemma spectral_quadForm_inv (hP : P.PosDef) (x : ι → ℝ) :
    quadForm P⁻¹ x = ∑ i, (hP.1.eigenvalues i)⁻¹
      * (star (hP.1.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ x) i ^ 2 := by
  have hPinv : P⁻¹ = (hP.1.eigenvectorUnitary : Matrix ι ι ℝ) *
      diagonal (fun i => (hP.1.eigenvalues i)⁻¹) *
      star (hP.1.eigenvectorUnitary : Matrix ι ι ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    conv_lhs => enter [1]; rw [hP.1.eq_eigenvectorUnitary_mul_diagonal_mul_star]
    have hone : (fun i => hP.1.eigenvalues i * (hP.1.eigenvalues i)⁻¹) = fun _ => (1 : ℝ) :=
      funext fun i => mul_inv_cancel₀ (hP.eigenvalues_pos i).ne'
    rw [hP.1.conj_diagonal_mul_conj_diagonal, hone, diagonal_one, Matrix.mul_one,
      hP.1.eigenvectorUnitary_mul_star_self]
  rw [hPinv]
  exact hP.1.dotProduct_conj_diagonal_mulVec _ x

/-- **`λ̲(P⁻¹) = 1/λ̄(P)`** for `P > 0`. -/
theorem eigMin_inv (hP : P.PosDef) [Nonempty ι] :
    eigMin hP.inv.1 = (eigMax hP.1)⁻¹ := by
  obtain ⟨i₀, hi₀⟩ := exists_eq_ciSup_of_finite (f := hP.1.eigenvalues)
  have hmax : eigMax hP.1 = hP.1.eigenvalues i₀ := by rw [eigMax, ← hi₀]
  have hpos : ∀ i, 0 < hP.1.eigenvalues i := fun i => hP.eigenvalues_pos i
  apply le_antisymm
  · -- the column `U e_{i₀}` has `x'P⁻¹x = λ̄(P)⁻¹` and unit length
    set x : ι → ℝ := (hP.1.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ Pi.single i₀ 1 with hx
    have hx1 : x ⬝ᵥ x = 1 := by
      rw [hx, hP.1.dotProduct_self_eq_sum_sq, hP.1.star_eigenvectorUnitary_mulVec_mulVec]
      simp [Pi.single_apply]
    have hxq : quadForm P⁻¹ x = (eigMax hP.1)⁻¹ := by
      rw [hx, spectral_quadForm_inv hP, hP.1.star_eigenvectorUnitary_mulVec_mulVec, hmax]
      simp [Pi.single_apply]
    have hlow := eigMin_dotProduct_le_quadForm hP.inv.1 x
    rwa [hx1, mul_one, hxq] at hlow
  · -- every unit vector has `x'P⁻¹x ≥ λ̄(P)⁻¹`, in particular the minimizer
    obtain ⟨y, hy1, hyq⟩ := exists_unit_quadForm_eq_eigMin hP.inv.1
    rw [← hyq, spectral_quadForm_inv hP y]
    have hy_spectral := hy1
    rw [hP.1.dotProduct_self_eq_sum_sq y] at hy_spectral
    calc (eigMax hP.1)⁻¹
        = ∑ i, (eigMax hP.1)⁻¹ * (star (hP.1.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ y) i ^ 2 := by
          rw [← Finset.mul_sum, hy_spectral, mul_one]
      _ ≤ ∑ i, (hP.1.eigenvalues i)⁻¹
            * (star (hP.1.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ y) i ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact inv_anti₀ (hpos i) (eigenvalue_le_eigMax hP.1 i)

/-! ### A `PosDef` variant of `eigMin` with positive junk on the empty index

`eigMinPos` returns `1` on the empty index (where `eigMin` would return
its junk `0`) so that `λ̲(P)` can be used uniformly as a positive
constant, without carving out a separate empty-matrix case. Also records
the `Nonempty`-free `PosSemidef.eigMax_nonneg`. -/

/-- The largest eigenvalue of a PSD matrix is nonnegative. -/
lemma PosSemidef.eigMax_nonneg (hP : P.PosSemidef) : 0 ≤ eigMax hP.1 := by
  rcases isEmpty_or_nonempty ι with h | h
  · rw [eigMax, Real.iSup_of_isEmpty]
  · exact eigMax_nonneg_of_nonempty hP h

/-- `λ̲(P)` for `P > 0`, as a positive constant — `1` for the
empty matrix, where every term it multiplies is absent. -/
noncomputable def eigMinPos (hP : P.PosDef) : ℝ :=
  open Classical in if Nonempty ι then eigMin hP.1 else 1

/-- `eigMinPos` applies to any positive definite matrix, e.g. the identity. -/
noncomputable example : ℝ := eigMinPos (PosDef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef)

/-- The constant `eigMinPos` is positive. -/
lemma eigMinPos_pos (hP : P.PosDef) : 0 < eigMinPos hP := by
  unfold eigMinPos
  split_ifs with h
  · exact eigMin_pos hP h
  · exact one_pos

/-! ### The positive constant against the dot product -/

/-- `λ̲(P)|x|₂² ≤ x'Px` for
`P > 0` (`eigMinPos`, so the empty case is covered). -/
theorem eigMinPos_mul_dotProduct_le_quadForm (hP : P.PosDef) (x : ι → ℝ) :
    eigMinPos hP * (x ⬝ᵥ x) ≤ quadForm P x := by
  rcases isEmpty_or_nonempty ι with h | h
  · have hx : x = 0 := Subsingleton.elim _ _
    rw [hx]
    simp [quadForm]
  · simp only [eigMinPos, if_pos h]
    exact eigMin_dotProduct_le_quadForm hP.1 x

/-! ### Range bounds through the pseudoinverse -/

/-- For symmetric psd `P` and `x ∈ ran(P)`, `x ⬝ᵥ x ≤ λ̄(P)·x'P†x`, with `P†`
the spectral pseudoinverse `symmPinv`. -/
theorem PosSemidef.dotProduct_le_eigMax_mul_quadForm_symmPinv (hP : P.PosSemidef)
    {x : ι → ℝ} (hx : ∃ z, x = P *ᵥ z) :
    x ⬝ᵥ x ≤ eigMax hP.1 * quadForm (Matrix.symmPinv hP.1) x := by
  classical
  set α : hP.1.SuppIdx → ℝ := (hP.1.suppEigenvectors)ᵀ *ᵥ x
  have hxα : hP.1.suppEigenvectors *ᵥ α = x :=
    IsHermitian.suppEigenvectors_mulVec_transpose_mulVec_of_mem_range hP.1 hx
  -- x ⬝ᵥ x = α ⬝ᵥ α  (orthonormal support columns)
  have hxx : x ⬝ᵥ x = α ⬝ᵥ α := by
    conv_lhs => rw [← hxα]
    rw [mulVec_dotProduct_eq, Matrix.mulVec_mulVec, IsHermitian.suppEigenvectors_transpose_mul_self,
      Matrix.one_mulVec]
  -- x'P†x = α' Σ̃⁻¹ α
  have hq : quadForm (Matrix.symmPinv hP.1) x = quadForm (hP.1.suppEigenvalueMatrixInv) α := by
    conv_lhs => rw [← hxα]
    exact IsHermitian.quadForm_symmPinv_suppEigenvectors_mulVec hP.1 α
  rw [hxx, hq]
  -- diagonal quadratic forms, term by term
  have hqd : quadForm (hP.1.suppEigenvalueMatrixInv) α
      = ∑ i, (hP.1.eigenvalues i.1)⁻¹ * α i ^ 2 := by
    unfold IsHermitian.suppEigenvalueMatrixInv quadForm
    simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hαα : α ⬝ᵥ α = ∑ i, α i ^ 2 := by
    simp only [dotProduct]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hqd, hαα, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hlpos : 0 < hP.1.eigenvalues i.1 :=
    lt_of_le_of_ne (hP.eigenvalues_nonneg i.1) (Ne.symm i.2)
  have heig_le_max : hP.1.eigenvalues i.1 ≤ eigMax hP.1 :=
    eigenvalue_le_eigMax hP.1 i.1
  have hinv_le : (1:ℝ) ≤ eigMax hP.1 * (hP.1.eigenvalues i.1)⁻¹ := by
    rw [le_mul_inv_iff₀ hlpos, one_mul]
    exact heig_le_max
  nlinarith [sq_nonneg (α i), hinv_le]

/-- On an image, `(Pz) ⬝ᵥ (Pz) ≤ λ̄(P)·z'Pz` (no dimension factor). -/
theorem dotProduct_mulVec_le_eigMax_mul_quadForm (hP : P.PosSemidef) (z : ι → ℝ) :
    (P *ᵥ z) ⬝ᵥ (P *ᵥ z) ≤ eigMax hP.1 * quadForm P z := by
  have hrange := hP.dotProduct_le_eigMax_mul_quadForm_symmPinv ⟨z, rfl⟩
  have hpinv_eq : quadForm (symmPinv hP.1) (P *ᵥ z) = quadForm P z := by
    rw [quadForm_mulVec, (Matrix.isHermitian_iff_isSymm.mp hP.1).eq, self_mul_symmPinv_mul_self]
  rwa [hpinv_eq] at hrange

end Matrix
