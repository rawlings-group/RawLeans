import RawLeans.LinearSystems.Controllability
import RawLeans.Matrix.Recurrence
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# The Hautus (PBH) tests

For a finite-dimensional linear system over an algebraically closed field `K`
(for example `ℂ`):

* `isObservable_iff_hautus`: `(A, C)` is observable iff the Hautus block
  `[μI - A; C]` has trivial kernel for every `μ ∈ K`;
* `isControllable_iff_hautus`: `(A, B)` is controllable iff the Hautus block
  `[μI - A | B]` has full row rank for every `μ ∈ K`.

The failure direction extracts an eigenvector of `A` from the (`A`-invariant)
unobservable subspace; the converse iterates the eigenvector equation. The
controllability test follows by duality.
-/

namespace LinearSystems

open Matrix

variable {K : Type*} [Field K] {ι π κ : Type*} [Fintype ι] [DecidableEq ι]

/-- The Hautus observability matrix at `μ`, `[μ • 1 - A; C]`. -/
def hautusObservabilityMatrix (A : Matrix ι ι K) (C : Matrix π ι K) (μ : K) :
    Matrix (ι ⊕ π) ι K :=
  Matrix.fromRows (μ • (1 : Matrix ι ι K) - A) C

/-- A vector `v` is in the kernel of `[μI - A; C]` iff `A v = μ v` and
`C v = 0`. -/
lemma hautusObservabilityMatrix_mulVec_eq_zero_iff
    (A : Matrix ι ι K) (C : Matrix π ι K) (μ : K) (v : ι → K) :
    hautusObservabilityMatrix A C μ *ᵥ v = 0 ↔ A *ᵥ v = μ • v ∧ C *ᵥ v = 0 := by
  unfold hautusObservabilityMatrix
  rw [Matrix.fromRows_mulVec]
  -- The block-row equation splits into a top row `(μI - A) v = 0` and
  -- a bottom row `C v = 0`.
  constructor
  · intro hblock
    have h_eig_row : (μ • (1 : Matrix ι ι K) - A) *ᵥ v = 0 := by
      funext i
      simpa using congrFun hblock (Sum.inl i)
    have h_C_row : C *ᵥ v = 0 := by
      funext j
      simpa using congrFun hblock (Sum.inr j)
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h_eig_row
    exact ⟨(sub_eq_zero.mp h_eig_row).symm, h_C_row⟩
  · rintro ⟨hAv, hCv⟩
    funext x
    cases x with
    | inl i =>
      simp only [Sum.elim_inl, Pi.zero_apply]
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hAv]
      simp
    | inr j =>
      simp only [Sum.elim_inr, Pi.zero_apply]
      simpa using congrFun hCv j

/-- If the unobservable subspace is non-trivial, it contains an eigenvector
of `A`, which `C` annihilates. -/
private theorem exists_eigenvector_of_unobservableSubspace_ne_bot [IsAlgClosed K]
    (A : Matrix ι ι K) (C : Matrix π ι K) (h : unobservableSubspace A C ≠ ⊥) :
    ∃ μ : K, ∃ v : ι → K, v ≠ 0 ∧ A *ᵥ v = μ • v ∧ C *ᵥ v = 0 := by
  have : Nontrivial (unobservableSubspace A C) :=
    (Submodule.nontrivial_iff_ne_bot).mpr h
  -- stage: a nontrivial unobservable subspace forces `0 < card ι`.
  have hn_pos : 0 < Fintype.card ι := by
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with hn | hn
    · exfalso
      apply h
      have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hn
      rw [Submodule.eq_bot_iff]
      intro v _
      exact Subsingleton.elim _ _
    · exact hn
  -- stage: restrict `A.mulVecLin` to the `A`-invariant unobservable subspace
  -- and take an eigenvector there (`K` is algebraically closed).
  let A_res : Module.End K (unobservableSubspace A C) :=
    A.mulVecLin.restrict (fun _ hw => mulVec_mem_unobservableSubspace hw)
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue A_res
  obtain ⟨w, hw⟩ := hμ.exists_hasEigenvector
  refine ⟨μ, w.val, ?_, ?_, ?_⟩
  · -- The eigenvector is nonzero in the ambient space.
    intro hzero
    exact hw.2 (Subtype.ext hzero)
  · -- Lift the eigenvalue equation from the subspace to the ambient space.
    have heig_sub : A_res w = μ • w := hw.apply_eq_smul
    exact congrArg Subtype.val heig_sub
  · -- Membership at the power `k = 0` gives `C *ᵥ w = 0`.
    have hmem : w.val ∈ unobservableSubspace A C := w.2
    rw [mem_unobservableSubspace_iff] at hmem
    have hC_at_zero := hmem ⟨0, hn_pos⟩
    rw [show ((⟨0, hn_pos⟩ : Fin (Fintype.card ι)) : ℕ) = 0 from rfl,
        pow_zero, Matrix.mul_one] at hC_at_zero
    exact hC_at_zero

/-- **Failure direction of the observability test.** A non-observable system
has a Hautus failure: some `μ` and `v ≠ 0` with `[μI - A; C] v = 0`. -/
theorem exists_hautus_failure_of_not_isObservable [IsAlgClosed K]
    (A : Matrix ι ι K) (C : Matrix π ι K) (h : ¬ IsObservable A C) :
    ∃ μ : K, ∃ v : ι → K, v ≠ 0 ∧ hautusObservabilityMatrix A C μ *ᵥ v = 0 := by
  have hN : unobservableSubspace A C ≠ ⊥ := fun hbot =>
    h ((unobservableSubspace_eq_bot_iff_isObservable A C).mp hbot)
  obtain ⟨μ, v, hne, hAv, hCv⟩ :=
    exists_eigenvector_of_unobservableSubspace_ne_bot A C hN
  exact ⟨μ, v, hne, (hautusObservabilityMatrix_mulVec_eq_zero_iff A C μ v).mpr ⟨hAv, hCv⟩⟩

/-- **Converse direction of the observability test.** A Hautus failure at any
`μ` with witness `v ≠ 0` shows that the system is not observable. -/
theorem not_isObservable_of_hautus_failure
    (A : Matrix ι ι K) (C : Matrix π ι K)
    (μ : K) (v : ι → K) (hv : v ≠ 0)
    (h : hautusObservabilityMatrix A C μ *ᵥ v = 0) :
    ¬ IsObservable A C := by
  rw [hautusObservabilityMatrix_mulVec_eq_zero_iff] at h
  obtain ⟨hAv, hCv⟩ := h
  -- stage: `C Aᵏ v = μᵏ (C v) = 0`, so `v` witnesses non-observability.
  intro hObs
  apply hv
  apply hObs
  intro k
  rw [← Matrix.mulVec_mulVec, Matrix.pow_mulVec_eq_pow_smul_of_mulVec_eq_smul hAv,
    Matrix.mulVec_smul, hCv, smul_zero]

/-- **The Hautus observability test.** Over an algebraically closed field,
`(A, C)` is observable iff the Hautus block `[μI - A; C]` has trivial kernel
for every `μ`. -/
theorem isObservable_iff_hautus [IsAlgClosed K]
    (A : Matrix ι ι K) (C : Matrix π ι K) :
    IsObservable A C
      ↔ ∀ μ : K, LinearMap.ker (hautusObservabilityMatrix A C μ).mulVecLin = ⊥ := by
  constructor
  · intro hObs μ
    rw [Matrix.ker_mulVecLin_eq_bot_iff]
    intro v hker
    by_contra hv
    exact not_isObservable_of_hautus_failure A C μ v hv hker hObs
  · intro hHautus
    by_contra hNotObs
    obtain ⟨μ, v, hv, hker⟩ := exists_hautus_failure_of_not_isObservable A C hNotObs
    have hμ := hHautus μ
    rw [Matrix.ker_mulVecLin_eq_bot_iff] at hμ
    exact hv (hμ v hker)

/-! ### The controllability test, by duality -/

/-- The Hautus controllability matrix at `μ`, `[μI - A | B]`. -/
def hautusControllabilityMatrix (A : Matrix ι ι K) (B : Matrix ι κ K) (μ : K) :
    Matrix ι (ι ⊕ κ) K :=
  Matrix.fromCols (μ • (1 : Matrix ι ι K) - A) B

omit [Fintype ι] in
/-- The transpose of the Hautus controllability matrix is the Hautus
observability matrix of the transposed system. -/
lemma hautusControllabilityMatrix_transpose (A : Matrix ι ι K) (B : Matrix ι κ K) (μ : K) :
    (hautusControllabilityMatrix A B μ)ᵀ = hautusObservabilityMatrix Aᵀ Bᵀ μ := by
  unfold hautusControllabilityMatrix hautusObservabilityMatrix
  rw [Matrix.transpose_fromCols, Matrix.transpose_sub,
      Matrix.transpose_smul, Matrix.transpose_one]

/-- **The Hautus controllability test.** Over an algebraically closed field,
`(A, B)` is controllable iff the Hautus block `[μI - A | B]` has full row rank
for every `μ`. -/
theorem isControllable_iff_hautus [IsAlgClosed K] [Fintype κ]
    (A : Matrix ι ι K) (B : Matrix ι κ K) :
    IsControllable A B
      ↔ ∀ μ : K, (hautusControllabilityMatrix A B μ).rank = Fintype.card ι := by
  rw [isControllable_iff_isObservable_transpose, isObservable_iff_hautus]
  refine forall_congr' fun μ => ?_
  rw [LinearMap.ker_eq_bot, Matrix.coe_mulVecLin,
      ← Matrix.rank_eq_card_width_iff_injective_mulVec,
      ← hautusControllabilityMatrix_transpose,
      Matrix.rank_transpose]

end LinearSystems
