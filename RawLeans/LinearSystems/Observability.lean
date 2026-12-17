import RawLeans.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Data.Real.Basic

/-!
# Observability of a finite-dimensional linear system

For the discrete-time linear system `x⁺ = A x`, `y = C x`, with
`A : Matrix ι ι K` and `C : Matrix π ι K`, this file defines:

* `LinearSystems.observabilityMatrix A C`, the stacked block-row matrix
      [ C ; C·A ; C·A² ; ⋯ ; C·Aⁿ⁻¹ ]      (`n = card ι`)
  with row index `Fin (card ι) × π` and column index `ι`;
* `LinearSystems.IsObservable A C`, the textbook condition that the only
  state annihilating `C·Aᵏ` for every `k < card ι` is the zero state;
* the unobservable subspace `LinearSystems.unobservableSubspace A C` and its
  `A`-invariance.

Main results:

* `isObservable_iff_injective_mulVec_observabilityMatrix` and
  `isObservable_iff_rank_observabilityMatrix`: observability is injectivity,
  equivalently full column rank, of the observability matrix;
* `mul_pow_mulVec_eq_zero_of_forall_lt_card`: an output that vanishes on a
  window of `card ι` steps vanishes along the whole orbit (Cayley–Hamilton).
-/

namespace LinearSystems

open Matrix

variable {K : Type*} {ι π : Type*} [Fintype ι] [DecidableEq ι]

section Semiring

variable [Semiring K]

/-- The observability matrix of `(A, C)`.

The `(k, i)`-th row is the `i`-th row of `C · Aᵏ`, where `k` ranges over
`0, 1, …, card ι - 1`. -/
def observabilityMatrix (A : Matrix ι ι K) (C : Matrix π ι K) :
    Matrix (Fin (Fintype.card ι) × π) ι K :=
  Matrix.of fun ki j => (C * A ^ (ki.1 : ℕ)) ki.2 j

/-- The textbook observability predicate: the only state for which
`C · Aᵏ` annihilates the state for every power `k < card ι` is the zero
state. -/
def IsObservable (A : Matrix ι ι K) (C : Matrix π ι K) : Prop :=
  ∀ x : ι → K, (∀ k : Fin (Fintype.card ι), (C * A ^ (k : ℕ)) *ᵥ x = 0) → x = 0

/-- Row `(k, i)` of the observability matrix at column `j` is the `(i, j)`
entry of `C · Aᵏ`. -/
@[simp]
lemma observabilityMatrix_apply (A : Matrix ι ι K) (C : Matrix π ι K)
    (k : Fin (Fintype.card ι)) (i : π) (j : ι) :
    observabilityMatrix A C (k, i) j = (C * A ^ (k : ℕ)) i j :=
  rfl

/-- `mulVec` of the observability matrix at row `(k, i)` is the `i`-th
coordinate of `(C · Aᵏ) *ᵥ x`. -/
lemma observabilityMatrix_mulVec_apply (A : Matrix ι ι K) (C : Matrix π ι K)
    (x : ι → K) (k : Fin (Fintype.card ι)) (i : π) :
    (observabilityMatrix A C *ᵥ x) (k, i) = ((C * A ^ (k : ℕ)) *ᵥ x) i :=
  rfl

/-- Observability is triviality of the kernel of the observability matrix. -/
private lemma isObservable_iff_forall_observabilityMatrix_mulVec_eq_zero
    (A : Matrix ι ι K) (C : Matrix π ι K) :
    IsObservable A C ↔ ∀ x : ι → K, observabilityMatrix A C *ᵥ x = 0 → x = 0 := by
  constructor
  · -- Observability implies trivial kernel of `observabilityMatrix`.
    intro hObs x hx
    refine hObs x fun k => funext fun i => ?_
    simpa [observabilityMatrix_mulVec_apply] using congrFun hx (k, i)
  · -- Trivial kernel of `observabilityMatrix` implies observability.
    intro hKer x hx
    refine hKer x (funext fun ki => ?_)
    obtain ⟨k, i⟩ := ki
    rw [observabilityMatrix_mulVec_apply]
    simpa using congrFun (hx k) i

end Semiring

section Field

variable [Field K]

/-- Observability is injectivity of the observability matrix acting by `*ᵥ`. -/
theorem isObservable_iff_injective_mulVec_observabilityMatrix
    (A : Matrix ι ι K) (C : Matrix π ι K) :
    IsObservable A C ↔ Function.Injective (observabilityMatrix A C).mulVec :=
  (isObservable_iff_forall_observabilityMatrix_mulVec_eq_zero A C).trans
    (injective_iff_map_eq_zero (observabilityMatrix A C).mulVecLin).symm

/-- Rank form: observability is equivalent to the observability matrix having
full column rank. -/
theorem isObservable_iff_rank_observabilityMatrix
    (A : Matrix ι ι K) (C : Matrix π ι K) :
    IsObservable A C ↔ (observabilityMatrix A C).rank = Fintype.card ι :=
  (isObservable_iff_injective_mulVec_observabilityMatrix A C).trans
    (Matrix.rank_eq_card_width_iff_injective_mulVec _).symm

/-! ### Cayley–Hamilton window extension

The output on a window of `card ι` steps determines the output on the whole
orbit: `C Aᵏ v = 0` for `k < card ι` gives it for every `k`. -/

/-- If the output vanishes on a window of length `card ι`, it vanishes on
the whole orbit (Cayley–Hamilton). -/
theorem mul_pow_mulVec_eq_zero_of_forall_lt_card
    (A : Matrix ι ι K) (C : Matrix π ι K) {v : ι → K}
    (h : ∀ k < Fintype.card ι, (C * A ^ k) *ᵥ v = 0) :
    ∀ k, (C * A ^ k) *ᵥ v = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases lt_or_ge k (Fintype.card ι) with hk | hk
    · exact h k hk
    · rcases Nat.eq_zero_or_pos (Fintype.card ι) with hd0 | hd0
      · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hd0
        have hv : v = 0 := funext fun i => (IsEmpty.false i).elim
        rw [hv, Matrix.mulVec_zero]
      · have hCH := Matrix.aeval_self_charpoly A
        have hdeg : A.charpoly.natDegree = Fintype.card ι :=
          Matrix.charpoly_natDegree_eq_dim A
        have hAd : A ^ Fintype.card ι
            = -∑ i ∈ Finset.range (Fintype.card ι),
                A.charpoly.coeff i • A ^ i := by
          have h1 := hCH
          rw [Polynomial.aeval_eq_sum_range, hdeg, Finset.sum_range_succ] at h1
          have hmonic : A.charpoly.coeff (Fintype.card ι) = 1 := by
            have hL := A.charpoly_monic
            rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg] at hL
            exact hL
          rw [hmonic, one_smul] at h1
          exact eq_neg_of_add_eq_zero_right h1
        have hsplit : C * A ^ k
            = C * A ^ (k - Fintype.card ι) * A ^ Fintype.card ι := by
          rw [Matrix.mul_assoc, ← pow_add]
          congr 2
          omega
        rw [hsplit, hAd, Matrix.mul_neg, Matrix.neg_mulVec, neg_eq_zero,
          Matrix.mul_sum, Matrix.sum_mulVec]
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [Matrix.mul_smul, Matrix.smul_mulVec]
        have heq : C * A ^ (k - Fintype.card ι) * A ^ i
            = C * A ^ (k - Fintype.card ι + i) := by
          rw [Matrix.mul_assoc, ← pow_add]
        rw [heq, ih (k - Fintype.card ι + i) (by omega), smul_zero]

/-! ### The unobservable subspace -/

/-- The unobservable subspace of `(A, C)`: the states that the output
`C · Aᵏ` does not distinguish from zero for any `k < card ι`. -/
def unobservableSubspace (A : Matrix ι ι K) (C : Matrix π ι K) :
    Submodule K (ι → K) :=
  ⨅ k : Fin (Fintype.card ι), LinearMap.ker (C * A ^ (k : ℕ)).mulVecLin

/-- Membership in the unobservable subspace. -/
lemma mem_unobservableSubspace_iff {A : Matrix ι ι K} {C : Matrix π ι K}
    (v : ι → K) :
    v ∈ unobservableSubspace A C
      ↔ ∀ k : Fin (Fintype.card ι), (C * A ^ (k : ℕ)) *ᵥ v = 0 := by
  simp [unobservableSubspace, Submodule.mem_iInf, LinearMap.mem_ker]

/-- The unobservable subspace is trivial exactly when the system is
observable. -/
theorem unobservableSubspace_eq_bot_iff_isObservable
    (A : Matrix ι ι K) (C : Matrix π ι K) :
    unobservableSubspace A C = ⊥ ↔ IsObservable A C := by
  rw [Submodule.eq_bot_iff]
  unfold IsObservable
  refine ⟨fun h v hv => ?_, fun h v hv => ?_⟩
  · exact h v ((mem_unobservableSubspace_iff v).mpr hv)
  · exact h v ((mem_unobservableSubspace_iff v).mp hv)

/-- The unobservable subspace is `A`-invariant: by Cayley–Hamilton
(`mul_pow_mulVec_eq_zero_of_forall_lt_card`) the output of an unobservable
state vanishes along the whole orbit, in particular at the power `k + 1`. -/
lemma mulVec_mem_unobservableSubspace {A : Matrix ι ι K} {C : Matrix π ι K}
    {v : ι → K} (hv : v ∈ unobservableSubspace A C) :
    A *ᵥ v ∈ unobservableSubspace A C := by
  rw [mem_unobservableSubspace_iff] at hv ⊢
  have horbit := mul_pow_mulVec_eq_zero_of_forall_lt_card A C fun k hk => hv ⟨k, hk⟩
  intro k
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, ← pow_succ]
  exact horbit (k + 1)

end Field

/-- The pair `(0, 1)` on a one-dimensional state space is observable. -/
example : IsObservable (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  intro x hx
  simpa using hx ⟨0, by simp⟩

end LinearSystems
