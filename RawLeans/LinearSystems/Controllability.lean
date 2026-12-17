import RawLeans.LinearSystems.Observability

/-!
# Controllability of a finite-dimensional linear system

For the discrete-time linear system `x⁺ = A x + B u`, with
`A : Matrix ι ι K` and `B : Matrix ι κ K`, this file defines the
controllability matrix

  𝒞(A, B) = [ B   A·B   A²·B   ⋯   Aⁿ⁻¹·B ]      (`n = card ι`)

with columns indexed by `Fin (card ι) × κ`, and the reachability predicate
`LinearSystems.IsControllable A B`: every state is reached from the origin in
`card ι` steps.

Main results:

* `isControllable_iff_rank_controllabilityMatrix`: controllability is full row
  rank of the controllability matrix;
* `controllabilityMatrix_transpose` and
  `isControllable_iff_isObservable_transpose`: duality with observability,
  `𝒞(A, B)ᵀ = 𝒪(Aᵀ, Bᵀ)`.
-/

namespace LinearSystems

open Matrix

variable {K : Type*} {ι κ : Type*} [Fintype ι] [DecidableEq ι]

section Semiring

variable [Semiring K]

/-- The controllability matrix of `(A, B)`.

The `(k, j)`-th column is the `j`-th column of `Aᵏ · B`, where `k` ranges
over `0, 1, …, card ι - 1`. -/
def controllabilityMatrix (A : Matrix ι ι K) (B : Matrix ι κ K) :
    Matrix ι (Fin (Fintype.card ι) × κ) K :=
  Matrix.of fun i kj => (A ^ (kj.1 : ℕ) * B) i kj.2

/-- The entry at row `i`, column `(k, j)` of the controllability matrix is the
`(i, j)` entry of `Aᵏ · B`. -/
@[simp]
lemma controllabilityMatrix_apply (A : Matrix ι ι K) (B : Matrix ι κ K)
    (i : ι) (k : Fin (Fintype.card ι)) (j : κ) :
    controllabilityMatrix A B i (k, j) = (A ^ (k : ℕ) * B) i j :=
  rfl

/-- The textbook controllability predicate (reachability): every state can be
reached from the origin in `card ι` steps by some sequence of inputs. -/
def IsControllable [Fintype κ] (A : Matrix ι ι K) (B : Matrix ι κ K) : Prop :=
  ∀ x : ι → K, ∃ u : Fin (Fintype.card ι) → κ → K,
    x = ∑ k : Fin (Fintype.card ι), (A ^ (k : ℕ) * B) *ᵥ u k

end Semiring

section Field

variable [Field K] [Fintype κ]

/-- The matrix-vector product of the controllability matrix is the sum of the
per-power products with curried inputs. -/
private lemma controllabilityMatrix_mulVec_eq_sum (A : Matrix ι ι K) (B : Matrix ι κ K)
    (u : Fin (Fintype.card ι) × κ → K) :
    controllabilityMatrix A B *ᵥ u
      = ∑ k : Fin (Fintype.card ι), (A ^ (k : ℕ) * B) *ᵥ (fun j => u (k, j)) := by
  funext i
  -- stage: expose the matrix-vector product as a single sum over the columns.
  rw [Finset.sum_apply]
  change ∑ kj : Fin (Fintype.card ι) × κ, controllabilityMatrix A B i kj * u kj
        = ∑ k : Fin (Fintype.card ι), ((A ^ (k : ℕ) * B) *ᵥ (fun j => u (k, j))) i
  -- stage: split the product-sum into an outer sum over powers and an inner
  -- sum over input coordinates, which is `(Aᵏ · B) *ᵥ u(k, ·)`.
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [controllabilityMatrix_apply, Matrix.mulVec, dotProduct]

/-- Controllability is surjectivity of the controllability matrix acting
by `*ᵥ`. -/
theorem isControllable_iff_surjective_mulVec_controllabilityMatrix
    (A : Matrix ι ι K) (B : Matrix ι κ K) :
    IsControllable A B ↔ Function.Surjective (controllabilityMatrix A B).mulVec := by
  unfold IsControllable
  constructor
  · -- uncurry the per-step inputs into a single input on the columns
    intro hReachable x
    obtain ⟨uSteps, hxSum⟩ := hReachable x
    refine ⟨fun kj => uSteps kj.1 kj.2, ?_⟩
    rw [controllabilityMatrix_mulVec_eq_sum]
    exact hxSum.symm
  · -- curry the assembled input back into per-step inputs
    intro hSurj x
    obtain ⟨uAssembled, hxAssembled⟩ := hSurj x
    refine ⟨fun k j => uAssembled (k, j), ?_⟩
    rw [← hxAssembled, controllabilityMatrix_mulVec_eq_sum]

/-- Rank form: controllability is equivalent to the controllability matrix
having full row rank. -/
theorem isControllable_iff_rank_controllabilityMatrix
    (A : Matrix ι ι K) (B : Matrix ι κ K) :
    IsControllable A B ↔ (controllabilityMatrix A B).rank = Fintype.card ι :=
  (isControllable_iff_surjective_mulVec_controllabilityMatrix A B).trans
    (Matrix.rank_eq_card_height_iff_surjective_mulVec _).symm

/-! ### Duality with observability -/

omit [Fintype κ] in
/-- The transpose of the controllability matrix is the observability matrix
of the transposed system: `𝒞(A, B)ᵀ = 𝒪(Aᵀ, Bᵀ)`. -/
lemma controllabilityMatrix_transpose (A : Matrix ι ι K) (B : Matrix ι κ K) :
    (controllabilityMatrix A B)ᵀ = observabilityMatrix Aᵀ Bᵀ := by
  ext ki j
  obtain ⟨k, i⟩ := ki
  rw [Matrix.transpose_apply, controllabilityMatrix_apply,
      observabilityMatrix_apply,
      ← Matrix.transpose_pow,
      ← Matrix.transpose_mul,
      Matrix.transpose_apply]

/-- **Duality.** A linear system `(A, B)` is controllable iff the transposed
system `(Aᵀ, Bᵀ)` is observable. -/
theorem isControllable_iff_isObservable_transpose
    (A : Matrix ι ι K) (B : Matrix ι κ K) :
    IsControllable A B ↔ IsObservable Aᵀ Bᵀ := by
  rw [isControllable_iff_rank_controllabilityMatrix,
      isObservable_iff_rank_observabilityMatrix Aᵀ Bᵀ,
      ← controllabilityMatrix_transpose,
      Matrix.rank_transpose]

end Field

/-- The pair `(0, 1)` on a one-dimensional state space is controllable. -/
example : IsControllable (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [isControllable_iff_isObservable_transpose]
  intro x hx
  simpa using hx ⟨0, by simp⟩

end LinearSystems
