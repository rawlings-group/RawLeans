/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/
import RawLeans.Matrix.EigenBounds
import RawLeans.Matrix.SumBlocks
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The Euclidean norm `‖·‖₂` and the spectral norm

The Euclidean norm `‖x‖₂ = √(x'x)` of a real vector and the induced operator
norm `‖M‖₂ = sup_{x≠0} ‖Mx‖₂/‖x‖₂ = √λ̄(MM')` of a real matrix. Mathlib's `‖·‖`
on `ι → ℝ` is the sup norm, so the two are written out here:
`norm₂ x = √(x ⬝ᵥ x)` and `opNorm₂ M = √(eigMax (M * Mᵀ))`, with
`‖Mx‖₂ ≤ ‖M‖₂‖x‖₂`, `‖M‖₂² ≤ Σ_j ‖Mе_j‖₂²` (the Frobenius bound), Cauchy–Schwarz,
and the comparison with the sup norm (`‖x‖∞ ≤ ‖x‖₂ ≤ √|ι|·‖x‖∞`). The last
section gives the same norms for complex vectors and matrices (`cnorm₂`,
`opNormC`).

The final sections add the algebra of the two norms:

* `Matrix.norm₂_add_le`: the triangle inequality (`Matrix.norm₂_sum_le` for
  finite sums, `Matrix.norm₂_sub_le` for a difference), and the block bounds
  `Matrix.norm₂_sumElim_sq`, `Matrix.norm₂_blk₁_le`, `Matrix.norm₂_blk₂_le`;
* `Matrix.exists_unit_quadForm_eq_eigMax`: the Rayleigh quotient attains `λ̄`;
* `Matrix.opNorm₂_le_of_forall`: the spectral norm is the least constant `c`
  with `‖Mx‖₂ ≤ c‖x‖₂`, from which the operator algebra follows:
  `Matrix.opNorm₂_transpose`, `Matrix.opNorm₂_mul_le`, `Matrix.opNorm₂_add_le`,
  `Matrix.opNorm₂_neg`, `Matrix.opNorm₂_sum_le`, and the comparison
  `Matrix.opNorm₂_le_sqrt_card_mul_linfty` with the `ℓ∞` operator norm;
* `Matrix.quadForm_le_opNorm₂_mul_sq`: `x'Mx ≤ ‖M‖₂‖x‖₂²`;
* `Matrix.IsHermitian.eigMax_le_opNorm₂` and
  `Matrix.PosSemidef.dotProduct_le_opNorm₂_mul_quadForm_symmPinv`: on the range
  of a PSD `P`, `‖x‖₂² ≤ ‖P‖₂ · x'P†x`.
-/

namespace Matrix

open Filter Topology

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ### The Euclidean norm -/

/-- The Euclidean norm `‖x‖₂ = √(x ⬝ᵥ x)` of a real vector. -/
noncomputable def norm₂ (x : ι → ℝ) : ℝ := Real.sqrt (x ⬝ᵥ x)

/-- The Euclidean norm is nonnegative. -/
lemma norm₂_nonneg (x : ι → ℝ) : 0 ≤ norm₂ x := Real.sqrt_nonneg _

/-- The square of the Euclidean norm is the dot product: `‖x‖₂² = x'x`. -/
lemma norm₂_sq (x : ι → ℝ) : norm₂ x ^ 2 = x ⬝ᵥ x :=
  Real.sq_sqrt (dotProduct_self_star_nonneg x)

/-- `‖x‖₂ · ‖x‖₂ = x'x`. -/
lemma norm₂_mul_self (x : ι → ℝ) : norm₂ x * norm₂ x = x ⬝ᵥ x :=
  Real.mul_self_sqrt (dotProduct_self_star_nonneg x)

/-- The zero vector has Euclidean norm zero. -/
@[simp] lemma norm₂_zero : norm₂ (0 : ι → ℝ) = 0 := by
  simp [norm₂]

/-- The Euclidean norm vanishes exactly at the zero vector. -/
lemma norm₂_eq_zero_iff {x : ι → ℝ} : norm₂ x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hdot_nonpos : x ⬝ᵥ x ≤ 0 := Real.sqrt_eq_zero'.mp h
    exact dotProduct_self_eq_zero.mp (le_antisymm hdot_nonpos (dotProduct_self_star_nonneg x))
  · rintro rfl
    exact norm₂_zero

/-- The Euclidean norm is positive exactly at nonzero vectors. -/
lemma norm₂_pos_iff {x : ι → ℝ} : 0 < norm₂ x ↔ x ≠ 0 := by
  constructor
  · intro h hx
    rw [hx, norm₂_zero] at h
    exact lt_irrefl _ h
  · intro hx
    exact lt_of_le_of_ne (norm₂_nonneg x) fun h => hx (norm₂_eq_zero_iff.mp h.symm)

/-- Absolute homogeneity: `‖c x‖₂ = |c| ‖x‖₂`. -/
lemma norm₂_smul (c : ℝ) (x : ι → ℝ) : norm₂ (c • x) = |c| * norm₂ x := by
  unfold norm₂
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self_eq_abs]

/-- Cauchy–Schwarz: `|x'y| ≤ ‖x‖₂‖y‖₂`. -/
lemma abs_dotProduct_le_norm₂_mul_norm₂ (x y : ι → ℝ) :
    |x ⬝ᵥ y| ≤ norm₂ x * norm₂ y := by
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  have hsq_le : (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
    simpa [dotProduct, sq] using hCS
  calc |x ⬝ᵥ y| = Real.sqrt ((x ⬝ᵥ y) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((x ⬝ᵥ x) * (y ⬝ᵥ y)) := Real.sqrt_le_sqrt hsq_le
    _ = norm₂ x * norm₂ y := by
        rw [Real.sqrt_mul (show 0 ≤ x ⬝ᵥ x from dotProduct_self_star_nonneg x)]
        rfl

/-- A Gram term is a squared Euclidean norm: `x'(MᵀM)x = ‖Mx‖₂²`. -/
lemma quadForm_transpose_mul_self (M : Matrix κ ι ℝ) (x : ι → ℝ) :
    quadForm (Mᵀ * M) x = norm₂ (M *ᵥ x) ^ 2 := by
  rw [norm₂_sq, quadForm, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

/-- One-sided Cauchy–Schwarz: `x'y ≤ ‖x‖₂‖y‖₂`. -/
lemma dotProduct_le_norm₂_mul_norm₂ (x y : ι → ℝ) :
    x ⬝ᵥ y ≤ norm₂ x * norm₂ y :=
  (le_abs_self _).trans (abs_dotProduct_le_norm₂_mul_norm₂ x y)

/-- `‖x‖₂ = ‖y‖₂` when `x'x = y'y`. -/
lemma norm₂_eq_of_dotProduct_eq {x : ι → ℝ} {y : κ → ℝ} (h : x ⬝ᵥ x = y ⬝ᵥ y) :
    norm₂ x = norm₂ y := by
  unfold norm₂
  rw [h]

/-! ### Comparison with the sup norm -/

/-- `‖x‖∞ ≤ ‖x‖₂`. -/
lemma norm_le_norm₂ (x : ι → ℝ) : ‖x‖ ≤ norm₂ x := by
  calc ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
    _ ≤ Real.sqrt (x ⬝ᵥ x) := Real.sqrt_le_sqrt (sq_norm_le_dotProduct_self x)

/-- `‖x‖₂ ≤ √|ι|·‖x‖∞`. -/
lemma norm₂_le_sqrt_card_mul_norm (x : ι → ℝ) :
    norm₂ x ≤ Real.sqrt (Fintype.card ι : ℝ) * ‖x‖ := by
  unfold norm₂
  calc Real.sqrt (x ⬝ᵥ x)
      ≤ Real.sqrt ((Fintype.card ι : ℝ) * ‖x‖ ^ 2) :=
        Real.sqrt_le_sqrt (dotProduct_self_le_card_mul_sq_norm x)
    _ = Real.sqrt (Fintype.card ι : ℝ) * ‖x‖ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- The Euclidean norm is continuous. -/
lemma continuous_norm₂ : Continuous (norm₂ : (ι → ℝ) → ℝ) :=
  Real.continuous_sqrt.comp (continuous_id.dotProduct continuous_id)

/-- Convergence to zero is the same in either norm. -/
lemma tendsto_norm₂_zero_iff {α : Type*} {f : α → ι → ℝ} {l : Filter α} :
    Tendsto (fun a => norm₂ (f a)) l (𝓝 0) ↔ Tendsto f l (𝓝 0) := by
  constructor
  · intro h
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun a => norm_nonneg _) (fun a => norm_le_norm₂ _) h
  · intro h
    have hnorm_tend := (tendsto_zero_iff_norm_tendsto_zero.mp h).const_mul
      (Real.sqrt (Fintype.card ι : ℝ))
    rw [mul_zero] at hnorm_tend
    exact squeeze_zero (fun a => norm₂_nonneg _)
      (fun a => norm₂_le_sqrt_card_mul_norm _) hnorm_tend

/-! ### The spectral norm -/

omit [Fintype ι] in
/-- `MM'` is symmetric. -/
lemma isHermitian_mul_transpose_self (M : Matrix ι κ ℝ) : (M * Mᵀ).IsHermitian := by
  have hconj := isHermitian_mul_conjTranspose_self M
  rwa [conjTranspose_eq_transpose_of_trivial] at hconj

omit [Fintype ι] in
/-- `MM'` is positive semidefinite. -/
lemma posSemidef_mul_transpose_self [Finite ι] (M : Matrix ι κ ℝ) :
    (M * Mᵀ).PosSemidef := by
  have hconj := posSemidef_self_mul_conjTranspose M
  rwa [conjTranspose_eq_transpose_of_trivial] at hconj

variable [DecidableEq ι]

/-- The spectral norm `‖M‖₂ = √λ̄(MM')`, the Euclidean operator norm. -/
noncomputable def opNorm₂ (M : Matrix ι κ ℝ) : ℝ :=
  Real.sqrt (eigMax (isHermitian_mul_transpose_self M))

/-- The spectral norm is nonnegative. -/
lemma opNorm₂_nonneg (M : Matrix ι κ ℝ) : 0 ≤ opNorm₂ M :=
  Real.sqrt_nonneg _

/-- `‖M‖₂² = λ̄(MM')`. -/
lemma opNorm₂_sq (M : Matrix ι κ ℝ) :
    opNorm₂ M ^ 2 = eigMax (isHermitian_mul_transpose_self M) :=
  Real.sq_sqrt (PosSemidef.eigMax_nonneg (posSemidef_mul_transpose_self M))

/-- `‖M'y‖₂ ≤ ‖M‖₂‖y‖₂` (the transpose side, from the Rayleigh bound on `MM'`). -/
theorem norm₂_transpose_mulVec_le (M : Matrix ι κ ℝ) (y : ι → ℝ) :
    norm₂ (Mᵀ *ᵥ y) ≤ opNorm₂ M * norm₂ y := by
  have hdot_eq_quad : (Mᵀ *ᵥ y) ⬝ᵥ (Mᵀ *ᵥ y) = quadForm (M * Mᵀ) y := by
    rw [quadForm, ← Matrix.mulVec_mulVec, dotProduct_mulVec_eq, Matrix.transpose_transpose,
      dotProduct_comm]
  have hquad_le := quadForm_le_eigMax_dotProduct (isHermitian_mul_transpose_self M) y
  refine Real.sqrt_le_iff.mpr
    ⟨mul_nonneg (opNorm₂_nonneg M) (norm₂_nonneg y), ?_⟩
  rw [hdot_eq_quad, mul_pow, opNorm₂_sq, norm₂_sq]
  exact hquad_le

/-- **`‖Mx‖₂ ≤ ‖M‖₂‖x‖₂`**. -/
theorem norm₂_mulVec_le (M : Matrix ι κ ℝ) (x : κ → ℝ) :
    norm₂ (M *ᵥ x) ≤ opNorm₂ M * norm₂ x := by
  -- write ‖Mx‖₂² = x'M'Mx ≤ ‖x‖₂·‖M'(Mx)‖₂ ≤ ‖x‖₂·‖M‖₂·‖Mx‖₂ and cancel
  set y := M *ᵥ x with hy
  have hdot_factor : y ⬝ᵥ y = x ⬝ᵥ (Mᵀ *ᵥ y) := by
    conv_lhs => rw [hy]
    rw [mulVec_dotProduct_eq]
  have hCS := dotProduct_le_norm₂_mul_norm₂ x (Mᵀ *ᵥ y)
  have htransp := norm₂_transpose_mulVec_le M y
  have hsq_le : norm₂ y * norm₂ y ≤ norm₂ x * (opNorm₂ M * norm₂ y) := by
    rw [norm₂_mul_self, hdot_factor]
    exact hCS.trans (mul_le_mul_of_nonneg_left htransp (norm₂_nonneg x))
  rcases eq_or_lt_of_le (norm₂_nonneg y) with hy0 | hy_pos
  · rw [← hy0]
    exact mul_nonneg (opNorm₂_nonneg M) (norm₂_nonneg x)
  · have hcancel : norm₂ y * norm₂ y ≤ (opNorm₂ M * norm₂ x) * norm₂ y := by
      linarith [hsq_le]
    exact le_of_mul_le_mul_right hcancel hy_pos

/-- The dot-product form: `(Mx)'(Mx) ≤ ‖M‖₂²·x'x`. -/
lemma dotProduct_mulVec_self_le (M : Matrix ι κ ℝ) (x : κ → ℝ) :
    (M *ᵥ x) ⬝ᵥ (M *ᵥ x) ≤ opNorm₂ M ^ 2 * (x ⬝ᵥ x) := by
  have hle := norm₂_mulVec_le M x
  have hMx_nonneg := norm₂_nonneg (M *ᵥ x)
  rw [← norm₂_sq, ← norm₂_sq, ← mul_pow]
  exact pow_le_pow_left₀ hMx_nonneg hle 2

/-- A nonzero matrix has positive spectral norm. -/
lemma opNorm₂_pos_of_ne_zero {M : Matrix ι κ ℝ} (hM : M ≠ 0) :
    0 < opNorm₂ M := by
  classical
  refine lt_of_le_of_ne (opNorm₂_nonneg M) fun hnorm_zero => hM ?_
  ext i j
  -- the j-th column has zero Euclidean norm, so every entry vanishes
  have hcol_le := norm₂_mulVec_le M (Pi.single j 1)
  rw [← hnorm_zero, zero_mul] at hcol_le
  have hcol_zero : M *ᵥ Pi.single j 1 = 0 :=
    norm₂_eq_zero_iff.mp (le_antisymm hcol_le (norm₂_nonneg _))
  have hentry := congrFun hcol_zero i
  rw [Matrix.mulVec_single_one] at hentry
  simpa using hentry

/-- `λ̄(P) ≤ tr P` for `P ≥ 0`. -/
private lemma eigMax_le_trace {P : Matrix ι ι ℝ} (hP : P.PosSemidef) :
    eigMax hP.1 ≤ P.trace := by
  have htr : P.trace = ∑ i, hP.1.eigenvalues i := by
    simpa using hP.1.trace_eq_sum_eigenvalues
  rw [htr]
  rcases isEmpty_or_nonempty ι with hemp | hne
  · rw [eigMax, Real.iSup_of_isEmpty]
    exact Finset.sum_nonneg fun i _ => hP.eigenvalues_nonneg i
  · obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := hP.1.eigenvalues)
    rw [eigMax, ← hi]
    exact Finset.single_le_sum (fun j _ => hP.eigenvalues_nonneg j) (Finset.mem_univ i)

/-- **The column trick**: `‖M‖₂² ≤ Σ_j ‖Me_j‖₂²` (through `λ̄(MM') ≤ tr(MM')
= ‖M‖_F²`). -/
theorem opNorm₂_sq_le_frobenius_sq [DecidableEq κ] (M : Matrix ι κ ℝ) :
    opNorm₂ M ^ 2 ≤ ∑ j, norm₂ (M *ᵥ Pi.single j 1) ^ 2 := by
  rw [opNorm₂_sq]
  refine (eigMax_le_trace (posSemidef_mul_transpose_self M)).trans (le_of_eq ?_)
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    norm₂_sq, dotProduct, Matrix.mulVec_single_one]
  rw [Finset.sum_comm]
  rfl

/-- **Pointwise to uniform convergence**: if `M(k)a → 0` for every vector
`a`, then `‖M(k)‖₂ → 0`. Take `a` to be the unit vectors and use the column
bound `‖M‖₂² ≤ Σ_j ‖Me_j‖₂²`. -/
theorem tendsto_opNorm₂_of_forall_tendsto_mulVec {M : ℕ → Matrix ι κ ℝ}
    (h : ∀ a : κ → ℝ, Tendsto (fun k => norm₂ (M k *ᵥ a)) atTop (𝓝 0)) :
    Tendsto (fun k => opNorm₂ (M k)) atTop (𝓝 0) := by
  classical
  have hcols : Tendsto (fun k => ∑ j, norm₂ (M k *ᵥ Pi.single j 1) ^ 2) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun j _ => (h (Pi.single j 1)).pow 2
  have hsqrt : Tendsto (fun k => Real.sqrt (∑ j, norm₂ (M k *ᵥ Pi.single j 1) ^ 2))
      atTop (𝓝 0) := by
    have hcomp := (Real.continuous_sqrt.tendsto 0).comp hcols
    rwa [Real.sqrt_zero] at hcomp
  refine squeeze_zero (fun k => opNorm₂_nonneg _) (fun k => ?_) hsqrt
  calc opNorm₂ (M k) = Real.sqrt (opNorm₂ (M k) ^ 2) := (Real.sqrt_sq (opNorm₂_nonneg _)).symm
    _ ≤ Real.sqrt (∑ j, norm₂ (M k *ᵥ Pi.single j 1) ^ 2) :=
        Real.sqrt_le_sqrt (opNorm₂_sq_le_frobenius_sq _)

/-! ### Complex vectors: the Euclidean norm and the ℓ² operator norm

Mathlib's `EuclideanSpace ℂ ι` and its scoped `Matrix.Norms.L2Operator`
instance are these norms; `cnorm₂` is the Euclidean norm read on a plain
function, and `opNormC` the induced operator norm. -/

section EuclidC

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The Euclidean norm `‖x‖₂ = √Σ|xᵢ|²` of a complex vector. -/
noncomputable def cnorm₂ (x : ι → ℂ) : ℝ := ‖(EuclideanSpace.equiv ι ℂ).symm x‖

omit [DecidableEq ι] in
/-- The complex Euclidean norm is nonnegative. -/
lemma cnorm₂_nonneg (x : ι → ℂ) : 0 ≤ cnorm₂ x := norm_nonneg _

omit [DecidableEq ι] in
/-- `‖x‖₂² = Σᵢ |xᵢ|²` for a complex vector. -/
lemma cnorm₂_sq (x : ι → ℂ) : cnorm₂ x ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  unfold cnorm₂
  rw [EuclideanSpace.norm_sq_eq]
  rfl

/-- **The ℓ² operator norm** `‖A‖₂ = sup_{x ≠ 0} ‖Ax‖₂/‖x‖₂`, as the operator
norm of `A` acting on Euclidean space (this is Mathlib's `Matrix.l2_opNorm_def`,
spelled out because the ambient matrix norm of the library is the `ℓ∞` one). -/
noncomputable def opNormC (A : Matrix ι κ ℂ) : ℝ :=
  ‖(Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A‖

omit [DecidableEq ι] in
/-- The complex ℓ² operator norm is nonnegative. -/
lemma opNormC_nonneg (A : Matrix ι κ ℂ) : 0 ≤ opNormC A := norm_nonneg _

omit [DecidableEq ι] in
/-- `‖Mx‖₂ ≤ ‖M‖₂‖x‖₂`. -/
lemma cnorm₂_mulVec_le (A : Matrix ι κ ℂ) (x : κ → ℂ) :
    cnorm₂ (A *ᵥ x) ≤ opNormC A * cnorm₂ x :=
  ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A).le_opNorm
    ((EuclideanSpace.equiv κ ℂ).symm x)

omit [DecidableEq ι] in
/-- The operator norm is the least Lipschitz constant. -/
lemma opNormC_le_of_forall (A : Matrix ι κ ℂ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : κ → ℂ, cnorm₂ (A *ᵥ x) ≤ c * cnorm₂ x) : opNormC A ≤ c :=
  ContinuousLinearMap.opNorm_le_bound _ hc fun v => h ((EuclideanSpace.equiv κ ℂ) v)

omit [DecidableEq ι] in
/-- A complex matrix that moves some vector off zero has positive ℓ² operator
norm. -/
lemma opNormC_pos_of_mulVec_ne_zero (A : Matrix ι κ ℂ) {x : κ → ℂ} (hx : A *ᵥ x ≠ 0) :
    0 < opNormC A := by
  -- Stage 1: suppose ‖A‖ = 0 and derive ‖Ax‖₂ = 0
  by_contra hle
  push Not at hle
  have hnorm_zero : opNormC A = 0 := le_antisymm hle (opNormC_nonneg _)
  have hbound := cnorm₂_mulVec_le A x
  rw [hnorm_zero, zero_mul] at hbound
  have hcnorm_zero : cnorm₂ (A *ᵥ x) = 0 := le_antisymm hbound (cnorm₂_nonneg _)
  -- Stage 2: ‖Ax‖₂ = 0 implies every coordinate is zero
  apply hx
  have hsq_sum := cnorm₂_sq (A *ᵥ x)
  rw [hcnorm_zero] at hsq_sum
  have hcoord_zero : ∀ i, ‖(A *ᵥ x) i‖ ^ 2 = 0 := by
    intro i
    have hsq_eq : (0:ℝ) = ∑ i, ‖(A *ᵥ x) i‖ ^ 2 := by simpa using hsq_sum
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp hsq_eq.symm i
      (Finset.mem_univ i)
  funext i
  have := hcoord_zero i
  simpa using this

omit [DecidableEq ι] in
/-- `‖x‖∞ ≤ ‖x‖₂`. -/
lemma norm_le_cnorm₂ (x : ι → ℂ) : ‖x‖ ≤ cnorm₂ x := by
  refine (pi_norm_le_iff_of_nonneg (cnorm₂_nonneg x)).mpr fun i => ?_
  have h := PiLp.norm_apply_le ((EuclideanSpace.equiv ι ℂ).symm x) i
  exact h

omit [DecidableEq ι] in
/-- `‖x‖₂ ≤ √|ι|·‖x‖∞`. -/
lemma cnorm₂_le_sqrt_card_mul_norm (x : ι → ℂ) :
    cnorm₂ x ≤ Real.sqrt (Fintype.card ι : ℝ) * ‖x‖ := by
  have hsq_bound : cnorm₂ x ^ 2 ≤ (Fintype.card ι : ℝ) * ‖x‖ ^ 2 := by
    rw [cnorm₂_sq]
    calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : ι, ‖x‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => by
            have := norm_le_pi_norm x i
            exact pow_le_pow_left₀ (norm_nonneg _) this 2
      _ = (Fintype.card ι : ℝ) * ‖x‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsq_rhs : (Real.sqrt (Fintype.card ι : ℝ) * ‖x‖) ^ 2 = (Fintype.card ι : ℝ) * ‖x‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact pow_le_pow_iff_left₀ (cnorm₂_nonneg x) (by positivity) two_ne_zero
    |>.mp (by rw [hsq_rhs]; exact hsq_bound)

end EuclidC

end Matrix

namespace Matrix

open scoped Matrix.Norms.Operator

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]

/-! ### The Euclidean norm -/

/-- **The triangle inequality** `‖x + y‖₂ ≤ ‖x‖₂ + ‖y‖₂`: by Cauchy–Schwarz,
`(x + y)'(x + y) = ‖x‖₂² + 2x'y + ‖y‖₂² ≤ (‖x‖₂ + ‖y‖₂)²`. -/
theorem norm₂_add_le (x y : ι → ℝ) : norm₂ (x + y) ≤ norm₂ x + norm₂ y := by
  have hcs := dotProduct_le_norm₂_mul_norm₂ x y
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (norm₂_nonneg x) (norm₂_nonneg y), ?_⟩
  rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm y x, add_sq,
    norm₂_sq, norm₂_sq]
  linarith

/-- **The triangle inequality for finite sums**: `‖Σⱼ xⱼ‖₂ ≤ Σⱼ ‖xⱼ‖₂`. -/
theorem norm₂_sum_le {α : Type*} (s : Finset α) (x : α → ι → ℝ) :
    norm₂ (∑ j ∈ s, x j) ≤ ∑ j ∈ s, norm₂ (x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (norm₂_add_le _ _).trans (add_le_add le_rfl ih)

/-- `‖−x‖₂ = ‖x‖₂`. -/
@[simp]
lemma norm₂_neg (x : ι → ℝ) : norm₂ (-x) = norm₂ x := by
  simp [norm₂]

/-- **The triangle inequality for a difference** `‖x − y‖₂ ≤ ‖x‖₂ + ‖y‖₂`. -/
theorem norm₂_sub_le (x y : ι → ℝ) : norm₂ (x - y) ≤ norm₂ x + norm₂ y := by
  simpa [sub_eq_add_neg] using norm₂_add_le x (-y)

/-- The squared Euclidean norm of a block vector is the sum over the blocks:
`‖(x, y)‖₂² = ‖x‖₂² + ‖y‖₂²`. -/
lemma norm₂_sumElim_sq (x : ι → ℝ) (y : κ → ℝ) :
    norm₂ (Sum.elim x y) ^ 2 = norm₂ x ^ 2 + norm₂ y ^ 2 := by
  rw [norm₂_sq, norm₂_sq, norm₂_sq]
  simp [dotProduct, Fintype.sum_sum_type]

/-- The first block is no longer than the vector: `‖e₁‖₂ ≤ ‖e‖₂`. -/
lemma norm₂_blk₁_le (e : ι ⊕ κ → ℝ) : norm₂ (blk₁ e) ≤ norm₂ e := by
  have hsplit := norm₂_sumElim_sq (blk₁ e) (blk₂ e)
  rw [sumElim_blk] at hsplit
  exact pow_le_pow_iff_left₀ (norm₂_nonneg _) (norm₂_nonneg _) two_ne_zero |>.mp
    (by nlinarith [sq_nonneg (norm₂ (blk₂ e))])

/-- The second block is no longer than the vector: `‖e₂‖₂ ≤ ‖e‖₂`. -/
lemma norm₂_blk₂_le (e : ι ⊕ κ → ℝ) : norm₂ (blk₂ e) ≤ norm₂ e := by
  have hsplit := norm₂_sumElim_sq (blk₁ e) (blk₂ e)
  rw [sumElim_blk] at hsplit
  exact pow_le_pow_iff_left₀ (norm₂_nonneg _) (norm₂_nonneg _) two_ne_zero |>.mp
    (by nlinarith [sq_nonneg (norm₂ (blk₁ e))])

/-! ### The spectral norm as the least Lipschitz constant -/

section Spectral

variable [DecidableEq ι]

/-- **The Rayleigh quotient attains `λ̄(P)`**, at the eigenvector `U e_{i₀}`
of the largest eigenvalue. -/
theorem exists_unit_quadForm_eq_eigMax {P : Matrix ι ι ℝ} (hP : P.IsHermitian) [Nonempty ι] :
    ∃ x : ι → ℝ, x ⬝ᵥ x = 1 ∧ quadForm P x = eigMax hP := by
  obtain ⟨i₀, hi₀⟩ := exists_eq_ciSup_of_finite (f := hP.eigenvalues)
  refine ⟨(hP.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ Pi.single i₀ 1, ?_, ?_⟩
  · rw [hP.dotProduct_self_eq_sum_sq, hP.star_eigenvectorUnitary_mulVec_mulVec]
    simp [Pi.single_apply]
  · rw [quadForm, hP.dotProduct_mulVec_eq_sum_eigenvalues,
      hP.star_eigenvectorUnitary_mulVec_mulVec, eigMax, ← hi₀]
    simp [Pi.single_apply]

/-- **The spectral norm is the least Lipschitz constant**: if
`‖Mx‖₂ ≤ c‖x‖₂` for every `x`, then `‖M‖₂ ≤ c`. At a unit vector `x` attaining
`λ̄(MM') = ‖M'x‖₂²`, put `y = M'x`: `‖y‖₂² = x'(My) ≤ ‖My‖₂ ≤ c‖y‖₂`. -/
theorem opNorm₂_le_of_forall (M : Matrix ι κ ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, norm₂ (M *ᵥ x) ≤ c * norm₂ x) : opNorm₂ M ≤ c := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · change Real.sqrt (eigMax (posSemidef_mul_transpose_self M).1) ≤ c
    rw [eigMax, Real.iSup_of_isEmpty, Real.sqrt_zero]
    exact hc
  obtain ⟨x, hx1, hxmax⟩ := exists_unit_quadForm_eq_eigMax (posSemidef_mul_transpose_self M).1
  set y := Mᵀ *ᵥ x with hy
  -- `‖M‖₂ = ‖M'x‖₂` at the maximizing unit vector
  have hnorm_y : opNorm₂ M = norm₂ y := by
    change Real.sqrt (eigMax (posSemidef_mul_transpose_self M).1) = _
    rw [← hxmax, norm₂, hy, quadForm, ← mulVec_mulVec, dotProduct_mulVec_eq, dotProduct_comm]
  have hx_norm : norm₂ x = 1 := by rw [norm₂, hx1, Real.sqrt_one]
  -- `‖y‖₂² = x'(My) ≤ ‖x‖₂‖My‖₂ ≤ c‖y‖₂`
  have hsq : norm₂ y * norm₂ y ≤ c * norm₂ y := by
    calc norm₂ y * norm₂ y = x ⬝ᵥ (M *ᵥ y) := by
          rw [norm₂_mul_self, hy, dotProduct_mulVec_eq, transpose_transpose, dotProduct_comm]
      _ ≤ norm₂ x * norm₂ (M *ᵥ y) := dotProduct_le_norm₂_mul_norm₂ _ _
      _ ≤ 1 * (c * norm₂ y) := by rw [hx_norm]; exact mul_le_mul_of_nonneg_left (h y) zero_le_one
      _ = c * norm₂ y := one_mul _
  rw [hnorm_y]
  rcases (norm₂_nonneg y).eq_or_lt with hy0 | hypos
  · rw [← hy0]
    exact hc
  · exact le_of_mul_le_mul_right hsq hypos

/-- **The spectral norm is invariant under transposition**: `‖M'‖₂ = ‖M‖₂`. -/
theorem opNorm₂_transpose [DecidableEq κ] (M : Matrix ι κ ℝ) : opNorm₂ Mᵀ = opNorm₂ M := by
  refine le_antisymm (opNorm₂_le_of_forall _ (opNorm₂_nonneg M)
    (norm₂_transpose_mulVec_le M)) (opNorm₂_le_of_forall _ (opNorm₂_nonneg Mᵀ) fun x => ?_)
  simpa using norm₂_transpose_mulVec_le Mᵀ x

/-- **Submultiplicativity** `‖MN‖₂ ≤ ‖M‖₂‖N‖₂`. -/
theorem opNorm₂_mul_le [DecidableEq κ] (M : Matrix ι κ ℝ) (N : Matrix κ μ ℝ) :
    opNorm₂ (M * N) ≤ opNorm₂ M * opNorm₂ N := by
  refine opNorm₂_le_of_forall _ (mul_nonneg (opNorm₂_nonneg M) (opNorm₂_nonneg N)) fun x => ?_
  calc norm₂ ((M * N) *ᵥ x) = norm₂ (M *ᵥ (N *ᵥ x)) := by rw [mulVec_mulVec]
    _ ≤ opNorm₂ M * norm₂ (N *ᵥ x) := norm₂_mulVec_le _ _
    _ ≤ opNorm₂ M * (opNorm₂ N * norm₂ x) :=
        mul_le_mul_of_nonneg_left (norm₂_mulVec_le _ _) (opNorm₂_nonneg M)
    _ = opNorm₂ M * opNorm₂ N * norm₂ x := by ring

/-- **The triangle inequality** `‖M + N‖₂ ≤ ‖M‖₂ + ‖N‖₂`. -/
theorem opNorm₂_add_le (M N : Matrix ι κ ℝ) :
    opNorm₂ (M + N) ≤ opNorm₂ M + opNorm₂ N := by
  refine opNorm₂_le_of_forall _ (add_nonneg (opNorm₂_nonneg M) (opNorm₂_nonneg N)) fun x => ?_
  calc norm₂ ((M + N) *ᵥ x) = norm₂ (M *ᵥ x + N *ᵥ x) := by rw [add_mulVec]
    _ ≤ norm₂ (M *ᵥ x) + norm₂ (N *ᵥ x) := norm₂_add_le _ _
    _ ≤ opNorm₂ M * norm₂ x + opNorm₂ N * norm₂ x :=
        add_le_add (norm₂_mulVec_le _ _) (norm₂_mulVec_le _ _)
    _ = (opNorm₂ M + opNorm₂ N) * norm₂ x := by ring

/-- **The spectral norm is invariant under negation**: `‖−M‖₂ = ‖M‖₂`. -/
theorem opNorm₂_neg (M : Matrix ι κ ℝ) : opNorm₂ (-M) = opNorm₂ M := by
  have hneg (N : Matrix ι κ ℝ) (x : κ → ℝ) : norm₂ ((-N) *ᵥ x) = norm₂ (N *ᵥ x) := by
    rw [neg_mulVec, norm₂_neg]
  refine le_antisymm (opNorm₂_le_of_forall _ (opNorm₂_nonneg M) fun x => ?_)
    (opNorm₂_le_of_forall _ (opNorm₂_nonneg (-M)) fun x => ?_)
  · rw [hneg]
    exact norm₂_mulVec_le M x
  · rw [← hneg]
    exact norm₂_mulVec_le (-M) x

/-- **The triangle inequality for finite sums** `‖Σⱼ Mⱼ‖₂ ≤ Σⱼ ‖Mⱼ‖₂`. -/
theorem opNorm₂_sum_le {α : Type*} (s : Finset α) (M : α → Matrix ι κ ℝ) :
    opNorm₂ (∑ j ∈ s, M j) ≤ ∑ j ∈ s, opNorm₂ (M j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact opNorm₂_le_of_forall 0 le_rfl fun x => by simp [norm₂]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (opNorm₂_add_le _ _).trans (add_le_add le_rfl ih)

/-- **Comparison with the `ℓ∞` operator norm**: `‖M‖₂ ≤ √|ι| ‖M‖∞`, since
`‖Mx‖₂ ≤ √|ι|‖Mx‖∞ ≤ √|ι|‖M‖∞‖x‖∞ ≤ √|ι|‖M‖∞‖x‖₂`. -/
theorem opNorm₂_le_sqrt_card_mul_linfty (M : Matrix ι κ ℝ) :
    opNorm₂ M ≤ Real.sqrt (Fintype.card ι) * ‖M‖ := by
  refine opNorm₂_le_of_forall _ (by positivity) fun x => ?_
  calc norm₂ (M *ᵥ x) ≤ Real.sqrt (Fintype.card ι) * ‖M *ᵥ x‖ :=
        norm₂_le_sqrt_card_mul_norm _
    _ ≤ Real.sqrt (Fintype.card ι) * (‖M‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (linfty_opNorm_mulVec M x) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt (Fintype.card ι) * (‖M‖ * norm₂ x) := by
        gcongr
        exact norm_le_norm₂ x
    _ = Real.sqrt (Fintype.card ι) * ‖M‖ * norm₂ x := by ring

end Spectral

/-! ### Quadratic forms in the spectral norm -/

section QuadForm

variable [DecidableEq ι]

/-- `x'Mx ≤ ‖M‖₂‖x‖₂²`, by Cauchy–Schwarz and `‖Mx‖₂ ≤ ‖M‖₂‖x‖₂`. -/
theorem quadForm_le_opNorm₂_mul_sq (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    quadForm M x ≤ opNorm₂ M * norm₂ x ^ 2 := by
  calc quadForm M x ≤ norm₂ x * norm₂ (M *ᵥ x) := dotProduct_le_norm₂_mul_norm₂ _ _
    _ ≤ norm₂ x * (opNorm₂ M * norm₂ x) :=
        mul_le_mul_of_nonneg_left (norm₂_mulVec_le _ _) (norm₂_nonneg x)
    _ = opNorm₂ M * norm₂ x ^ 2 := by ring

/-- `λ̄(P) ≤ ‖P‖₂` for symmetric `P`: at a unit vector attaining `λ̄(P)`,
`λ̄(P) = x'Px ≤ ‖P‖₂`. -/
theorem IsHermitian.eigMax_le_opNorm₂ {P : Matrix ι ι ℝ} (hP : P.IsHermitian) :
    eigMax hP ≤ opNorm₂ P := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [eigMax, Real.iSup_of_isEmpty]
    exact opNorm₂_nonneg P
  obtain ⟨x, hx1, hxmax⟩ := exists_unit_quadForm_eq_eigMax hP
  have hx_norm : norm₂ x = 1 := by rw [norm₂, hx1, Real.sqrt_one]
  have hbound := quadForm_le_opNorm₂_mul_sq P x
  rw [hxmax, hx_norm, one_pow, mul_one] at hbound
  exact hbound

/-- **The range bound in the spectral norm**: for PSD `P` and `x` in the
range of `P`, `‖x‖₂² ≤ ‖P‖₂ · x'P†x`. -/
theorem PosSemidef.dotProduct_le_opNorm₂_mul_quadForm_symmPinv {P : Matrix ι ι ℝ}
    (hP : P.PosSemidef) {x : ι → ℝ} (hx : ∃ z, x = P *ᵥ z) :
    x ⬝ᵥ x ≤ opNorm₂ P * quadForm (Matrix.symmPinv hP.1) x :=
  (hP.dotProduct_le_eigMax_mul_quadForm_symmPinv hx).trans
    (mul_le_mul_of_nonneg_right hP.1.eigMax_le_opNorm₂ (hP.symmPinv.quadForm_nonneg x))

end QuadForm

/-- A non-vacuous instance: the identity on `Fin 2` has spectral norm at most
one, since it moves no vector. -/
example : opNorm₂ (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ 1 :=
  opNorm₂_le_of_forall _ zero_le_one fun x => by rw [one_mulVec, one_mul]

end Matrix
