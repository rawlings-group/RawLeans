import RawLeans.Matrix.QuadForm
import RawLeans.Matrix.Spectral
import Mathlib.Analysis.Matrix.Normed

/-!
# Quadratic forms against the sup norm

Two-sided bounds of `quadForm M x` by `‖x‖²` in the sup norm on vectors and
the `L∞` operator norm on matrices: `‖x‖² ≤ x ⬝ᵥ x ≤ card ι · ‖x‖²`, the upper
bound `x'Mx ≤ card ι · ‖M‖ · ‖x‖²`, and the lower bound `c‖x‖² ≤ x'Mx` for a
positive definite `M` (by the spectral theorem).
-/

namespace Matrix

variable {ι : Type*} [Fintype ι]

section NormBounds

open scoped Matrix.Norms.Operator

/-- `‖x‖² ≤ x ⬝ᵥ x` in the sup norm. -/
lemma sq_norm_le_dotProduct_self (x : ι → ℝ) : ‖x‖ ^ 2 ≤ x ⬝ᵥ x := by
  have hxx : 0 ≤ x ⬝ᵥ x := dotProduct_self_star_nonneg x
  have hnorm : ‖x‖ ≤ Real.sqrt (x ⬝ᵥ x) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
    have hcoordinate_sq_le : x i ^ 2 ≤ x ⬝ᵥ x := by
      have hsingle_le := Finset.single_le_sum (f := fun j => x j * x j)
        (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
      simpa [dotProduct, sq] using hsingle_le
    calc ‖x i‖ = Real.sqrt (x i ^ 2) := by
          rw [Real.sqrt_sq_eq_abs, Real.norm_eq_abs]
    _ ≤ Real.sqrt (x ⬝ᵥ x) := Real.sqrt_le_sqrt hcoordinate_sq_le
  calc ‖x‖ ^ 2 ≤ Real.sqrt (x ⬝ᵥ x) ^ 2 := by
        have hnorm_nonneg : (0 : ℝ) ≤ ‖x‖ := norm_nonneg x
        gcongr
  _ = x ⬝ᵥ x := Real.sq_sqrt hxx

/-- `x ⬝ᵥ x ≤ card ι * ‖x‖²` in the sup norm. -/
lemma dotProduct_self_le_card_mul_sq_norm (x : ι → ℝ) :
    x ⬝ᵥ x ≤ (Fintype.card ι : ℝ) * ‖x‖ ^ 2 := by
  calc x ⬝ᵥ x = ∑ i, x i * x i := rfl
  _ ≤ ∑ _i : ι, ‖x‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hcoordinate_norm_le : ‖x i‖ ≤ ‖x‖ := norm_le_pi_norm x i
      calc x i * x i = ‖x i‖ ^ 2 := by
            rw [Real.norm_eq_abs, sq_abs, sq]
      _ ≤ ‖x‖ ^ 2 := by
            have hcoordinate_nonneg : (0 : ℝ) ≤ ‖x i‖ := norm_nonneg _
            gcongr
  _ = (Fintype.card ι : ℝ) * ‖x‖ ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Pointwise upper bound: `x'Mx ≤ card · ‖M‖ · ‖x‖²` via coordinate-wise
Cauchy–Schwarz on the dot product. -/
lemma quadForm_le_card_mul_norm_mul_sq_norm (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    quadForm M x ≤ (Fintype.card ι : ℝ) * ‖M‖ * ‖x‖ ^ 2 := by
  calc quadForm M x ≤ |x ⬝ᵥ (M *ᵥ x)| := le_abs_self _
  -- triangle inequality on the dot-product sum
  _ ≤ ∑ i, |x i| * |(M *ᵥ x) i| := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      refine Finset.sum_le_sum fun i _ => le_of_eq ?_
      rw [abs_mul]
  -- bound each coordinate by the sup norm and the operator norm
  _ ≤ ∑ _i : ι, ‖x‖ * (‖M‖ * ‖x‖) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hcoord_le : |x i| ≤ ‖x‖ := by
        rw [← Real.norm_eq_abs]; exact norm_le_pi_norm x i
      have hMx_coord_le : |(M *ᵥ x) i| ≤ ‖M‖ * ‖x‖ := by
        rw [← Real.norm_eq_abs]
        exact le_trans (norm_le_pi_norm _ i) (Matrix.linfty_opNorm_mulVec _ _)
      exact mul_le_mul hcoord_le hMx_coord_le (abs_nonneg _) (norm_nonneg _)
  _ = (Fintype.card ι : ℝ) * ‖M‖ * ‖x‖ ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- Two-sided form of `quadForm_le_card_mul_norm_mul_sq_norm`:
`|x'Mx| ≤ card ι · ‖M‖ · ‖x‖²`. -/
lemma abs_quadForm_le_card_mul_norm_mul_sq_norm (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    |quadForm M x| ≤ (Fintype.card ι : ℝ) * ‖M‖ * ‖x‖ ^ 2 := by
  rw [abs_le]
  refine ⟨?_, quadForm_le_card_mul_norm_mul_sq_norm M x⟩
  have h := quadForm_le_card_mul_norm_mul_sq_norm (-M) x
  have hneg : quadForm (-M) x = -quadForm M x := by
    unfold quadForm
    rw [Matrix.neg_mulVec, dotProduct_neg]
  rw [hneg, norm_neg] at h
  linarith

/-- Any quadratic form is bounded above by a multiple of `‖x‖²`. -/
lemma exists_quadForm_le (M : Matrix ι ι ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ι → ℝ, quadForm M x ≤ c * ‖x‖ ^ 2 :=
  ⟨(Fintype.card ι : ℝ) * ‖M‖ + 1, by positivity, fun x =>
    calc quadForm M x
        ≤ (Fintype.card ι : ℝ) * ‖M‖ * ‖x‖ ^ 2 := quadForm_le_card_mul_norm_mul_sq_norm M x
      _ ≤ ((Fintype.card ι : ℝ) * ‖M‖ + 1) * ‖x‖ ^ 2 := by
          nlinarith [sq_nonneg ‖x‖]⟩

/-- A positive definite quadratic form dominates a multiple of `‖x‖²`
(the `λ_min` bound, in the sup norm). -/
lemma PosDef.exists_le_quadForm {M : Matrix ι ι ℝ}
    (hM : M.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ι → ℝ, c * ‖x‖ ^ 2 ≤ quadForm M x := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, fun x => by
      simp [quadForm, Subsingleton.elim x 0]⟩
  · -- `x'Mx = ∑ λᵢ cᵢ²` with `c = Uᵀx`; bound below by `λ_min · x⬝ᵥx`.
    set lmin : ℝ := Finset.univ.inf' Finset.univ_nonempty hM.1.eigenvalues
      with hlmin
    have hlmin_pos : 0 < lmin := by
      rw [hlmin, Finset.lt_inf'_iff]
      exact fun i _ => hM.eigenvalues_pos i
    refine ⟨lmin, hlmin_pos, fun x => ?_⟩
    -- in the spectral coordinates `c = U*x`: `x'Mx = ∑ λᵢ cᵢ²` and `x ⬝ᵥ x = ∑ cᵢ²`
    have heigenvalue_bound : lmin * (x ⬝ᵥ x) ≤ quadForm M x := by
      rw [quadForm, hM.1.dotProduct_mulVec_eq_sum_eigenvalues,
        hM.1.dotProduct_self_eq_sum_sq, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) (sq_nonneg _)
    calc lmin * ‖x‖ ^ 2 ≤ lmin * (x ⬝ᵥ x) :=
          mul_le_mul_of_nonneg_left (sq_norm_le_dotProduct_self x) hlmin_pos.le
    _ ≤ quadForm M x := heigenvalue_bound

end NormBounds

/-- `|x'y| ≤ |ι| ‖x‖∞ ‖y‖∞`. -/
lemma abs_dotProduct_le_card_mul_norm_mul_norm (x y : ι → ℝ) :
    |x ⬝ᵥ y| ≤ (Fintype.card ι : ℝ) * ‖x‖ * ‖y‖ := by
  calc |x ⬝ᵥ y| ≤ ∑ i, |x i * y i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, ‖x‖ * ‖y‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        exact mul_le_mul (norm_le_pi_norm x i) (norm_le_pi_norm y i)
          (abs_nonneg _) (norm_nonneg _)
    _ = (Fintype.card ι : ℝ) * ‖x‖ * ‖y‖ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

end Matrix
