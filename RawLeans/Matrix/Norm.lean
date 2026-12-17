/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/
import RawLeans.Matrix.Loewner
import Mathlib.Topology.Instances.Matrix

/-!
# Bounds in the `L∞` operator norm

Elementary bounds for real matrices in the `L∞` operator norm
(`Matrix.Norms.Operator`, the maximum absolute row sum):

* `Matrix.linfty_opNorm_mul_mul_le`: submultiplicativity for a triple product,
  and `Matrix.linfty_opNorm_mul_sub_mul_le`,
  `Matrix.linfty_opNorm_mul_mul_sub_mul_mul_le`: telescoped differences of
  products;
* `Matrix.abs_apply_le_linfty_opNorm`: an entry is at most the norm, and
  `Matrix.linfty_opNorm_le_sum_abs`: the norm is at most the total absolute
  entry sum;
* `Matrix.PosSemidef.abs_apply_le` and `Matrix.PosSemidef.norm_le_of_quadForm_le`:
  a PSD matrix whose quadratic form is at most `b‖x‖²` has entries at most `b`
  and norm at most `(card ι)² b`;
* `Matrix.linfty_opNorm_le_of_abs_quadForm_le`: the norm of a symmetric matrix
  from a two-sided quadratic-form bound, and
  `Matrix.PosSemidef.linfty_opNorm_le_of_le`: `0 ⪯ X ⪯ Y ⇒ ‖X‖ ≤ (card ι)³‖Y‖`;
* `Matrix.PosSemidef.eq_zero_of_forall_quadForm_eq_zero` and
  `Matrix.PosDef.eq_zero_of_transpose_mul_mul_eq_zero`: vanishing criteria;
* `Matrix.pow_mul_inv_pow`, `Matrix.inv_pow_mul_pow`: `Mᵏ (M⁻¹)ᵏ = 1` and
  `(M⁻¹)ᵏ Mᵏ = 1` for invertible `M`.
* `Matrix.linfty_opNorm_fromBlocks_le`: `‖[[A, B], [C, D]]‖ ≤ ‖A‖ + ‖B‖ + ‖C‖ + ‖D‖`,
  with `Matrix.fromBlocks_sub` and `Filter.Tendsto.matrix_fromBlocks` (a block
  matrix converges when its blocks do);
* `Matrix.exists_norm_inv_le_of_tendsto`: the inverses of a sequence converging
  to a nonsingular matrix are uniformly bounded.
-/

namespace Matrix

open scoped Matrix.Norms.Operator

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Submultiplicativity of the `L∞` operator norm for a triple product. -/
lemma linfty_opNorm_mul_mul_le {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (A : Matrix ι κ ℝ) (B : Matrix κ κ₁ ℝ) (C : Matrix κ₁ κ₂ ℝ) :
    ‖A * B * C‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ :=
  (linfty_opNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_right (linfty_opNorm_mul _ _) (norm_nonneg _))

/-- Every entry is dominated by the `L∞` operator norm. -/
lemma abs_apply_le_linfty_opNorm (M : Matrix ι κ ℝ) (i : ι) (j : κ) :
    |M i j| ≤ ‖M‖ := by
  have h : ‖M i j‖₊ ≤ ‖M‖₊ := by
    rw [linfty_opNNNorm_def]
    refine le_trans ?_ (Finset.le_sup (f := fun i' => ∑ j', ‖M i' j'‖₊)
      (Finset.mem_univ i))
    exact Finset.single_le_sum (f := fun j' => ‖M i j'‖₊)
      (fun _ _ => zero_le) (Finset.mem_univ j)
  calc |M i j| = ‖M i j‖ := (Real.norm_eq_abs _).symm
  _ = ((‖M i j‖₊ : ℝ)) := rfl
  _ ≤ ((‖M‖₊ : ℝ)) := by exact_mod_cast h
  _ = ‖M‖ := rfl

/-- Entries of a PSD matrix with a uniform quadratic-form bound. -/
lemma PosSemidef.abs_apply_le {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    {b : ℝ} (hb : 0 ≤ b) (hq : ∀ x, quadForm M x ≤ b * ‖x‖ ^ 2)
    (i j : ι) :
    |M i j| ≤ b := by
  classical
  have hqb : ∀ v : ι → ℝ, ‖v‖ ≤ 1 → quadForm M v ≤ b := by
    intro v hv
    calc quadForm M v ≤ b * ‖v‖ ^ 2 := hq v
    _ ≤ b * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hv) hb
    _ = b := mul_one b
  have hsingle : ∀ k : ι, ‖(Pi.single k 1 : ι → ℝ)‖ ≤ 1 := by
    intro k
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k' => ?_
    rcases eq_or_ne k' k with rfl | hk
    · simp
    · simp [hk]
  by_cases hij : i = j
  · subst hij
    have h1 : M i i = quadForm M (Pi.single i 1) := by
      simp [quadForm, Matrix.mulVec, dotProduct, Pi.single_apply,
        mul_ite, Finset.sum_ite_eq']
    rw [abs_of_nonneg (by rw [h1]; exact hM.quadForm_nonneg _)]
    rw [h1]
    exact hqb _ (hsingle i)
  · have hpol : 2 * M i j
        = quadForm M (Pi.single i 1 + Pi.single j 1)
          - quadForm M (Pi.single i 1)
          - quadForm M (Pi.single j 1) := by
      rw [IsHermitian.quadForm_add hM.1]
      have h1 : (Pi.single i 1 : ι → ℝ) ⬝ᵥ (M *ᵥ Pi.single j 1)
          = M i j := by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite,
          Finset.sum_ite_eq']
      rw [h1]
      ring
    have hnorm1 : ‖(Pi.single i 1 + Pi.single j 1 : ι → ℝ)‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => ?_
      rcases eq_or_ne k i with rfl | hki
      · simp [hij]
      · rcases eq_or_ne k j with rfl | hkj
        · simp [hki]
        · simp [hki, hkj]
    have hq1 := hqb _ hnorm1
    have hq1' := hM.quadForm_nonneg (Pi.single i 1 + Pi.single j 1)
    have hq2 := hM.quadForm_nonneg (Pi.single i 1)
    have hq3 := hM.quadForm_nonneg (Pi.single j 1)
    have hq4 := hqb _ (hsingle i)
    have hq5 := hqb _ (hsingle j)
    rw [abs_le]
    constructor <;> linarith [hpol]

/-- The `L∞` operator norm is at most the total absolute entry sum. -/
lemma linfty_opNorm_le_sum_abs (M : Matrix ι κ ℝ) :
    ‖M‖ ≤ ∑ i, ∑ j, |M i j| := by
  have h : ‖M‖₊ ≤ ∑ i, ∑ j, ‖M i j‖₊ := by
    rw [Matrix.linfty_opNNNorm_def]
    refine Finset.sup_le fun i _ => ?_
    exact Finset.single_le_sum
      (f := fun i' => ∑ j, ‖M i' j‖₊)
      (fun _ _ => zero_le) (Finset.mem_univ i)
  calc ‖M‖ = ((‖M‖₊ : ℝ)) := rfl
  _ ≤ ((∑ i, ∑ j, ‖M i j‖₊ : NNReal) : ℝ) := by exact_mod_cast h
  _ = ∑ i, ∑ j, |M i j| := by
      push_cast
      simp [Real.norm_eq_abs]

/-- A PSD matrix with a uniform quadratic-form bound has bounded
norm. -/
lemma PosSemidef.norm_le_of_quadForm_le {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) {b : ℝ} (hb : 0 ≤ b)
    (hq : ∀ x, quadForm M x ≤ b * ‖x‖ ^ 2) :
    ‖M‖ ≤ (Fintype.card ι : ℝ) ^ 2 * b := by
  calc ‖M‖ ≤ ∑ i, ∑ j, |M i j| := linfty_opNorm_le_sum_abs M
  _ ≤ ∑ _i : ι, ∑ _j : ι, b := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        hM.abs_apply_le hb hq i j
  _ = (Fintype.card ι : ℝ) ^ 2 * b := by
      simp [Finset.sum_const, Finset.card_univ]
      ring

/-- The norm of a symmetric matrix from a two-sided quadratic-form
bound, by polarization. -/
lemma linfty_opNorm_le_of_abs_quadForm_le {M : Matrix ι ι ℝ} (hsym : Mᵀ = M) {b : ℝ}
    (hb : 0 ≤ b) (hq : ∀ x, |quadForm M x| ≤ b * ‖x‖ ^ 2) :
    ‖M‖ ≤ (Fintype.card ι : ℝ) ^ 2 * (3 * b) := by
  classical
  have hentry : ∀ i j, |M i j| ≤ 3 * b := by
    intro i j
    have hbasis : (Pi.single i 1 : ι → ℝ)
        ⬝ᵥ (M *ᵥ (Pi.single j 1 : ι → ℝ)) = M i j := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite,
        ite_mul, Finset.sum_ite_eq']
    have hcross : (Pi.single j 1 : ι → ℝ)
        ⬝ᵥ (M *ᵥ (Pi.single i 1 : ι → ℝ)) = M i j := by
      rw [dotProduct_mulVec_eq, hsym, dotProduct_comm, hbasis]
    have hpol : quadForm M ((Pi.single i 1 : ι → ℝ) + Pi.single j 1)
        = quadForm M (Pi.single i 1) + quadForm M (Pi.single j 1)
          + 2 * M i j := by
      unfold quadForm
      rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct,
        add_dotProduct, hbasis, hcross]
      ring
    have h1 := hq ((Pi.single i 1 : ι → ℝ) + Pi.single j 1)
    have h2 := hq (Pi.single i 1 : ι → ℝ)
    have h3 := hq (Pi.single j 1 : ι → ℝ)
    have hn2 : ‖(Pi.single i 1 : ι → ℝ)‖ ≤ 1 :=
      ((Pi.norm_single (G := fun _ => ℝ) 1).trans norm_one).le
    have hn3 : ‖(Pi.single j 1 : ι → ℝ)‖ ≤ 1 :=
      ((Pi.norm_single (G := fun _ => ℝ) 1).trans norm_one).le
    have hn1 : ‖(Pi.single i 1 : ι → ℝ) + Pi.single j 1‖ ≤ 2 := by
      calc ‖(Pi.single i 1 : ι → ℝ) + Pi.single j 1‖
          ≤ ‖(Pi.single i 1 : ι → ℝ)‖ + ‖(Pi.single j 1 : ι → ℝ)‖ :=
            norm_add_le _ _
      _ ≤ 1 + 1 := add_le_add hn2 hn3
      _ = 2 := by norm_num
    have hs1 : ‖(Pi.single i 1 : ι → ℝ) + Pi.single j 1‖ ^ 2 ≤ 4 := by
      nlinarith [norm_nonneg ((Pi.single i 1 : ι → ℝ) + Pi.single j 1)]
    have hs2 : ‖(Pi.single i 1 : ι → ℝ)‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg (Pi.single i 1 : ι → ℝ)]
    have hs3 : ‖(Pi.single j 1 : ι → ℝ)‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg (Pi.single j 1 : ι → ℝ)]
    rw [abs_le] at h1 h2 h3 ⊢
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2,
      hpol]
  calc ‖M‖ ≤ ∑ i, ∑ j, |M i j| := Matrix.linfty_opNorm_le_sum_abs M
  _ ≤ ∑ _i : ι, ∑ _j : ι, 3 * b := by
      exact Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun j _ => hentry i j
  _ = (Fintype.card ι : ℝ) ^ 2 * (3 * b) := by
      simp [Finset.sum_const, Finset.card_univ]
      ring

/-- A Löwner-sandwiched PSD matrix has controlled norm:
`0 ⪯ X ⪯ Y ⇒ ‖X‖ ≤ (card ι)³ ‖Y‖`. -/
lemma PosSemidef.linfty_opNorm_le_of_le {X Y : Matrix ι ι ℝ} (hX : X.PosSemidef)
    (hXY : (Y - X).PosSemidef) :
    ‖X‖ ≤ (Fintype.card ι : ℝ) ^ 3 * ‖Y‖ := by
  have hq : ∀ v, quadForm X v
      ≤ ((Fintype.card ι : ℝ) * ‖Y‖) * ‖v‖ ^ 2 := by
    intro v
    calc quadForm X v ≤ quadForm Y v :=
        quadForm_le_quadForm_of_posSemidef_sub hXY v
    _ ≤ (Fintype.card ι : ℝ) * ‖Y‖ * ‖v‖ ^ 2 :=
        quadForm_le_card_mul_norm_mul_sq_norm Y v
  calc ‖X‖ ≤ (Fintype.card ι : ℝ) ^ 2
        * ((Fintype.card ι : ℝ) * ‖Y‖) :=
      Matrix.PosSemidef.norm_le_of_quadForm_le hX (by positivity) hq
  _ = (Fintype.card ι : ℝ) ^ 3 * ‖Y‖ := by ring

/-- A PSD matrix with all quadratic forms zero is zero. -/
lemma PosSemidef.eq_zero_of_forall_quadForm_eq_zero {D : Matrix ι ι ℝ}
    (hD : D.PosSemidef) (h : ∀ x, quadForm D x = 0) : D = 0 := by
  classical
  ext i j
  have hz := (hD.dotProduct_mulVec_zero_iff (Pi.single j 1)).mp (h (Pi.single j 1))
  have h1 := congrFun hz i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite,
    Finset.sum_ite_eq'] using h1

omit [Fintype ι] in
/-- A congruence by a positive-definite core vanishes only trivially:
`MᵀWM = 0`, `W ≻ 0` force `M = 0`. -/
lemma PosDef.eq_zero_of_transpose_mul_mul_eq_zero {κ' : Type*} [Fintype κ'] [Finite ι]
    {W : Matrix κ' κ' ℝ} (hW : W.PosDef) {M : Matrix κ' ι ℝ}
    (h : Mᵀ * W * M = 0) : M = 0 := by
  classical
  have := Fintype.ofFinite ι
  have hcol : ∀ j, M *ᵥ Pi.single j (1 : ℝ) = 0 := by
    intro j
    by_contra hne
    have h1 := hW.quadForm_pos hne
    have h2 : quadForm W (M *ᵥ Pi.single j (1 : ℝ))
        = quadForm (Mᵀ * W * M) (Pi.single j (1 : ℝ)) :=
      quadForm_mulVec W M (Pi.single j (1 : ℝ))
    rw [h, quadForm_zero_left] at h2
    rw [h2] at h1
    exact lt_irrefl 0 h1
  ext i j
  have h1 := congrFun (hcol j) i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite,
    Finset.sum_ite_eq'] using h1

/-- The `L∞` operator norm of a transpose is controlled up to a dimension
factor. -/
lemma linfty_opNorm_transpose_le {n m : Type*} [Fintype n] [Fintype m] (M : Matrix n m ℝ) :
    ‖Mᵀ‖ ≤ (Fintype.card n : ℝ) * ‖M‖ := by
  have hnn : ‖Mᵀ‖₊ ≤ (Fintype.card n : ℕ) • ‖M‖₊ := by
    rw [Matrix.linfty_opNNNorm_def]
    refine Finset.sup_le fun j _ => ?_
    have h1 : ∀ i : n, ‖Mᵀ j i‖₊ ≤ ‖M‖₊ := by
      intro i
      rw [Matrix.linfty_opNNNorm_def]
      calc ‖Mᵀ j i‖₊ = ‖M i j‖₊ := rfl
      _ ≤ ∑ j', ‖M i j'‖₊ :=
          Finset.single_le_sum (f := fun j' => ‖M i j'‖₊)
            (fun _ _ => zero_le) (Finset.mem_univ j)
      _ ≤ Finset.univ.sup fun i' => ∑ j', ‖M i' j'‖₊ :=
          Finset.le_sup (f := fun i' => ∑ j', ‖M i' j'‖₊) (Finset.mem_univ i)
    calc ∑ i, ‖Mᵀ j i‖₊ ≤ ∑ _i : n, ‖M‖₊ := Finset.sum_le_sum fun i _ => h1 i
    _ = (Fintype.card n : ℕ) • ‖M‖₊ := by rw [Finset.sum_const, Finset.card_univ]
  calc ‖Mᵀ‖ = ((‖Mᵀ‖₊ : ℝ)) := rfl
  _ ≤ (((Fintype.card n : ℕ) • ‖M‖₊ : NNReal) : ℝ) := by exact_mod_cast hnn
  _ = (Fintype.card n : ℝ) * ‖M‖ := by
      push_cast
      ring

section Telescope

variable {ι₁ ι₂ ι₃ ι₄ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]

/-- The difference of two products, telescoped:
`‖X₁Y₁ − X₂Y₂‖ ≤ ‖X₁ − X₂‖‖Y₁‖ + ‖X₂‖‖Y₁ − Y₂‖`. -/
lemma linfty_opNorm_mul_sub_mul_le (X₁ X₂ : Matrix ι₁ ι₂ ℝ)
    (Y₁ Y₂ : Matrix ι₂ ι₃ ℝ) :
    ‖X₁ * Y₁ - X₂ * Y₂‖
      ≤ ‖X₁ - X₂‖ * ‖Y₁‖ + ‖X₂‖ * ‖Y₁ - Y₂‖ := by
  have hid : X₁ * Y₁ - X₂ * Y₂
      = (X₁ - X₂) * Y₁ + X₂ * (Y₁ - Y₂) := by
    rw [Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [hid]
  refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
  · exact linfty_opNorm_mul _ _
  · exact linfty_opNorm_mul _ _

/-- The difference of two triple products, telescoped. -/
lemma linfty_opNorm_mul_mul_sub_mul_mul_le [Fintype ι₄] (X₁ X₂ : Matrix ι₁ ι₂ ℝ)
    (Y₁ Y₂ : Matrix ι₂ ι₃ ℝ) (Z₁ Z₂ : Matrix ι₃ ι₄ ℝ) :
    ‖X₁ * Y₁ * Z₁ - X₂ * Y₂ * Z₂‖
      ≤ ‖X₁ - X₂‖ * ‖Y₁‖ * ‖Z₁‖ + ‖X₂‖ * ‖Y₁ - Y₂‖ * ‖Z₁‖
        + ‖X₂‖ * ‖Y₂‖ * ‖Z₁ - Z₂‖ := by
  have hid : X₁ * Y₁ * Z₁ - X₂ * Y₂ * Z₂
      = (X₁ - X₂) * Y₁ * Z₁ + X₂ * (Y₁ - Y₂) * Z₁
        + X₂ * Y₂ * (Z₁ - Z₂) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [hid]
  refine le_trans (norm_add_le _ _) (add_le_add
    (le_trans (norm_add_le _ _) (add_le_add ?_ ?_)) ?_)
  · exact linfty_opNorm_mul_mul_le _ _ _
  · exact linfty_opNorm_mul_mul_le _ _ _
  · exact linfty_opNorm_mul_mul_le _ _ _

end Telescope

section Inverse

variable [DecidableEq ι]

/-- Powers of an invertible matrix cancel against the powers of its inverse. -/
lemma pow_mul_inv_pow {M : Matrix ι ι ℝ} (hM : IsUnit M.det) (k : ℕ) :
    M ^ k * (M⁻¹) ^ k = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc M ^ (k + 1) * (M⁻¹) ^ (k + 1)
        = M ^ k * (M * M⁻¹) * (M⁻¹) ^ k := by
          rw [pow_succ, pow_succ']
          simp only [Matrix.mul_assoc]
    _ = 1 := by rw [mul_nonsing_inv _ hM, Matrix.mul_one, ih]

/-- Powers of the inverse cancel against the powers of an invertible matrix. -/
lemma inv_pow_mul_pow {M : Matrix ι ι ℝ} (hM : IsUnit M.det) (k : ℕ) :
    (M⁻¹) ^ k * M ^ k = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc (M⁻¹) ^ (k + 1) * M ^ (k + 1)
        = (M⁻¹) ^ k * (M⁻¹ * M) * M ^ k := by
          rw [pow_succ, pow_succ']
          simp only [Matrix.mul_assoc]
    _ = 1 := by rw [nonsing_inv_mul _ hM, Matrix.mul_one, ih]

end Inverse

end Matrix

namespace Matrix

open scoped Matrix.Norms.Operator NNReal

/-- Block matrices subtract blockwise. -/
theorem fromBlocks_sub {m n o p α : Type*} [Sub α] (A A' : Matrix m n α) (B B' : Matrix m o α)
    (C C' : Matrix p n α) (D D' : Matrix p o α) :
    fromBlocks A B C D - fromBlocks A' B' C' D'
      = fromBlocks (A - A') (B - B') (C - C') (D - D') := by
  ext (i | i) (j | j) <;> rfl

variable {m n o p : Type*} [Fintype m] [Fintype n] [Fintype o] [Fintype p]

/-- A row sum of absolute entries is at most the L∞ operator norm. -/
lemma sum_norm_apply_le_linfty_opNorm (M : Matrix m n ℝ) (i : m) :
    ∑ j, ‖M i j‖ ≤ ‖M‖ := by
  rw [linfty_opNorm_def]
  have h : (∑ j, ‖M i j‖₊ : ℝ≥0) ≤ Finset.univ.sup fun i => ∑ j, ‖M i j‖₊ :=
    Finset.le_sup (f := fun i => ∑ j, ‖M i j‖₊) (Finset.mem_univ i)
  calc ∑ j, ‖M i j‖ = ((∑ j, ‖M i j‖₊ : ℝ≥0) : ℝ) := by push_cast; rfl
  _ ≤ _ := NNReal.coe_le_coe.mpr h

/-- **The L∞ operator norm of a block matrix is at most the sum of the block
norms**: each row of `[[A, B], [C, D]]` is a row of `A` beside a row of `B`, or a
row of `C` beside a row of `D`. -/
theorem linfty_opNorm_fromBlocks_le (A : Matrix m n ℝ) (B : Matrix m o ℝ)
    (C : Matrix p n ℝ) (D : Matrix p o ℝ) :
    ‖fromBlocks A B C D‖ ≤ ‖A‖ + ‖B‖ + ‖C‖ + ‖D‖ := by
  have hS : 0 ≤ ‖A‖ + ‖B‖ + ‖C‖ + ‖D‖ := by positivity
  -- every row sum is at most the bound
  have hrow : ∀ i, ∑ j, ‖fromBlocks A B C D i j‖ ≤ ‖A‖ + ‖B‖ + ‖C‖ + ‖D‖ := by
    rintro (a | c)
    · rw [Fintype.sum_sum_type]
      simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂]
      have := add_le_add (sum_norm_apply_le_linfty_opNorm A a)
        (sum_norm_apply_le_linfty_opNorm B a)
      linarith [norm_nonneg C, norm_nonneg D]
    · rw [Fintype.sum_sum_type]
      simp only [fromBlocks_apply₂₁, fromBlocks_apply₂₂]
      have := add_le_add (sum_norm_apply_le_linfty_opNorm C c)
        (sum_norm_apply_le_linfty_opNorm D c)
      linarith [norm_nonneg A, norm_nonneg B]
  rw [linfty_opNorm_def, ← Real.le_toNNReal_iff_coe_le hS]
  refine Finset.sup_le fun i _ => ?_
  rw [Real.le_toNNReal_iff_coe_le hS]
  calc ((∑ j, ‖fromBlocks A B C D i j‖₊ : ℝ≥0) : ℝ) = ∑ j, ‖fromBlocks A B C D i j‖ := by
        push_cast; rfl
  _ ≤ _ := hrow i

end Matrix

namespace Filter.Tendsto

open Matrix Topology

variable {α : Type*} {l : Filter α} {m n o p : Type*}

/-- **A block matrix converges when its blocks do.** -/
theorem matrix_fromBlocks {A : α → Matrix m n ℝ} {B : α → Matrix m o ℝ}
    {C : α → Matrix p n ℝ} {D : α → Matrix p o ℝ} {A₀ : Matrix m n ℝ}
    {B₀ : Matrix m o ℝ} {C₀ : Matrix p n ℝ} {D₀ : Matrix p o ℝ}
    (hA : Tendsto A l (𝓝 A₀)) (hB : Tendsto B l (𝓝 B₀)) (hC : Tendsto C l (𝓝 C₀))
    (hD : Tendsto D l (𝓝 D₀)) :
    Tendsto (fun x => fromBlocks (A x) (B x) (C x) (D x)) l
      (𝓝 (fromBlocks A₀ B₀ C₀ D₀)) := by
  have hcont : Continuous fun q : Matrix m n ℝ × Matrix m o ℝ × Matrix p n ℝ × Matrix p o ℝ =>
      fromBlocks q.1 q.2.1 q.2.2.1 q.2.2.2 := by fun_prop
  exact hcont.continuousAt.tendsto.comp (hA.prodMk_nhds (hB.prodMk_nhds (hC.prodMk_nhds hD)))

end Filter.Tendsto

namespace Matrix

open Filter Topology

open scoped Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The inverses of a sequence converging to a nonsingular matrix are
uniformly bounded**: `N_T → M` with `M` nonsingular gives `sup_T ‖N_T⁻¹‖ < ∞`.
Matrix inversion is continuous at `M`, so `N_T⁻¹ → M⁻¹`, and a convergent
sequence is bounded. -/
theorem exists_norm_inv_le_of_tendsto {N : ℕ → Matrix ι ι ℝ} {M : Matrix ι ι ℝ}
    (hN : Tendsto N atTop (𝓝 M)) (hM : IsUnit M.det) :
    ∃ b : ℝ, ∀ T, ‖(N T)⁻¹‖ ≤ b := by
  have hcont : ContinuousAt Inv.inv M :=
    continuousAt_matrix_inv M (by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (isUnit_iff_ne_zero.mp hM))
  have hinv : Tendsto (fun T => (N T)⁻¹) atTop (𝓝 M⁻¹) := hcont.tendsto.comp hN
  obtain ⟨b, hb⟩ := (Metric.isBounded_range_of_tendsto _ hinv).exists_norm_le
  exact ⟨b, fun T => hb _ ⟨T, rfl⟩⟩

/-- The constant sequence at the identity has uniformly bounded inverses. -/
example : ∃ b : ℝ, ∀ T, ‖((fun _ : ℕ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) T)⁻¹‖ ≤ b :=
  exists_norm_inv_le_of_tendsto tendsto_const_nhds (by simp)

end Matrix
