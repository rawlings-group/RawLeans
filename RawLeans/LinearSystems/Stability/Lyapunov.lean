import RawLeans.LinearSystems.Stability.Stein
import RawLeans.Matrix.QuadFormBounds

/-!
# The weighted discrete Lyapunov equation

For Schur-stable `F` and a weight `W`, the series `S = ∑ₖ (Fᵏ)ᵀ W Fᵏ`
(`LinearSystems.lyapunovSum F W`) solves the discrete Lyapunov equation
`S − Fᵀ S F = W` uniquely, and is psd for psd `W`. The case `W = 1` is the
IOSS-Lyapunov matrix of `RawLeans.LinearSystems.Stability.IOSS`.
-/

namespace LinearSystems

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {F W : Matrix ι ι ℝ}

open scoped Matrix.Norms.Operator

/-- The weighted Lyapunov sum `S = ∑ₖ (Fᵏ)ᵀ W Fᵏ`. -/
noncomputable def lyapunovSum (F W : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  ∑' k : ℕ, (F ^ k)ᵀ * W * F ^ k

/-- Conjugation norm bound: submultiplicativity applied twice to the
triple product `(Fᵏ)ᵀ M Fᵏ` gives the exponential decay envelope. -/
private lemma norm_conj_pow_le
    {c c' ρ ρ' : ℝ} (hc' : 0 < c') (hρ0' : 0 ≤ ρ')
    (hpow : ∀ k, ‖F ^ k‖ ≤ c * ρ ^ k)
    (hpow' : ∀ k, ‖Fᵀ ^ k‖ ≤ c' * ρ' ^ k)
    (M : Matrix ι ι ℝ) (k : ℕ) :
    ‖(F ^ k)ᵀ * M * F ^ k‖ ≤ c' * c * ‖M‖ * (ρ' * ρ) ^ k := by
  have hpow_trans_norm : ‖(F ^ k)ᵀ‖ ≤ c' * ρ' ^ k := by
    rw [Matrix.transpose_pow]; exact hpow' k
  have hM_nonneg : (0:ℝ) ≤ ‖M‖ := norm_nonneg _
  have hpow_nonneg : (0:ℝ) ≤ ‖F ^ k‖ := norm_nonneg _
  calc ‖(F ^ k)ᵀ * M * F ^ k‖
      ≤ ‖(F ^ k)ᵀ * M‖ * ‖F ^ k‖ := Matrix.linfty_opNorm_mul _ _
    _ ≤ ‖(F ^ k)ᵀ‖ * ‖M‖ * ‖F ^ k‖ := by
        have := Matrix.linfty_opNorm_mul (F ^ k)ᵀ M
        nlinarith
    _ ≤ (c' * ρ' ^ k) * ‖M‖ * (c * ρ ^ k) := by
        have hleft_bound : ‖(F ^ k)ᵀ‖ * ‖M‖ ≤ (c' * ρ' ^ k) * ‖M‖ :=
          mul_le_mul_of_nonneg_right hpow_trans_norm hM_nonneg
        have hmid_bound : ‖(F ^ k)ᵀ‖ * ‖M‖ * ‖F ^ k‖
            ≤ (c' * ρ' ^ k) * ‖M‖ * ‖F ^ k‖ :=
          mul_le_mul_of_nonneg_right hleft_bound hpow_nonneg
        have hright_bound : (c' * ρ' ^ k) * ‖M‖ * ‖F ^ k‖
            ≤ (c' * ρ' ^ k) * ‖M‖ * (c * ρ ^ k) := by
          refine mul_le_mul_of_nonneg_left (hpow k) ?_
          positivity
        linarith
    _ = c' * c * ‖M‖ * (ρ' * ρ) ^ k := by rw [mul_pow]; ring

/-- For Schur-stable `F` the series `∑ₖ (Fᵏ)ᵀ W Fᵏ` converges: its terms decay
geometrically. -/
lemma summable_lyapunovTerm (hF : IsSchurStable F) (W : Matrix ι ι ℝ) :
    Summable (fun k : ℕ => (F ^ k)ᵀ * W * F ^ k) := by
  -- stage: exponential decay bounds ‖F^k‖ ≤ c ρ^k and ‖(F^k)ᵀ‖ ≤ c' ρ'^k
  obtain ⟨c, ρ, hc, hρ0, hρ1, hpow⟩ := hF.exists_norm_pow_le
  obtain ⟨c', ρ', hc', hρ0', hρ1', hpow'⟩ :=
    hF.transpose.exists_norm_pow_le
  refine Summable.of_norm_bounded
    (g := fun k => (c' * c * ‖W‖) * (ρ' * ρ) ^ k) ?_ ?_
  · -- stage: the geometric envelope has ratio ρ'ρ < 1 and is summable
    have hρprod_nonneg : (0:ℝ) ≤ ρ' * ρ := by positivity
    have hρprod_lt_one : ρ' * ρ < 1 := by nlinarith
    exact (summable_geometric_of_lt_one hρprod_nonneg hρprod_lt_one).mul_left _
  · -- stage: each summand is bounded by that envelope (submultiplicativity)
    intro k
    exact norm_conj_pow_le hc' hρ0'.le hpow hpow' W k

/-- The quadratic form of the weighted sum is the weighted orbit
energy. -/
lemma quadForm_lyapunovSum (hF : IsSchurStable F) (W : Matrix ι ι ℝ)
    (x : ι → ℝ) :
    quadForm (lyapunovSum F W) x = ∑' k, quadForm W (F ^ k *ᵥ x) := by
  -- stage: multiplication by x on the right is a continuous linear map,
  -- so it commutes past the tsum
  have hmulVec_lin : IsLinearMap ℝ (fun M : Matrix ι ι ℝ => M *ᵥ x) :=
    ⟨fun M N => Matrix.add_mulVec M N x,
      fun c M => Matrix.smul_mulVec c M x⟩
  have htsum_mulVec : (∑' k : ℕ, (F ^ k)ᵀ * W * F ^ k) *ᵥ x
      = ∑' k : ℕ, ((F ^ k)ᵀ * W * F ^ k) *ᵥ x := by
    have hcommute := (LinearMap.toContinuousLinearMap
      (hmulVec_lin.mk' _)).map_tsum (summable_lyapunovTerm hF W)
    simpa only [LinearMap.coe_toContinuousLinearMap',
      IsLinearMap.mk'_apply] using hcommute
  have hsum_mulVec : Summable (fun k => ((F ^ k)ᵀ * W * F ^ k) *ᵥ x) := by
    have hlift := (LinearMap.toContinuousLinearMap
      (hmulVec_lin.mk' _)).summable (summable_lyapunovTerm hF W)
    simpa only [LinearMap.coe_toContinuousLinearMap',
      IsLinearMap.mk'_apply] using hlift
  -- stage: dot product with x on the left is also continuous linear
  have hdotProduct_lin : IsLinearMap ℝ (fun v : ι → ℝ => x ⬝ᵥ v) :=
    ⟨fun a b => dotProduct_add x a b, fun c v => by
      rw [dotProduct_smul, smul_eq_mul]⟩
  have htsum_dotProduct : x ⬝ᵥ (∑' k : ℕ, ((F ^ k)ᵀ * W * F ^ k) *ᵥ x)
      = ∑' k : ℕ, x ⬝ᵥ (((F ^ k)ᵀ * W * F ^ k) *ᵥ x) := by
    have hcommute := (LinearMap.toContinuousLinearMap
      (hdotProduct_lin.mk' _)).map_tsum hsum_mulVec
    simpa only [LinearMap.coe_toContinuousLinearMap',
      IsLinearMap.mk'_apply] using hcommute
  -- stage: identify each summand with the orbit quadratic form
  unfold lyapunovSum quadForm
  rw [htsum_mulVec, htsum_dotProduct]
  refine tsum_congr fun k => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    dotProduct_mulVec_eq, Matrix.transpose_transpose]

/-- **The discrete Lyapunov equation**: the weighted sum solves
`S − Fᵀ S F = W`. -/
theorem lyapunovSum_sub_transpose_mul_mul (hF : IsSchurStable F) (W : Matrix ι ι ℝ) :
    lyapunovSum F W - Fᵀ * lyapunovSum F W * F = W := by
  -- stage: conjugation M ↦ FᵀMF is continuous linear, hence commutes with tsum
  have hconj_lin : IsLinearMap ℝ (fun M : Matrix ι ι ℝ => Fᵀ * M * F) :=
    ⟨fun M N => by rw [Matrix.mul_add, Matrix.add_mul],
      fun c M => by rw [Matrix.mul_smul, Matrix.smul_mul]⟩
  have htsum_conj : Fᵀ * (∑' k : ℕ, (F ^ k)ᵀ * W * F ^ k) * F
      = ∑' k : ℕ, Fᵀ * ((F ^ k)ᵀ * W * F ^ k) * F := by
    have hcommute := (LinearMap.toContinuousLinearMap
      (hconj_lin.mk' _)).map_tsum (summable_lyapunovTerm hF W)
    simpa only [LinearMap.coe_toContinuousLinearMap',
      IsLinearMap.mk'_apply] using hcommute
  -- stage: conjugating the k-th summand shifts it to index k+1
  have hshift_index : ∀ k : ℕ, Fᵀ * ((F ^ k)ᵀ * W * F ^ k) * F
      = (F ^ (k + 1))ᵀ * W * F ^ (k + 1) := by
    intro k
    rw [pow_succ, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  -- stage: split the tsum at k = 0 (which contributes W) and reindex the tail
  have htsum_split := (summable_lyapunovTerm hF W).tsum_eq_zero_add
  have hterm_zero : (F ^ 0)ᵀ * W * F ^ 0 = W := by
    rw [pow_zero, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  unfold lyapunovSum
  rw [htsum_conj]
  have htail_reindex : (∑' k : ℕ, Fᵀ * ((F ^ k)ᵀ * W * F ^ k) * F)
      = ∑' k : ℕ, (F ^ (k + 1))ᵀ * W * F ^ (k + 1) :=
    tsum_congr hshift_index
  rw [htail_reindex, htsum_split, hterm_zero]
  abel

/-- Uniqueness of the Lyapunov solution for Schur `F`: the Lyapunov equation
`S − FᵀSF = W` is the Stein equation `S = Fᵀ S F + W`. -/
theorem IsSchurStable.lyapunov_unique (hF : IsSchurStable F)
    {S₁ S₂ : Matrix ι ι ℝ} (h₁ : S₁ - Fᵀ * S₁ * F = W)
    (h₂ : S₂ - Fᵀ * S₂ * F = W) : S₁ = S₂ :=
  sylvester_unique hF.transpose hF (sub_eq_iff_eq_add'.mp h₁) (sub_eq_iff_eq_add'.mp h₂)

/-- The weighted sum is symmetric for symmetric weights. -/
lemma isHermitian_lyapunovSum (hF : IsSchurStable F)
    (hW : W.IsHermitian) : (lyapunovSum F W).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
  -- stage: transpose is continuous linear and commutes with tsum
  have htranspose_lin : IsLinearMap ℝ (fun M : Matrix ι ι ℝ => Mᵀ) :=
    ⟨fun M N => Matrix.transpose_add M N, fun c M => rfl⟩
  have htsum_transpose : (∑' k : ℕ, (F ^ k)ᵀ * W * F ^ k)ᵀ
      = ∑' k : ℕ, ((F ^ k)ᵀ * W * F ^ k)ᵀ := by
    have hcommute := (LinearMap.toContinuousLinearMap
      (htranspose_lin.mk' _)).map_tsum (summable_lyapunovTerm hF W)
    simpa only [LinearMap.coe_toContinuousLinearMap',
      IsLinearMap.mk'_apply] using hcommute
  unfold lyapunovSum
  rw [htsum_transpose]
  -- stage: each summand is self-transpose because W is symmetric
  refine tsum_congr fun k => ?_
  rw [Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose]
  have hW_symm : Wᵀ = W := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hW
  rw [hW_symm, Matrix.mul_assoc]

/-- The weighted sum is psd for psd weights. -/
lemma posSemidef_lyapunovSum (hF : IsSchurStable F)
    (hW : W.PosSemidef) : (lyapunovSum F W).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_lyapunovSum hF hW.1) fun x => ?_
  rw [show star x = x from star_trivial x]
  -- the quadratic form equals the sum of nonneg orbit energies
  have horbit_expansion : x ⬝ᵥ (lyapunovSum F W) *ᵥ x = quadForm (lyapunovSum F W) x := rfl
  rw [horbit_expansion, quadForm_lyapunovSum hF W x]
  exact tsum_nonneg fun k => hW.quadForm_nonneg _

end LinearSystems
