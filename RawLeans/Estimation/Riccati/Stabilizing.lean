/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/
import RawLeans.Estimation.Riccati.Update
import RawLeans.LinearSystems.Stabilization
import RawLeans.LinearSystems.Stability.TimeVarying
import RawLeans.Matrix.Loewner
import RawLeans.Matrix.Norm
import RawLeans.Matrix.Recurrence

/-!
# The stabilizing solution of the filter Riccati equation

For a detectable pair `(A, C)`, `R ≻ 0`, and process noise `Q_w = GQGᵀ` with
`Q ≻ 0` and `(A, G)` stabilizable, the algebraic Riccati equation
`Σ = riccatiStep C R A Q_w Σ` has a unique PSD solution whose error map
`F(Σ) = A(I − K(Σ)C)` is Schur stable, and the Riccati iterates from zero
converge to it.

* **Boundedness.** For every gain `L`, the predictor-form Joseph step
  `(A − LC)Σ(A − LC)ᵀ + LRLᵀ + Q_w` dominates the Riccati step
  (`riccatiStep_le_predJoseph`, a completed square). Iterating against the
  Lyapunov recursion of a Schur `A − LC`, which detectability supplies,
  bounds the iterates from any PSD seed uniformly
  (`exists_riccatiIter_quadForm_le_of_isDetectable`).
* **Continuity.** The inverse innovation covariance is bounded uniformly over
  PSD arguments (`exists_innovCov_inv_norm_le`), so the step is continuous
  along convergent PSD sequences (`riccatiStep_tendsto_of_tendsto`).
* **Stability.** Every PSD fixed point has a Schur error map under
  stabilizability (`isSchurStable_errMap_of_fixed`): at an eigenvalue
  `|μ| ≥ 1` of `Fᵀ`, the predictor form of the fixed point forces the noise
  inputs of the eigenvector to vanish, contradicting the PBH test.
* **Uniqueness.** Two fixed points with Schur error maps coincide
  (`eq_of_isSchurStable_errMap`): their difference is `F^k Δ (F'^k)ᵀ` for
  every `k`.
* **Existence.** The iterates from zero are Löwner-nondecreasing and bounded,
  so they converge; the limit is a fixed point, hence stabilizing
  (`exists_stabilizing_riccati_fixed`).
-/

namespace Estimation

open Matrix LinearSystems Filter Topology

open scoped Matrix.Norms.Operator

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {C : Matrix κ ι ℝ} {R : Matrix κ κ ℝ} {Sg : Matrix ι ι ℝ}

/-! ### The predictor-form Joseph domination -/

variable (C R) in
/-- The predictor-form fixed-gain covariance step
`(A−LC)Σ(A−LC)ᵀ + LRLᵀ + Q_w`. -/
noncomputable def predJoseph (A Qw : Matrix ι ι ℝ) (L : Matrix ι κ ℝ)
    (Sg : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (A - L * C) * Sg * (A - L * C)ᵀ + L * R * Lᵀ + Qw

omit [DecidableEq ι] [DecidableEq κ] in
variable (C R) in
/-- Expansion of the predictor-form Joseph step. -/
lemma predJoseph_eq (A Qw : Matrix ι ι ℝ) (L : Matrix ι κ ℝ)
    (Sg : Matrix ι ι ℝ) :
    predJoseph C R A Qw L Sg
      = A * Sg * Aᵀ - L * (C * Sg) * Aᵀ - A * (Sg * Cᵀ) * Lᵀ
        + L * innovCov C R Sg * Lᵀ + Qw := by
  unfold predJoseph innovCov
  simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  abel

omit [DecidableEq ι] in
/-- **The predictor-form completed square**: for every gain `L`,
`predJoseph L Σ − R(Σ) = (L − AΣCᵀS⁻¹)·S(Σ)·(L − AΣCᵀS⁻¹)ᵀ`. -/
lemma predJoseph_sub_riccatiStep {A Qw : Matrix ι ι ℝ} (hR : R.PosDef)
    (hSg : Sg.PosSemidef) (L : Matrix ι κ ℝ) :
    predJoseph C R A Qw L Sg - riccatiStep C R A Qw Sg
      = (L - A * kalmanGain C R Sg) * innovCov C R Sg
          * (L - A * kalmanGain C R Sg)ᵀ := by
  have hSKt : innovCov C R Sg * (kalmanGain C R Sg)ᵀ = C * Sg :=
    innovCov_mul_kalmanGain_transpose hR hSg
  have hKS : kalmanGain C R Sg * innovCov C R Sg = Sg * Cᵀ :=
    kalmanGain_mul_innovCov hR hSg
  have hKSKt : kalmanGain C R Sg * innovCov C R Sg * (kalmanGain C R Sg)ᵀ
      = Sg * Cᵀ * (innovCov C R Sg)⁻¹ * (C * Sg) := by
    rw [hKS]
    unfold kalmanGain
    rw [Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, innovCov_inv_transpose hR hSg,
      (Matrix.isHermitian_iff_isSymm.mp hSg.1).eq]
    simp only [Matrix.mul_assoc]
  have hdstep : riccatiStep C R A Qw Sg
      = A * Sg * Aᵀ
        - A * (Sg * Cᵀ * (innovCov C R Sg)⁻¹ * (C * Sg)) * Aᵀ + Qw := by
    unfold riccatiStep measUpdate
    rw [Matrix.mul_sub A _ _, Matrix.sub_mul]
  have hRHS : (L - A * kalmanGain C R Sg) * innovCov C R Sg
        * (L - A * kalmanGain C R Sg)ᵀ
      = L * innovCov C R Sg * Lᵀ - L * (C * Sg) * Aᵀ
        - A * (Sg * Cᵀ) * Lᵀ
        + A * (Sg * Cᵀ * (innovCov C R Sg)⁻¹ * (C * Sg)) * Aᵀ := by
    simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.transpose_mul]
    have h1 : L * innovCov C R Sg * ((kalmanGain C R Sg)ᵀ * Aᵀ)
        = L * (C * Sg) * Aᵀ := by
      rw [← Matrix.mul_assoc (L * innovCov C R Sg) _ Aᵀ,
        Matrix.mul_assoc L _ _, hSKt, ← Matrix.mul_assoc]
    have h2 : A * kalmanGain C R Sg * innovCov C R Sg * Lᵀ
        = A * (Sg * Cᵀ) * Lᵀ := by
      rw [Matrix.mul_assoc A (kalmanGain C R Sg) (innovCov C R Sg), hKS]
    have h3 : A * kalmanGain C R Sg * innovCov C R Sg
          * ((kalmanGain C R Sg)ᵀ * Aᵀ)
        = A * (Sg * Cᵀ * (innovCov C R Sg)⁻¹ * (C * Sg)) * Aᵀ := by
      rw [← Matrix.mul_assoc (A * kalmanGain C R Sg * innovCov C R Sg)
          (kalmanGain C R Sg)ᵀ Aᵀ,
        Matrix.mul_assoc A (kalmanGain C R Sg) (innovCov C R Sg),
        Matrix.mul_assoc A (kalmanGain C R Sg * innovCov C R Sg)
          (kalmanGain C R Sg)ᵀ,
        hKSKt]
    rw [h1, h2, h3]
    abel
  rw [predJoseph_eq, hdstep, hRHS]
  abel

omit [DecidableEq ι] in
/-- **The domination**: `R(Σ) ⪯ predJoseph L Σ` for every gain. -/
lemma riccatiStep_le_predJoseph {A Qw : Matrix ι ι ℝ} (hR : R.PosDef)
    (hSg : Sg.PosSemidef) (L : Matrix ι κ ℝ) :
    (predJoseph C R A Qw L Sg - riccatiStep C R A Qw Sg).PosSemidef := by
  rw [predJoseph_sub_riccatiStep hR hSg L]
  have h := ((innovCov_posDef (C := C) hR hSg).posSemidef).mul_mul_conjTranspose_same
    (L - A * kalmanGain C R Sg)
  rwa [show (L - A * kalmanGain C R Sg)ᴴ = (L - A * kalmanGain C R Sg)ᵀ from
    Matrix.conjTranspose_eq_transpose_of_trivial _] at h

/-! ### The Lyapunov comparison recursion -/

/-- The fixed-loop Lyapunov iterates `Π_{T+1} = FΠ_TFᵀ + W`. -/
noncomputable def lyapIter (F W L₀ : Matrix ι ι ℝ) : ℕ → Matrix ι ι ℝ
  | 0 => L₀
  | T + 1 => F * lyapIter F W L₀ T * Fᵀ + W

/-- The Lyapunov iterates in closed form:
`Π_T = F^T Π_0 (F^T)ᵀ + ∑_{j<T} F^j W (F^j)ᵀ`. -/
lemma lyapIter_unroll (F W L₀ : Matrix ι ι ℝ) :
    ∀ T, lyapIter F W L₀ T
      = F ^ T * L₀ * (F ^ T)ᵀ
        + ∑ j ∈ Finset.range T, F ^ j * W * (F ^ j)ᵀ := fun T => by
  simpa only [← Matrix.transpose_pow, lyapIter] using
    sylvester_rec_unroll' (L := F) (B := Fᵀ) (X := lyapIter F W L₀) (η := fun _ => W)
      (fun _ => rfl) T

omit [DecidableEq ι] in
/-- The covariance iterates are dominated by the fixed-gain Lyapunov
iterates seeded at the same prior. -/
lemma riccatiIter_le_lyapIter {A Qw : Matrix ι ι ℝ} (hR : R.PosDef)
    (hQw : Qw.PosSemidef) {L₀ : Matrix ι ι ℝ} (hL₀ : L₀.PosSemidef)
    (L : Matrix ι κ ℝ) :
    ∀ T, (lyapIter (A - L * C) (L * R * Lᵀ + Qw) L₀ T
      - riccatiIter C R A Qw L₀ T).PosSemidef
  | 0 => by simpa [lyapIter] using Matrix.PosSemidef.zero
  | T + 1 => by
    have hSgT := riccatiIter_posSemidef (C := C) (A := A) (Qw := Qw)
      hR hQw hL₀ T
    have hIH := riccatiIter_le_lyapIter (A := A) (Qw := Qw) hR hQw hL₀ L T
    -- Π_{T+1} − Σ_{T+1} = [F(Π_T − Σ_T)Fᵀ] + [predJoseph L Σ_T − R(Σ_T)]
    have hsplit : lyapIter (A - L * C) (L * R * Lᵀ + Qw) L₀ (T + 1)
          - riccatiIter C R A Qw L₀ (T + 1)
        = (A - L * C)
            * (lyapIter (A - L * C) (L * R * Lᵀ + Qw) L₀ T
                - riccatiIter C R A Qw L₀ T)
            * (A - L * C)ᵀ
          + (predJoseph C R A Qw L (riccatiIter C R A Qw L₀ T)
              - riccatiStep C R A Qw (riccatiIter C R A Qw L₀ T)) := by
      change (A - L * C) * lyapIter (A - L * C) (L * R * Lᵀ + Qw) L₀ T
            * (A - L * C)ᵀ + (L * R * Lᵀ + Qw)
          - riccatiIter C R A Qw L₀ (T + 1) = _
      rw [riccatiIter_succ]
      unfold predJoseph
      rw [Matrix.mul_sub (A - L * C)
          (lyapIter (A - L * C) (L * R * Lᵀ + Qw) L₀ T)
          (riccatiIter C R A Qw L₀ T),
        Matrix.sub_mul
          ((A - L * C) * lyapIter (A - L * C) (L * R * Lᵀ + Qw) L₀ T)
          ((A - L * C) * riccatiIter C R A Qw L₀ T) (A - L * C)ᵀ]
      abel
    rw [hsplit]
    refine Matrix.PosSemidef.add ?_ (riccatiStep_le_predJoseph hR hSgT L)
    have h := hIH.mul_mul_conjTranspose_same (A - L * C)
    rwa [show (A - L * C)ᴴ = (A - L * C)ᵀ from
      Matrix.conjTranspose_eq_transpose_of_trivial _] at h

/-! ### Uniform boundedness of the iterates -/

omit [DecidableEq ι] in
/-- **Uniform boundedness of the covariance iterates**
under detectability, which supplies a stabilizing output
injection `A − LC` (`exists_isSchurStable_sub_mul`), the
iterates from any PSD seed are uniformly bounded in quadratic form. -/
theorem exists_riccatiIter_quadForm_le_of_isDetectable {A Qw : Matrix ι ι ℝ} (hR : R.PosDef)
    (hQw : Qw.PosSemidef) {L₀ : Matrix ι ι ℝ} (hL₀ : L₀.PosSemidef)
    (hdet : IsDetectable (complexify A) (complexify C)) :
    ∃ b : ℝ, 0 < b ∧ ∀ (T : ℕ) (x : ι → ℝ),
      quadForm (riccatiIter C R A Qw L₀ T) x ≤ b * ‖x‖ ^ 2 := by
  classical
  obtain ⟨L, hL⟩ := exists_isSchurStable_sub_mul A C hdet
  set F := A - L * C with hF
  set W := L * R * Lᵀ + Qw with hW
  obtain ⟨c, ρ, hc, hρ0, hρ1, hpow⟩ := hL.exists_norm_pow_le
  obtain ⟨cL, hcL, hbL⟩ := exists_quadForm_le L₀
  obtain ⟨cW, hcW, hbW⟩ := exists_quadForm_le W
  set d : ℝ := (Fintype.card ι : ℝ) + 1 with hd
  have hd0 : (0 : ℝ) < d := by positivity
  have hcard : (Fintype.card ι : ℝ) ≤ d := by simp [hd]
  -- each propagated term: quadForm (FʲXFʲᵀ) x ≤ cX (d c ρʲ)² ‖x‖²
  have hterm : ∀ (X : Matrix ι ι ℝ) (cX : ℝ), 0 < cX →
      (∀ y, quadForm X y ≤ cX * ‖y‖ ^ 2) →
      ∀ (j : ℕ) (x : ι → ℝ),
        quadForm (F ^ j * X * (F ^ j)ᵀ) x
          ≤ cX * (d * c * ρ ^ j) ^ 2 * ‖x‖ ^ 2 := by
    intro X cX hcX hbX j x
    have h1 : quadForm (F ^ j * X * (F ^ j)ᵀ) x
        = quadForm X ((F ^ j)ᵀ *ᵥ x) := by
      rw [quadForm_mulVec, Matrix.transpose_transpose]
    have h2 : ‖(F ^ j)ᵀ *ᵥ x‖ ≤ d * c * ρ ^ j * ‖x‖ := by
      calc ‖(F ^ j)ᵀ *ᵥ x‖ ≤ ‖(F ^ j)ᵀ‖ * ‖x‖ :=
            Matrix.linfty_opNorm_mulVec _ _
      _ ≤ ((Fintype.card ι : ℝ) * ‖F ^ j‖) * ‖x‖ := by
            have := linfty_opNorm_transpose_le (F ^ j)
            exact mul_le_mul_of_nonneg_right this (norm_nonneg x)
      _ ≤ (d * (c * ρ ^ j)) * ‖x‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg x)
            exact mul_le_mul hcard (hpow j) (norm_nonneg _) hd0.le
      _ = d * c * ρ ^ j * ‖x‖ := by ring
    have h3 : (0 : ℝ) ≤ ‖(F ^ j)ᵀ *ᵥ x‖ := norm_nonneg _
    calc quadForm (F ^ j * X * (F ^ j)ᵀ) x
        = quadForm X ((F ^ j)ᵀ *ᵥ x) := h1
    _ ≤ cX * ‖(F ^ j)ᵀ *ᵥ x‖ ^ 2 := hbX _
    _ ≤ cX * (d * c * ρ ^ j * ‖x‖) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ hcX.le
          have h4 : (0 : ℝ) ≤ d * c * ρ ^ j * ‖x‖ := by positivity
          gcongr
    _ = cX * (d * c * ρ ^ j) ^ 2 * ‖x‖ ^ 2 := by ring
  -- geometric tail bound
  have hρsq : ρ ^ 2 < 1 := by nlinarith
  have hgeom : ∀ T, ∑ j ∈ Finset.range T, (ρ ^ 2) ^ j
      ≤ (1 - ρ ^ 2)⁻¹ := by
    intro T
    have h1 : ∑ j ∈ Finset.range T, (ρ ^ 2) ^ j
        = (1 - (ρ ^ 2) ^ T) / (1 - ρ ^ 2) := by
      rw [geom_sum_eq (ne_of_lt hρsq), ← neg_div_neg_eq]
      ring_nf
    rw [h1]
    have h2 : (0 : ℝ) < 1 - ρ ^ 2 := by linarith
    have h3 : (0 : ℝ) ≤ (ρ ^ 2) ^ T := by positivity
    rw [div_le_iff₀ h2, inv_mul_cancel₀ (ne_of_gt h2)]
    linarith
  -- assemble
  have hρinv : (0 : ℝ) ≤ (1 - ρ ^ 2)⁻¹ := by
    have : (0 : ℝ) < 1 - ρ ^ 2 := by linarith
    positivity
  refine ⟨cL * (d * c) ^ 2 + cW * (d * c) ^ 2 * (1 - ρ ^ 2)⁻¹ + 1,
    ?_, fun T x => ?_⟩
  · have h1 : (0 : ℝ) ≤ cL * (d * c) ^ 2 := by positivity
    have h2 : (0 : ℝ) ≤ cW * (d * c) ^ 2 * (1 - ρ ^ 2)⁻¹ :=
      mul_nonneg (by positivity) hρinv
    linarith
  -- Σ_T ⪯ Π_T
  have hdom := riccatiIter_le_lyapIter (C := C) (A := A) (Qw := Qw) hR hQw hL₀ L T
  have hq1 : quadForm (riccatiIter C R A Qw L₀ T) x
      ≤ quadForm (lyapIter F W L₀ T) x :=
    quadForm_le_quadForm_of_posSemidef_sub hdom x
  -- Π_T unrolled and bounded
  rw [lyapIter_unroll] at hq1
  rw [quadForm_add_left, Matrix.quadForm_sum] at hq1
  have hseed : quadForm (F ^ T * L₀ * (F ^ T)ᵀ) x
      ≤ cL * (d * c) ^ 2 * ‖x‖ ^ 2 := by
    have h := hterm L₀ cL hcL hbL T x
    have hρT : ρ ^ T ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
    have h5 : cL * (d * c * ρ ^ T) ^ 2 ≤ cL * (d * c) ^ 2 := by
      have h6 : (d * c * ρ ^ T) ^ 2 ≤ (d * c) ^ 2 := by
        have h7 : d * c * ρ ^ T ≤ d * c := by
          nlinarith [mul_pos hd0 hc]
        have h8 : (0 : ℝ) ≤ d * c * ρ ^ T := by positivity
        nlinarith
      exact mul_le_mul_of_nonneg_left h6 hcL.le
    calc quadForm (F ^ T * L₀ * (F ^ T)ᵀ) x
        ≤ cL * (d * c * ρ ^ T) ^ 2 * ‖x‖ ^ 2 := h
    _ ≤ cL * (d * c) ^ 2 * ‖x‖ ^ 2 := by
        have := sq_nonneg ‖x‖
        nlinarith
  have hsum : ∑ j ∈ Finset.range T,
        quadForm (F ^ j * W * (F ^ j)ᵀ) x
      ≤ cW * (d * c) ^ 2 * (1 - ρ ^ 2)⁻¹ * ‖x‖ ^ 2 := by
    have h1 : ∀ j ∈ Finset.range T,
        quadForm (F ^ j * W * (F ^ j)ᵀ) x
          ≤ cW * (d * c) ^ 2 * (ρ ^ 2) ^ j * ‖x‖ ^ 2 := by
      intro j _
      have h := hterm W cW hcW hbW j x
      calc quadForm (F ^ j * W * (F ^ j)ᵀ) x
          ≤ cW * (d * c * ρ ^ j) ^ 2 * ‖x‖ ^ 2 := h
      _ = cW * (d * c) ^ 2 * (ρ ^ 2) ^ j * ‖x‖ ^ 2 := by ring
    calc ∑ j ∈ Finset.range T, quadForm (F ^ j * W * (F ^ j)ᵀ) x
        ≤ ∑ j ∈ Finset.range T,
            cW * (d * c) ^ 2 * (ρ ^ 2) ^ j * ‖x‖ ^ 2 :=
          Finset.sum_le_sum h1
    _ = cW * (d * c) ^ 2 * ‖x‖ ^ 2
          * ∑ j ∈ Finset.range T, (ρ ^ 2) ^ j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ cW * (d * c) ^ 2 * ‖x‖ ^ 2 * (1 - ρ ^ 2)⁻¹ := by
        refine mul_le_mul_of_nonneg_left (hgeom T) ?_
        positivity
    _ = cW * (d * c) ^ 2 * (1 - ρ ^ 2)⁻¹ * ‖x‖ ^ 2 := by ring
  have hx2 : (0 : ℝ) ≤ ‖x‖ ^ 2 := sq_nonneg _
  calc quadForm (riccatiIter C R A Qw L₀ T) x
      ≤ quadForm (F ^ T * L₀ * (F ^ T)ᵀ) x
        + ∑ j ∈ Finset.range T, quadForm (F ^ j * W * (F ^ j)ᵀ) x :=
        hq1
  _ ≤ cL * (d * c) ^ 2 * ‖x‖ ^ 2
        + cW * (d * c) ^ 2 * (1 - ρ ^ 2)⁻¹ * ‖x‖ ^ 2 :=
        add_le_add hseed hsum
  _ ≤ (cL * (d * c) ^ 2 + cW * (d * c) ^ 2 * (1 - ρ ^ 2)⁻¹ + 1)
        * ‖x‖ ^ 2 := by nlinarith


section Stabilizing

variable {σ : Type*} [Fintype σ]

/-! ### A uniform bound on the inverse innovation covariance -/

omit [DecidableEq ι] in
/-- Uniform norm bound on innovation inverses over PSD arguments
(`S(Σ) ⪰ R` and Löwner inversion). -/
lemma exists_innovCov_inv_norm_le (hR : R.PosDef) :
    ∃ bR : ℝ, 0 ≤ bR ∧
      ∀ Sg : Matrix ι ι ℝ, Sg.PosSemidef →
        ‖(innovCov C R Sg)⁻¹‖ ≤ bR := by
  obtain ⟨cRi, hcRi, hcRile⟩ := exists_quadForm_le R⁻¹
  refine ⟨(Fintype.card κ : ℝ) ^ 2 * cRi, by positivity,
    fun Sg hSg => ?_⟩
  have hSt : (innovCov C R Sg).PosDef := innovCov_posDef hR hSg
  have hdiff : (innovCov C R Sg - R).PosSemidef := by
    have h1 : innovCov C R Sg - R = C * Sg * Cᵀ := by
      unfold innovCov
      abel
    rw [h1]
    have h := hSg.mul_mul_conjTranspose_same C
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hinv := PosDef.posSemidef_inv_sub_inv hR hSt hdiff
  have hq : ∀ x, quadForm (innovCov C R Sg)⁻¹ x ≤ cRi * ‖x‖ ^ 2 := by
    intro x
    have h1 := quadForm_le_quadForm_of_posSemidef_sub hinv x
    linarith [hcRile x]
  exact Matrix.PosSemidef.norm_le_of_quadForm_le hSt.inv.posSemidef
    hcRi.le hq

omit [DecidableEq ι] in
/-! ### Lipschitz bounds and continuity of the gain chain -/

/-- The innovation inverse is Lipschitz on PSD arguments. -/
lemma exists_innovCov_inv_sub_norm_le (hR : R.PosDef) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ X Y : Matrix ι ι ℝ,
      X.PosSemidef → Y.PosSemidef →
        ‖(innovCov C R X)⁻¹ - (innovCov C R Y)⁻¹‖ ≤ c * ‖X - Y‖ := by
  obtain ⟨bR, hbR, hbRb⟩ := exists_innovCov_inv_norm_le (C := C) hR
  refine ⟨bR * (‖C‖ * ‖Cᵀ‖) * bR, by positivity, fun X Y hX hY => ?_⟩
  have hXPD : (innovCov C R X).PosDef := innovCov_posDef hR hX
  have hYPD : (innovCov C R Y).PosDef := innovCov_posDef hR hY
  have hid : (innovCov C R X)⁻¹ - (innovCov C R Y)⁻¹
      = (innovCov C R X)⁻¹ * (innovCov C R Y - innovCov C R X)
        * (innovCov C R Y)⁻¹ := by
    have h1 : (innovCov C R X)⁻¹ * (innovCov C R Y - innovCov C R X)
        * (innovCov C R Y)⁻¹
        = (innovCov C R X)⁻¹ * (innovCov C R Y * (innovCov C R Y)⁻¹)
          - (innovCov C R X)⁻¹ * innovCov C R X * (innovCov C R Y)⁻¹ := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
      simp only [Matrix.mul_assoc]
    rw [h1, Matrix.mul_nonsing_inv _
        ((Matrix.isUnit_iff_isUnit_det _).mp hYPD.isUnit),
      Matrix.nonsing_inv_mul _
        ((Matrix.isUnit_iff_isUnit_det _).mp hXPD.isUnit),
      Matrix.mul_one, Matrix.one_mul]
  have hdiff : innovCov C R Y - innovCov C R X = C * (Y - X) * Cᵀ := by
    unfold innovCov
    rw [Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [hid]
  calc ‖(innovCov C R X)⁻¹ * (innovCov C R Y - innovCov C R X)
      * (innovCov C R Y)⁻¹‖
      ≤ ‖(innovCov C R X)⁻¹‖ * ‖innovCov C R Y - innovCov C R X‖
        * ‖(innovCov C R Y)⁻¹‖ := Matrix.linfty_opNorm_mul_mul_le _ _ _
  _ ≤ bR * (‖C‖ * ‖X - Y‖ * ‖Cᵀ‖) * bR := by
      have h2 : ‖innovCov C R Y - innovCov C R X‖
          ≤ ‖C‖ * ‖X - Y‖ * ‖Cᵀ‖ := by
        rw [hdiff]
        calc ‖C * (Y - X) * Cᵀ‖
            ≤ ‖C‖ * ‖Y - X‖ * ‖Cᵀ‖ := Matrix.linfty_opNorm_mul_mul_le _ _ _
        _ = ‖C‖ * ‖X - Y‖ * ‖Cᵀ‖ := by rw [norm_sub_rev]
      refine mul_le_mul (mul_le_mul (hbRb X hX) h2
        (norm_nonneg _) hbR) (hbRb Y hY) (norm_nonneg _) ?_
      positivity
  _ = bR * (‖C‖ * ‖Cᵀ‖) * bR * ‖X - Y‖ := by ring

/-- The Kalman gain is Lipschitz on PSD arguments (anchored at `Y`). -/
lemma exists_kalmanGain_sub_norm_le (hR : R.PosDef) {Y : Matrix ι ι ℝ}
    (hY : Y.PosSemidef) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ X : Matrix ι ι ℝ, X.PosSemidef →
      ‖kalmanGain C R X - kalmanGain C R Y‖ ≤ c * ‖X - Y‖ := by
  obtain ⟨bR, hbR, hbRb⟩ := exists_innovCov_inv_norm_le (C := C) hR
  obtain ⟨cI, hcI, hcIb⟩ := exists_innovCov_inv_sub_norm_le (C := C) hR
  refine ⟨‖Cᵀ‖ * bR + ‖Y‖ * ‖Cᵀ‖ * cI, by positivity,
    fun X hX => ?_⟩
  have hid : kalmanGain C R X - kalmanGain C R Y
      = (X - Y) * Cᵀ * (innovCov C R X)⁻¹
        + Y * Cᵀ * ((innovCov C R X)⁻¹ - (innovCov C R Y)⁻¹) := by
    unfold kalmanGain
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [hid]
  refine le_trans (norm_add_le _ _) ?_
  have h1 : ‖(X - Y) * Cᵀ * (innovCov C R X)⁻¹‖
      ≤ ‖X - Y‖ * ‖Cᵀ‖ * bR := by
    calc ‖(X - Y) * Cᵀ * (innovCov C R X)⁻¹‖
        ≤ ‖X - Y‖ * ‖Cᵀ‖ * ‖(innovCov C R X)⁻¹‖ :=
          Matrix.linfty_opNorm_mul_mul_le _ _ _
    _ ≤ ‖X - Y‖ * ‖Cᵀ‖ * bR := by
        refine mul_le_mul_of_nonneg_left (hbRb X hX) ?_
        positivity
  have h2 : ‖Y * Cᵀ * ((innovCov C R X)⁻¹ - (innovCov C R Y)⁻¹)‖
      ≤ ‖Y‖ * ‖Cᵀ‖ * (cI * ‖X - Y‖) := by
    calc ‖Y * Cᵀ * ((innovCov C R X)⁻¹ - (innovCov C R Y)⁻¹)‖
        ≤ ‖Y‖ * ‖Cᵀ‖
          * ‖(innovCov C R X)⁻¹ - (innovCov C R Y)⁻¹‖ :=
          Matrix.linfty_opNorm_mul_mul_le _ _ _
    _ ≤ ‖Y‖ * ‖Cᵀ‖ * (cI * ‖X - Y‖) := by
        refine mul_le_mul_of_nonneg_left (hcIb X Y hX hY) ?_
        positivity
  calc ‖(X - Y) * Cᵀ * (innovCov C R X)⁻¹‖
      + ‖Y * Cᵀ * ((innovCov C R X)⁻¹ - (innovCov C R Y)⁻¹)‖
      ≤ ‖X - Y‖ * ‖Cᵀ‖ * bR + ‖Y‖ * ‖Cᵀ‖ * (cI * ‖X - Y‖) :=
        add_le_add h1 h2
  _ = (‖Cᵀ‖ * bR + ‖Y‖ * ‖Cᵀ‖ * cI) * ‖X - Y‖ := by ring

/-- The closed loop is Lipschitz on PSD arguments (anchored at `Y`). -/
lemma exists_errMap_sub_norm_le (hR : R.PosDef) {A : Matrix ι ι ℝ}
    {Y : Matrix ι ι ℝ} (hY : Y.PosSemidef) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ X : Matrix ι ι ℝ, X.PosSemidef →
      ‖errMap C R A X - errMap C R A Y‖ ≤ c * ‖X - Y‖ := by
  obtain ⟨cK, hcK, hcKb⟩ := exists_kalmanGain_sub_norm_le (C := C) hR hY
  refine ⟨‖A‖ * (cK * ‖C‖), by positivity, fun X hX => ?_⟩
  have hid : errMap C R A X - errMap C R A Y
      = A * ((kalmanGain C R Y - kalmanGain C R X) * C) := by
    unfold errMap
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one,
      Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [hid]
  calc ‖A * ((kalmanGain C R Y - kalmanGain C R X) * C)‖
      ≤ ‖A‖ * ‖(kalmanGain C R Y - kalmanGain C R X) * C‖ :=
        Matrix.linfty_opNorm_mul _ _
  _ ≤ ‖A‖ * (‖kalmanGain C R Y - kalmanGain C R X‖ * ‖C‖) := by
      refine mul_le_mul_of_nonneg_left
        (Matrix.linfty_opNorm_mul _ _) (norm_nonneg A)
  _ ≤ ‖A‖ * (cK * ‖X - Y‖ * ‖C‖) := by
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg A)
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg C)
      rw [norm_sub_rev]
      exact hcKb X hX
  _ = ‖A‖ * (cK * ‖C‖) * ‖X - Y‖ := by ring


omit [DecidableEq ι] in
/-- The inverse innovation covariance is continuous along convergent PSD
sequences. -/
lemma innovCov_inv_tendsto_of_tendsto (hR : R.PosDef)
    {M : ℕ → Matrix ι ι ℝ} {Minf : Matrix ι ι ℝ}
    (hpsd : ∀ T, (M T).PosSemidef) (hMinf : Minf.PosSemidef)
    (hM : Tendsto M atTop (𝓝 Minf)) :
    Tendsto (fun T => (innovCov C R (M T))⁻¹) atTop (𝓝 (innovCov C R Minf)⁻¹) := by
  classical
  obtain ⟨c, -, hc⟩ := exists_innovCov_inv_sub_norm_le (C := C) hR
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (fun T => hc _ _ (hpsd T) hMinf) ?_)
  simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hM).const_mul c

omit [DecidableEq ι] in
/-- The Kalman gain is continuous along convergent PSD sequences. -/
lemma kalmanGain_tendsto_of_tendsto (hR : R.PosDef)
    {M : ℕ → Matrix ι ι ℝ} {Minf : Matrix ι ι ℝ}
    (hpsd : ∀ T, (M T).PosSemidef) (hMinf : Minf.PosSemidef)
    (hM : Tendsto M atTop (𝓝 Minf)) :
    Tendsto (fun T => kalmanGain C R (M T)) atTop (𝓝 (kalmanGain C R Minf)) := by
  classical
  obtain ⟨c, -, hc⟩ := exists_kalmanGain_sub_norm_le (C := C) hR hMinf
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (fun T => hc _ (hpsd T)) ?_)
  simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hM).const_mul c

/-- The error map is continuous along convergent PSD sequences. -/
lemma errMap_tendsto_of_tendsto {A : Matrix ι ι ℝ} (hR : R.PosDef)
    {M : ℕ → Matrix ι ι ℝ} {Minf : Matrix ι ι ℝ}
    (hpsd : ∀ T, (M T).PosSemidef) (hMinf : Minf.PosSemidef)
    (hM : Tendsto M atTop (𝓝 Minf)) :
    Tendsto (fun T => errMap C R A (M T)) atTop (𝓝 (errMap C R A Minf)) := by
  obtain ⟨c, -, hc⟩ := exists_errMap_sub_norm_le (C := C) (A := A) hR hMinf
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (fun T => hc _ (hpsd T)) ?_)
  simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hM).const_mul c

omit [DecidableEq ι] in
/-- Along a norm-convergent PSD sequence, the DARE step converges to
the step at the limit (`riccatiStep_sub_riccatiStep` + uniform loop bounds). -/
lemma riccatiStep_tendsto_of_tendsto {A Qw : Matrix ι ι ℝ}
    (hR : R.PosDef) {M : ℕ → Matrix ι ι ℝ} {Minf : Matrix ι ι ℝ}
    (hpsd : ∀ T, (M T).PosSemidef) (hMinf : Minf.PosSemidef)
    (hM : Tendsto M atTop (𝓝 Minf)) :
    Tendsto (fun T => riccatiStep C R A Qw (M T)) atTop
      (𝓝 (riccatiStep C R A Qw Minf)) := by
  classical
  have h := tendsto_iff_norm_sub_tendsto_zero.mp hM
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  obtain ⟨bR, hbR, hbRb⟩ := exists_innovCov_inv_norm_le (C := C) hR
  obtain ⟨B₀, hB₀⟩ := h.bddAbove_range
  obtain ⟨B, hB, hBb⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ T, ‖M T - Minf‖ ≤ B :=
    ⟨max B₀ 0, le_max_right _ _, fun T => (hB₀ ⟨T, rfl⟩).trans (le_max_left _ _)⟩
  -- uniform bound on the argument norms
  have hMbd : ∀ T, ‖M T‖ ≤ B + ‖Minf‖ := by
    intro T
    calc ‖M T‖ = ‖M T - Minf + Minf‖ := by rw [sub_add_cancel]
    _ ≤ ‖M T - Minf‖ + ‖Minf‖ := norm_add_le _ _
    _ ≤ B + ‖Minf‖ := by linarith [hBb T]
  -- uniform bound on the error-map norms
  have hFbd : ∀ (Sg : Matrix ι ι ℝ), Sg.PosSemidef → ‖Sg‖ ≤ B + ‖Minf‖ →
      ‖errMap C R A Sg‖
        ≤ ‖A‖ + ‖A‖ * ((B + ‖Minf‖) * ‖Cᵀ‖ * bR * ‖C‖) := by
    intro Sg hSg hSgB
    have hSg0 : (0:ℝ) ≤ ‖Sg‖ := norm_nonneg _
    have hBM : (0:ℝ) ≤ B + ‖Minf‖ := le_trans hSg0 hSgB
    have hCt : (0:ℝ) ≤ ‖Cᵀ‖ := norm_nonneg _
    have hK : ‖kalmanGain C R Sg‖ ≤ (B + ‖Minf‖) * ‖Cᵀ‖ * bR := by
      unfold kalmanGain
      calc ‖Sg * Cᵀ * (innovCov C R Sg)⁻¹‖
          ≤ ‖Sg‖ * ‖Cᵀ‖ * ‖(innovCov C R Sg)⁻¹‖ :=
            Matrix.linfty_opNorm_mul_mul_le _ _ _
      _ ≤ (B + ‖Minf‖) * ‖Cᵀ‖ * bR := by
          refine mul_le_mul
            (mul_le_mul_of_nonneg_right hSgB hCt)
            (hbRb Sg hSg) (norm_nonneg _)
            (mul_nonneg hBM hCt)
    have herr : errMap C R A Sg = A - A * (kalmanGain C R Sg * C) := by
      unfold errMap
      rw [Matrix.mul_sub, Matrix.mul_one]
    rw [herr]
    calc ‖A - A * (kalmanGain C R Sg * C)‖
        ≤ ‖A‖ + ‖A * (kalmanGain C R Sg * C)‖ := norm_sub_le _ _
    _ ≤ ‖A‖ + ‖A‖ * ((B + ‖Minf‖) * ‖Cᵀ‖ * bR * ‖C‖) := by
        have h2 : ‖A * (kalmanGain C R Sg * C)‖
            ≤ ‖A‖ * (‖kalmanGain C R Sg‖ * ‖C‖) := by
          calc ‖A * (kalmanGain C R Sg * C)‖
              ≤ ‖A‖ * ‖kalmanGain C R Sg * C‖ :=
                Matrix.linfty_opNorm_mul _ _
          _ ≤ ‖A‖ * (‖kalmanGain C R Sg‖ * ‖C‖) :=
              mul_le_mul_of_nonneg_left
                (Matrix.linfty_opNorm_mul _ _) (norm_nonneg A)
        have h3 : ‖kalmanGain C R Sg‖ * ‖C‖
            ≤ (B + ‖Minf‖) * ‖Cᵀ‖ * bR * ‖C‖ :=
          mul_le_mul_of_nonneg_right hK (norm_nonneg C)
        have h4 := mul_le_mul_of_nonneg_left h3 (norm_nonneg A)
        linarith
  set cF : ℝ := ‖A‖ + ‖A‖ * ((B + ‖Minf‖) * ‖Cᵀ‖ * bR * ‖C‖) with hcF
  have hcF0 : 0 ≤ cF := by
    have h1 : (0:ℝ) ≤ ‖Minf‖ := norm_nonneg _
    have h2 : (0:ℝ) ≤ ‖Cᵀ‖ := norm_nonneg _
    have h3 : (0:ℝ) ≤ ‖C‖ := norm_nonneg _
    have h4 : (0:ℝ) ≤ ‖A‖ := norm_nonneg _
    positivity
  have hbound : ∀ T, ‖riccatiStep C R A Qw (M T)
      - riccatiStep C R A Qw Minf‖
      ≤ cF * ((Fintype.card ι : ℝ) * cF) * ‖M T - Minf‖ := by
    intro T
    rw [riccatiStep_sub_riccatiStep hR (hpsd T) hMinf]
    calc ‖errMap C R A (M T) * (M T - Minf) * (errMap C R A Minf)ᵀ‖
        ≤ ‖errMap C R A (M T)‖ * ‖M T - Minf‖
          * ‖(errMap C R A Minf)ᵀ‖ := Matrix.linfty_opNorm_mul_mul_le _ _ _
    _ ≤ cF * ‖M T - Minf‖ * ((Fintype.card ι : ℝ) * cF) := by
        have h1 := hFbd (M T) (hpsd T) (hMbd T)
        have h3 : ‖errMap C R A Minf‖ ≤ cF := by
          refine hFbd Minf hMinf ?_
          have h4 : (0:ℝ) ≤ B := hB
          linarith
        have h2 : ‖(errMap C R A Minf)ᵀ‖
            ≤ (Fintype.card ι : ℝ) * cF :=
          le_trans (linfty_opNorm_transpose_le _)
            (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
        have h6 : (0:ℝ) ≤ ‖M T - Minf‖ := norm_nonneg _
        refine mul_le_mul ?_ h2 (norm_nonneg _)
          (mul_nonneg hcF0 h6)
        exact mul_le_mul_of_nonneg_right h1 h6
    _ = cF * ((Fintype.card ι : ℝ) * cF) * ‖M T - Minf‖ := by
        ring
  have hlim := h.const_mul (cF * ((Fintype.card ι : ℝ) * cF))
  rw [mul_zero] at hlim
  exact squeeze_zero (fun T => norm_nonneg _) hbound hlim

/-! ### Every PSD fixed point has a Schur loop  -/

/-- **Every PSD fixed point of the DARE has a Schur loop** when the
noise excites all `|λ| ≥ 1` left eigenvectors (stabilizability). The
one-step PBH–Stein kill: at `|μ| ≥ 1` the transported predictor-Joseph
identity over-balances, forcing `(AK)ᵀe = 0` and `Gᵀe = 0`, so `e` is
a left eigenvector of `A` unexcited by `G` — dead by PBH. -/
theorem isSchurStable_errMap_of_fixed {A : Matrix ι ι ℝ} {G : Matrix ι σ ℝ}
    {Qm : Matrix σ σ ℝ} (hR : R.PosDef) (hQ : Qm.PosDef)
    {P : Matrix ι ι ℝ} (hP : P.PosSemidef)
    (hfix : riccatiStep C R A (G * Qm * Gᵀ) P = P)
    (hstab : IsStabilizable (complexify A) (complexify G)) :
    IsSchurStable (errMap C R A P) := by
  classical
  intro μ hμ
  by_contra hlt
  rw [not_lt] at hlt
  have hμt : μ ∈ spectrum ℂ (complexify ((errMap C R A P)ᵀ)) := by
    rw [complexify_transpose]
    exact Matrix.mem_spectrum_transpose_iff.mpr hμ
  obtain ⟨e, hene, heeq⟩ := Matrix.exists_mulVec_eq_smul_of_mem_spectrum hμt
  obtain ⟨er, herdef⟩ : ∃ er, er = fun i => (e i).re := ⟨_, rfl⟩
  obtain ⟨ei, heidef⟩ : ∃ ei, ei = fun i => (e i).im := ⟨_, rfl⟩
  -- real transported eigen-relations
  have hre1 : (errMap C R A P)ᵀ *ᵥ er = μ.re • er - μ.im • ei := by
    rw [herdef, heidef]
    funext i
    have h1 := complexify_mulVec_re ((errMap C R A P)ᵀ) e i
    rw [heeq] at h1
    simp only [Pi.smul_apply, smul_eq_mul, Complex.mul_re] at h1
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [← h1]
  have him1 : (errMap C R A P)ᵀ *ᵥ ei = μ.im • er + μ.re • ei := by
    rw [herdef, heidef]
    funext i
    have h1 := complexify_mulVec_im ((errMap C R A P)ᵀ) e i
    rw [heeq] at h1
    simp only [Pi.smul_apply, smul_eq_mul, Complex.mul_im] at h1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← h1]
    ring
  -- dissipation from the predictor-Joseph fixed point
  have hsym : P.IsHermitian := hP.1
  have hdiss : ∀ x : ι → ℝ,
      quadForm P ((errMap C R A P)ᵀ *ᵥ x)
        = quadForm P x
          - quadForm R ((A * kalmanGain C R P)ᵀ *ᵥ x)
          - quadForm Qm (Gᵀ *ᵥ x) := by
    intro x
    have hF := quadForm_mulVec P ((errMap C R A P)ᵀ) x
    rw [Matrix.transpose_transpose] at hF
    have hK := quadForm_mulVec R ((A * kalmanGain C R P)ᵀ) x
    rw [Matrix.transpose_transpose] at hK
    have hG := quadForm_mulVec Qm (Gᵀ) x
    rw [Matrix.transpose_transpose] at hG
    have h1 : quadForm P x
        = quadForm P ((errMap C R A P)ᵀ *ᵥ x)
          + quadForm R ((A * kalmanGain C R P)ᵀ *ᵥ x)
          + quadForm Qm (Gᵀ *ᵥ x) := by
      conv_lhs => rw [fixed_predictor_stein hR hP hfix]
      rw [quadForm_add_left, quadForm_add_left, hF, hK, hG]
    linarith
  -- the rotation identity (exact, no drift)
  have hrot : quadForm P ((errMap C R A P)ᵀ *ᵥ er)
      + quadForm P ((errMap C R A P)ᵀ *ᵥ ei)
      = (μ.re ^ 2 + μ.im ^ 2)
        * (quadForm P er + quadForm P ei) := by
    rw [hre1, him1]
    have hsub : μ.re • er - μ.im • ei
        = μ.re • er + (-μ.im) • ei := by
      module
    rw [hsub, IsHermitian.quadForm_add hsym,
      IsHermitian.quadForm_add hsym, quadForm_smul_right,
      quadForm_smul_right, quadForm_smul_right, quadForm_smul_right,
      Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_smul,
      dotProduct_smul, smul_dotProduct, smul_dotProduct,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  -- `|μ|² ≥ 1` over-balances: the noise terms vanish
  have hn : 1 ≤ μ.re ^ 2 + μ.im ^ 2 := by
    have h1 : Complex.normSq μ = μ.re * μ.re + μ.im * μ.im :=
      Complex.normSq_apply μ
    have h2 : Complex.normSq μ = ‖μ‖ ^ 2 := by
      rw [Complex.sq_norm]
    nlinarith [hlt]
  have hbal : quadForm R ((A * kalmanGain C R P)ᵀ *ᵥ er)
      + quadForm Qm (Gᵀ *ᵥ er)
      + quadForm R ((A * kalmanGain C R P)ᵀ *ᵥ ei)
      + quadForm Qm (Gᵀ *ᵥ ei) = 0 := by
    have h1 := hdiss er
    have h2 := hdiss ei
    rw [h1, h2] at hrot
    have hq1 := hP.quadForm_nonneg er
    have hq2 := hP.quadForm_nonneg ei
    have hr1 := hR.posSemidef.quadForm_nonneg
      ((A * kalmanGain C R P)ᵀ *ᵥ er)
    have hr2 := hR.posSemidef.quadForm_nonneg
      ((A * kalmanGain C R P)ᵀ *ᵥ ei)
    have hg1 := hQ.posSemidef.quadForm_nonneg (Gᵀ *ᵥ er)
    have hg2 := hQ.posSemidef.quadForm_nonneg (Gᵀ *ᵥ ei)
    nlinarith
  have hr1 := hR.posSemidef.quadForm_nonneg
    ((A * kalmanGain C R P)ᵀ *ᵥ er)
  have hr2 := hR.posSemidef.quadForm_nonneg
    ((A * kalmanGain C R P)ᵀ *ᵥ ei)
  have hg1 := hQ.posSemidef.quadForm_nonneg (Gᵀ *ᵥ er)
  have hg2 := hQ.posSemidef.quadForm_nonneg (Gᵀ *ᵥ ei)
  have hKr : (A * kalmanGain C R P)ᵀ *ᵥ er = 0 :=
    Matrix.PosDef.eq_zero_of_quadForm_eq_zero hR (by linarith)
  have hKi : (A * kalmanGain C R P)ᵀ *ᵥ ei = 0 :=
    Matrix.PosDef.eq_zero_of_quadForm_eq_zero hR (by linarith)
  have hGr : Gᵀ *ᵥ er = 0 :=
    Matrix.PosDef.eq_zero_of_quadForm_eq_zero hQ (by linarith)
  have hGi : Gᵀ *ᵥ ei = 0 :=
    Matrix.PosDef.eq_zero_of_quadForm_eq_zero hQ (by linarith)
  -- recombine and kill by PBH
  have hKc : complexify ((A * kalmanGain C R P)ᵀ) *ᵥ e = 0 := by
    refine complexify_mulVec_eq_zero _ _ ?_ ?_
    · rw [← herdef]; exact hKr
    · rw [← heidef]; exact hKi
  have hGc : complexify (Gᵀ) *ᵥ e = 0 := by
    refine complexify_mulVec_eq_zero _ _ ?_ ?_
    · rw [← herdef]; exact hGr
    · rw [← heidef]; exact hGi
  have hAt : complexify (Aᵀ) *ᵥ e = μ • e := by
    have hFt : (errMap C R A P)ᵀ
        = Aᵀ - Cᵀ * (A * kalmanGain C R P)ᵀ := by
      unfold errMap
      rw [Matrix.transpose_mul, Matrix.transpose_sub,
        Matrix.transpose_one, Matrix.transpose_mul, Matrix.sub_mul,
        Matrix.one_mul, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    have h1 : complexify ((errMap C R A P)ᵀ) *ᵥ e
        = complexify (Aᵀ) *ᵥ e
          - complexify (Cᵀ)
            *ᵥ (complexify ((A * kalmanGain C R P)ᵀ) *ᵥ e) := by
      rw [hFt, complexify_sub, Matrix.sub_mulVec, complexify_mul,
        ← Matrix.mulVec_mulVec]
    rw [hKc, Matrix.mulVec_zero, sub_zero] at h1
    rw [← h1, heeq]
  have h0 : e = 0 := by
    refine hstab μ e hlt ?_ ?_
    · rw [complexify_transpose] at hAt
      exact hAt
    · rw [complexify_transpose] at hGc
      exact hGc
  exact hene h0

/-! ### Uniqueness of stabilizing fixed points -/

/-- Two fixed points with Schur loops coincide: the exact cross-loop
identity `Δ = F^kΔ(F'^k)ᵀ` is squeezed by the geometric decays. -/
theorem eq_of_isSchurStable_errMap {A Qw : Matrix ι ι ℝ}
    (hR : R.PosDef) {P P' : Matrix ι ι ℝ}
    (hP : P.PosSemidef) (hP' : P'.PosSemidef)
    (hfix : riccatiStep C R A Qw P = P)
    (hfix' : riccatiStep C R A Qw P' = P')
    (hS : IsSchurStable (errMap C R A P))
    (hS' : IsSchurStable (errMap C R A P')) :
    P = P' := by
  have hone : P - P'
      = errMap C R A P * (P - P') * (errMap C R A P')ᵀ := by
    conv_lhs => rw [← hfix, ← hfix']
    exact riccatiStep_sub_riccatiStep hR hP hP'
  have hdiff : ∀ k : ℕ, P - P'
      = errMap C R A P ^ k * (P - P')
        * ((errMap C R A P' ^ k)ᵀ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc P - P'
          = errMap C R A P * (P - P') * (errMap C R A P')ᵀ := hone
      _ = errMap C R A P
            * (errMap C R A P ^ k * (P - P')
              * (errMap C R A P' ^ k)ᵀ)
            * (errMap C R A P')ᵀ := by rw [← ih]
      _ = (errMap C R A P * errMap C R A P ^ k) * (P - P')
            * ((errMap C R A P' ^ k)ᵀ * (errMap C R A P')ᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = errMap C R A P ^ (k + 1) * (P - P')
            * ((errMap C R A P' ^ (k + 1))ᵀ) := by
          rw [← pow_succ', ← Matrix.transpose_mul, ← pow_succ']
  obtain ⟨c, ρ, hc, hρ0, hρ1, hpow⟩ := hS.exists_norm_pow_le
  obtain ⟨c', ρ', hc', hρ0', hρ1', hpow'⟩ := hS'.exists_norm_pow_le
  have hbound : ∀ k : ℕ, ‖P - P'‖
      ≤ (c * c' * (Fintype.card ι : ℝ) * ‖P - P'‖) * (ρ * ρ') ^ k := by
    intro k
    calc ‖P - P'‖
        = ‖errMap C R A P ^ k * (P - P')
            * ((errMap C R A P' ^ k)ᵀ)‖ := by rw [← hdiff k]
    _ ≤ ‖errMap C R A P ^ k‖ * ‖P - P'‖
          * ‖(errMap C R A P' ^ k)ᵀ‖ := Matrix.linfty_opNorm_mul_mul_le _ _ _
    _ ≤ (c * ρ ^ k * ‖P - P'‖)
          * ((Fintype.card ι : ℝ) * (c' * ρ' ^ k)) := by
        have h1 := hpow k
        have h3 := hpow' k
        have h6 : (0:ℝ) ≤ ‖P - P'‖ := norm_nonneg _
        have h2 : ‖(errMap C R A P' ^ k)ᵀ‖
            ≤ (Fintype.card ι : ℝ) * (c' * ρ' ^ k) :=
          le_trans (linfty_opNorm_transpose_le _)
            (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
        refine mul_le_mul ?_ h2 (norm_nonneg _) ?_
        · exact mul_le_mul_of_nonneg_right h1 h6
        · have h4 : (0:ℝ) ≤ ρ ^ k := by positivity
          positivity
    _ = (c * c' * (Fintype.card ι : ℝ) * ‖P - P'‖)
          * (ρ * ρ') ^ k := by
        rw [mul_pow]
        ring
  have hρρ : ρ * ρ' < 1 := by nlinarith
  have hρρ0 : 0 ≤ ρ * ρ' := by positivity
  have hlim : Tendsto
      (fun k => (c * c' * (Fintype.card ι : ℝ) * ‖P - P'‖)
        * (ρ * ρ') ^ k) atTop (nhds 0) := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one hρρ0 hρρ
    have h2 := h1.const_mul (c * c' * (Fintype.card ι : ℝ) * ‖P - P'‖)
    simpa using h2
  have hle : ‖P - P'‖ ≤ 0 :=
    ge_of_tendsto hlim (Filter.Eventually.of_forall hbound)
  have h0 : P - P' = 0 := by
    rw [← norm_le_zero_iff]
    exact hle
  exact sub_eq_zero.mp h0

/-! ### Assembly: the stabilizing solution exists -/

/-- **The stabilizing solution exists**: for a detectable,
stabilizable pair with `R, Q ≻ 0`, the zero-seed DARE run converges
to a PSD fixed point with Schur loop — the (unique) stabilizing
solution. -/
theorem exists_stabilizing_riccati_fixed {A : Matrix ι ι ℝ}
    {G : Matrix ι σ ℝ} {Qm : Matrix σ σ ℝ}
    (hR : R.PosDef) (hQ : Qm.PosDef)
    (hdet : IsDetectable (complexify A) (complexify C))
    (hstab : IsStabilizable (complexify A) (complexify G)) :
    ∃ P : Matrix ι ι ℝ, P.PosSemidef
      ∧ riccatiStep C R A (G * Qm * Gᵀ) P = P
      ∧ IsSchurStable (errMap C R A P)
      ∧ Tendsto (riccatiIter C R A (G * Qm * Gᵀ) 0) atTop (𝓝 P) := by
  have hQw : (G * Qm * Gᵀ).PosSemidef := by
    have h := hQ.posSemidef.mul_mul_conjTranspose_same G
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  obtain ⟨b, hb, hbdd⟩ :=
    exists_riccatiIter_quadForm_le_of_isDetectable hR hQw Matrix.PosSemidef.zero hdet
  obtain ⟨P, hPpsd, hdom, htend⟩ := Matrix.exists_tendsto_of_loewner_monotone
    (M := fun T => riccatiIter C R A (G * Qm * Gᵀ) 0 T)
    (fun T => riccatiIter_posSemidef hR hQw Matrix.PosSemidef.zero T)
    (fun T => riccatiIter_zero_mono hR hQw T)
    (fun T x => hbdd T x)
  have hstep := riccatiStep_tendsto_of_tendsto (C := C) (A := A)
    (Qw := G * Qm * Gᵀ) hR
    (fun T => riccatiIter_posSemidef hR hQw Matrix.PosSemidef.zero T)
    hPpsd htend
  -- the limit is a fixed point: the shifted run tends to both `P` and `R(P)`
  have hfix : riccatiStep C R A (G * Qm * Gᵀ) P = P :=
    tendsto_nhds_unique hstep (htend.comp (tendsto_add_atTop_nat 1))
  exact ⟨P, hPpsd, hfix,
    isSchurStable_errMap_of_fixed hR hQ hPpsd hfix hstab, htend⟩

end Stabilizing

end Estimation
