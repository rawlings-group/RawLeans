/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/
import RawLeans.LinearSystems.Stabilization
import RawLeans.LinearSystems.Spectral.Growth
import RawLeans.Matrix.StableSplit

/-!
# Trajectory characterizations of stability, detectability and stabilizability

The library defines stability, detectability and stabilizability spectrally:
through the eigenvalues of `A` and the Hautus (eigenvector) tests. Papers often
state them through trajectories of `x⁺ = A x` instead. This file proves the two
agree for real matrices, so a trajectory hypothesis can be turned into the
library's spectral one and back.

* `isSchurStable_iff_tendsto_pow_mulVec` (T1): `A` is Schur stable iff every
  trajectory `Aᵏ x` tends to zero.
* `isDetectable_complexify_iff_tendsto_pow_mulVec` (T2): `(A, C)` is detectable
  iff every trajectory with identically zero output tends to zero.
* `isStabilizable_complexify_iff_exists_isSchurStable_add_mul` (T3): `(A, B)`
  is stabilizable iff some feedback `K` makes `A + BK` Schur stable, and its
  dual `isDetectable_complexify_iff_exists_isSchurStable_sub_mul`: `(A, C)` is
  detectable iff some output injection `L` makes `A − LC` Schur stable.
* `forall_eq_zero_of_tendsto_iff_one_le_norm` (T4): no nonzero trajectory of
  `A` tends to zero iff every eigenvalue satisfies `1 ≤ |μ|`.

All four rest on one observation (`tendsto_re_im_iff_norm_lt_one`): for an
eigenpair `A v = μ v` of the complexification, the real and imaginary parts of
`v` evolve as the real and imaginary parts of `μᵏ v`, so both decay exactly when
`|μ| < 1`.
-/

set_option linter.style.header false

namespace LinearSystems

open Matrix Filter Topology

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-! ### Eigenvectors and their real and imaginary parts -/

/-- An eigenvector of `A` is an eigenvector of every power `Aᵏ`, with
eigenvalue `μᵏ`. -/
lemma pow_mulVec_eq_pow_smul {A : Matrix ι ι ℂ} {μ : ℂ} {v : ι → ℂ}
    (hAv : A *ᵥ v = μ • v) (k : ℕ) : A ^ k *ᵥ v = μ ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hAv, smul_smul, ← pow_succ]

/-- The real part of an eigenvector evolves as the real part of `μᵏ v`. -/
lemma pow_mulVec_re_of_eigen {A : Matrix ι ι ℝ} {μ : ℂ} {v : ι → ℂ}
    (hAv : complexify A *ᵥ v = μ • v) (k : ℕ) :
    A ^ k *ᵥ (fun j => (v j).re) = fun j => (μ ^ k * v j).re := by
  funext i
  rw [← complexify_mulVec_re, complexify_pow, pow_mulVec_eq_pow_smul hAv, Pi.smul_apply,
    smul_eq_mul]

/-- The imaginary part of an eigenvector evolves as the imaginary part of
`μᵏ v`. -/
lemma pow_mulVec_im_of_eigen {A : Matrix ι ι ℝ} {μ : ℂ} {v : ι → ℂ}
    (hAv : complexify A *ᵥ v = μ • v) (k : ℕ) :
    A ^ k *ᵥ (fun j => (v j).im) = fun j => (μ ^ k * v j).im := by
  funext i
  rw [← complexify_mulVec_im, complexify_pow, pow_mulVec_eq_pow_smul hAv, Pi.smul_apply,
    smul_eq_mul]

/-- **The core equivalence.** For an eigenpair `A v = μ v` of the
complexification with `v ≠ 0`, the trajectories of the real and imaginary parts
of `v` both tend to zero iff `|μ| < 1`. -/
theorem tendsto_re_im_iff_norm_lt_one {A : Matrix ι ι ℝ} {μ : ℂ} {v : ι → ℂ}
    (hv : v ≠ 0) (hAv : complexify A *ᵥ v = μ • v) :
    (Tendsto (fun k => A ^ k *ᵥ fun j => (v j).re) atTop (𝓝 0) ∧
      Tendsto (fun k => A ^ k *ᵥ fun j => (v j).im) atTop (𝓝 0)) ↔ ‖μ‖ < 1 := by
  simp only [pow_mulVec_re_of_eigen hAv, pow_mulVec_im_of_eigen hAv]
  constructor
  · rintro ⟨hre, himag⟩
    obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := Function.ne_iff.mp hv
    have hre_j := (tendsto_pi_nhds.mp hre j)
    have him_j := (tendsto_pi_nhds.mp himag j)
    -- `‖μᵏ vⱼ‖ ≤ |Re| + |Im| → 0`
    have hnorm : Tendsto (fun k => ‖μ ^ k * v j‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => norm_nonneg _)
        (fun k => Complex.norm_le_abs_re_add_abs_im (μ ^ k * v j)) ?_
      simpa using hre_j.abs.add him_j.abs
    by_contra hμ
    have hvj : 0 < ‖v j‖ := norm_pos_iff.mpr hj
    have hlow : ∀ k, ‖v j‖ ≤ ‖μ ^ k * v j‖ := fun k => by
      rw [norm_mul, norm_pow]
      exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (not_lt.mp hμ))
    exact absurd (ge_of_tendsto' hnorm hlow) (not_le.mpr hvj)
  · intro hμ
    have hpow : ∀ j, Tendsto (fun k => μ ^ k * v j) atTop (𝓝 0) := fun j => by
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hμ).mul_const (v j)
    refine ⟨tendsto_pi_nhds.mpr fun j => ?_, tendsto_pi_nhds.mpr fun j => ?_⟩
    · exact (Complex.continuous_re.tendsto 0).comp (hpow j)
    · exact (Complex.continuous_im.tendsto 0).comp (hpow j)

omit [Fintype ι] [DecidableEq ι] in
/-- A complex vector whose real and imaginary parts vanish is zero. -/
lemma eq_zero_of_re_im_eq_zero {v : ι → ℂ} (hre : (fun j => (v j).re) = 0)
    (him : (fun j => (v j).im) = 0) : v = 0 := by
  funext j
  exact Complex.ext (congrFun hre j) (congrFun him j)

/-! ### T1: Schur stability -/

/-- **T1.** A real matrix is Schur stable iff every trajectory of `x⁺ = A x`
tends to zero. -/
theorem isSchurStable_iff_tendsto_pow_mulVec (A : Matrix ι ι ℝ) :
    IsSchurStable A ↔ ∀ x : ι → ℝ, Tendsto (fun k => A ^ k *ᵥ x) atTop (𝓝 0) := by
  constructor
  · intro hA x
    obtain ⟨c, ρ, -, hρ0, hρ1, h⟩ := hA.exists_norm_pow_mulVec_le
    refine squeeze_zero_norm (fun k => h k x) ?_
    simpa [mul_right_comm] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).const_mul c).mul_const ‖x‖
  · intro h μ hμ
    obtain ⟨v, hv, hAv⟩ := exists_mulVec_eq_smul_of_mem_spectrum hμ
    exact (tendsto_re_im_iff_norm_lt_one hv hAv).mp ⟨h _, h _⟩

/-- The trajectories of a Schur-stable matrix decay (T1, forward). -/
theorem IsSchurStable.tendsto_pow_mulVec {A : Matrix ι ι ℝ} (h : IsSchurStable A)
    (x : ι → ℝ) : Tendsto (fun k => A ^ k *ᵥ x) atTop (𝓝 0) :=
  (isSchurStable_iff_tendsto_pow_mulVec A).mp h x

/-- A matrix whose trajectories all decay is Schur stable (T1, backward). -/
theorem isSchurStable_of_tendsto {A : Matrix ι ι ℝ}
    (h : ∀ x : ι → ℝ, Tendsto (fun k => A ^ k *ᵥ x) atTop (𝓝 0)) : IsSchurStable A :=
  (isSchurStable_iff_tendsto_pow_mulVec A).mpr h

/-! ### T2: detectability -/

omit [Fintype κ] in
/-- **T2.** The real pair `(A, C)` is detectable iff every trajectory of
`x⁺ = A x` with identically zero output `C Aᵏ x` tends to zero. -/
theorem isDetectable_complexify_iff_tendsto_pow_mulVec (A : Matrix ι ι ℝ)
    (C : Matrix κ ι ℝ) :
    IsDetectable (complexify A) (complexify C) ↔
      ∀ x : ι → ℝ, (∀ k : ℕ, (C * A ^ k) *ᵥ x = 0) →
        Tendsto (fun k => A ^ k *ᵥ x) atTop (𝓝 0) := by
  constructor
  · exact fun hdet x hx => tendsto_pow_mulVec_of_isDetectable_complexify hdet hx
  · intro h μ v hμ hAv hCv
    by_contra hv
    -- the real and imaginary parts of `v` have zero output
    have hCk : ∀ k : ℕ, complexify C *ᵥ (μ ^ k • v) = 0 := fun k => by
      rw [mulVec_smul, hCv, smul_zero]
    have hre : ∀ k : ℕ, (C * A ^ k) *ᵥ (fun j => (v j).re) = 0 := fun k => by
      funext i
      rw [← mulVec_mulVec, pow_mulVec_re_of_eigen hAv k]
      have := complexify_mulVec_re C (μ ^ k • v) i
      simp only [hCk k, Pi.zero_apply, Complex.zero_re, Pi.smul_apply, smul_eq_mul] at this
      exact this.symm
    have him : ∀ k : ℕ, (C * A ^ k) *ᵥ (fun j => (v j).im) = 0 := fun k => by
      funext i
      rw [← mulVec_mulVec, pow_mulVec_im_of_eigen hAv k]
      have := complexify_mulVec_im C (μ ^ k • v) i
      simp only [hCk k, Pi.zero_apply, Complex.zero_im, Pi.smul_apply, smul_eq_mul] at this
      exact this.symm
    exact absurd ((tendsto_re_im_iff_norm_lt_one hv hAv).mp ⟨h _ hre, h _ him⟩)
      (not_lt.mpr hμ)

/-- Unobserved trajectories of a detectable pair decay (T2, forward), with the
output written `C (Aᵏ x)`. -/
theorem IsDetectable.tendsto_of_output {A : Matrix ι ι ℝ} {C : Matrix κ ι ℝ}
    (h : IsDetectable (complexify A) (complexify C)) (x : ι → ℝ)
    (hx : ∀ k : ℕ, C *ᵥ (A ^ k *ᵥ x) = 0) : Tendsto (fun k => A ^ k *ᵥ x) atTop (𝓝 0) :=
  tendsto_pow_mulVec_of_isDetectable_complexify h fun k => by rw [← mulVec_mulVec]; exact hx k

omit [Fintype κ] in
/-- A pair whose unobserved trajectories decay is detectable (T2, backward). -/
theorem isDetectable_complexify_of_tendsto {A : Matrix ι ι ℝ} {C : Matrix κ ι ℝ}
    (h : ∀ x : ι → ℝ, (∀ k : ℕ, C *ᵥ (A ^ k *ᵥ x) = 0) →
      Tendsto (fun k => A ^ k *ᵥ x) atTop (𝓝 0)) :
    IsDetectable (complexify A) (complexify C) :=
  (isDetectable_complexify_iff_tendsto_pow_mulVec A C).mpr fun x hx =>
    h x fun k => by rw [mulVec_mulVec]; exact hx k

/-! ### T3: stabilizability by feedback, detectability by output injection -/

/-- **T3.** The real pair `(A, B)` is stabilizable iff some feedback gain `K`
makes `A + B K` Schur stable. -/
theorem isStabilizable_complexify_iff_exists_isSchurStable_add_mul (A : Matrix ι ι ℝ)
    (B : Matrix ι κ ℝ) :
    IsStabilizable (complexify A) (complexify B) ↔
      ∃ K : Matrix κ ι ℝ, IsSchurStable (A + B * K) := by
  refine ⟨exists_isSchurStable_add_mul A B, ?_⟩
  rintro ⟨K, hK⟩ μ v hμ hAv hBv
  by_contra hv
  -- `v` is a left eigenvector of `A + B K` with the same eigenvalue
  have hcl : complexify (A + B * K)ᵀ *ᵥ v = μ • v := by
    rw [complexify_transpose, complexify_add, complexify_mul, transpose_add, transpose_mul,
      add_mulVec, ← mulVec_mulVec, hBv, mulVec_zero, add_zero, hAv]
  exact absurd (hK.transpose μ (mem_spectrum_of_mulVec_eq_smul hv hcl)) (not_lt.mpr hμ)

/-- **T3, dual.** The real pair `(A, C)` is detectable iff some output
injection `L` makes `A − L C` Schur stable. -/
theorem isDetectable_complexify_iff_exists_isSchurStable_sub_mul (A : Matrix ι ι ℝ)
    (C : Matrix κ ι ℝ) :
    IsDetectable (complexify A) (complexify C) ↔
      ∃ L : Matrix ι κ ℝ, IsSchurStable (A - L * C) := by
  refine ⟨exists_isSchurStable_sub_mul A C, ?_⟩
  rintro ⟨L, hL⟩ μ v hμ hAv hCv
  by_contra hv
  have hcl : complexify (A - L * C) *ᵥ v = μ • v := by
    rw [complexify_sub, complexify_mul, sub_mulVec, ← mulVec_mulVec, hCv, mulVec_zero,
      sub_zero, hAv]
  exact absurd (hL μ (mem_spectrum_of_mulVec_eq_smul hv hcl)) (not_lt.mpr hμ)

/-! ### T4: antistability -/

/-- **No decay for modes on or outside the unit circle**, over any index type:
if every eigenvalue of `A` satisfies `1 ≤ |μ|` and `Aᵏ x → 0`, then `x = 0`.
The `Fin n` case is `eq_zero_of_tendsto_pow_mulVec`; this transfers it along
an enumeration of `ι`. -/
theorem eq_zero_of_tendsto_pow_mulVec' {A : Matrix ι ι ℝ}
    (hA : ∀ μ ∈ spectrum ℂ (complexify A), 1 ≤ ‖μ‖) {x : ι → ℝ}
    (hx : Tendsto (fun k => A ^ k *ᵥ x) atTop (𝓝 0)) : x = 0 := by
  set e := Fintype.equivFin ι
  set B : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℝ := A.submatrix e.symm e.symm
  have hB : ∀ μ ∈ spectrum ℂ (complexify B), 1 ≤ ‖μ‖ := fun μ hμ =>
    hA μ (by rwa [spectrum_complexify_submatrix_equiv] at hμ)
  have hBk : ∀ k : ℕ, B ^ k = (A ^ k).submatrix e.symm e.symm := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, submatrix_mul_equiv, ← pow_succ]
  have hpow : ∀ k : ℕ, B ^ k *ᵥ (x ∘ e.symm) = (A ^ k *ᵥ x) ∘ e.symm := fun k => by
    rw [hBk, submatrix_mulVec_equiv, Equiv.symm_symm, Function.comp_assoc,
      Equiv.symm_comp_self, Function.comp_id]
  have hxB : Tendsto (fun k => B ^ k *ᵥ (x ∘ e.symm)) atTop (𝓝 0) := by
    simp only [hpow]
    exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mp hx (e.symm i)
  have h0 := eq_zero_of_tendsto_pow_mulVec B hB hxB
  funext i
  simpa using congrFun h0 (e i)

/-- **T4.** No nonzero trajectory of `x⁺ = A x` tends to zero iff every
eigenvalue of `A` lies on or outside the unit circle. -/
theorem forall_eq_zero_of_tendsto_iff_one_le_norm (A : Matrix ι ι ℝ) :
    (∀ x : ι → ℝ, Tendsto (fun k => A ^ k *ᵥ x) atTop (𝓝 0) → x = 0) ↔
      ∀ μ ∈ spectrum ℂ (complexify A), 1 ≤ ‖μ‖ := by
  constructor
  · intro h μ hμ
    by_contra hlt
    obtain ⟨v, hv, hAv⟩ := exists_mulVec_eq_smul_of_mem_spectrum hμ
    obtain ⟨hre, him⟩ := (tendsto_re_im_iff_norm_lt_one hv hAv).mpr (not_le.mp hlt)
    exact hv (eq_zero_of_re_im_eq_zero (h _ hre) (h _ him))
  · exact fun hA x hx => eq_zero_of_tendsto_pow_mulVec' hA hx

/-! ### The stable subspace decays -/

/-- **Trajectories in the stable subspace decay.** If `x` lies in the range of
the stable spectral projection of `A`, then `Aᵏ x → 0`.

Read the antistable projection as an output: it vanishes along every orbit
from the stable subspace, and `(A, antiProj A)` is detectable, because an
unstable eigenvector that `antiProj A` kills lies in the stable range, where
the stable factor of the characteristic polynomial annihilates it. -/
theorem tendsto_pow_mulVec_of_mem_stableSubspace {A : Matrix ι ι ℝ} {x : ι → ℝ}
    (hx : x ∈ stableSubspace A) : Tendsto (fun k => A ^ k *ᵥ x) atTop (𝓝 0) := by
  have hdet : IsDetectable (complexify A) (complexify (antiProj A)) := by
    intro μ v hμ hAv hPv
    -- `v` lies in the range of the stable projection
    have hv : complexify (stabProj A) *ᵥ v = v := by
      have h := congrArg (fun M => complexify M *ᵥ v) (stabProj_add_antiProj A)
      simpa [complexify_add, add_mulVec, hPv, complexify_one] using h
    have h0 : Polynomial.aeval (complexify A) (charpolyStable (complexify A)) *ᵥ v = 0 := by
      rw [← hv, mulVec_mulVec, aeval_charpolyStable_mul_stabProj, zero_mulVec]
    rw [aeval_mulVec_of_mulVec_eq_smul hAv] at h0
    rcases smul_eq_zero.mp h0 with h | h
    · exact absurd (norm_lt_one_of_isRoot_charpolyStable h) (not_lt.mpr hμ)
    · exact h
  obtain ⟨w, rfl⟩ := hx
  refine tendsto_pow_mulVec_of_isDetectable_complexify hdet fun k => ?_
  -- `antiProj` commutes with `A` and kills the range of `stabProj`
  have hcomm : antiProj A * A ^ k = A ^ k * antiProj A := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← antiProj_comm,
        ← Matrix.mul_assoc]
  have hkill : antiProj A * stabProj A = 0 := by
    have h := congrArg (fun M => antiProj A * M) (stabProj_add_antiProj A)
    simp only [Matrix.mul_add, antiProj_mul_self, Matrix.mul_one] at h
    exact (add_eq_right).mp h
  change (antiProj A * A ^ k) *ᵥ (stabProj A *ᵥ w) = 0
  rw [hcomm, mulVec_mulVec, Matrix.mul_assoc, hkill, Matrix.mul_zero, zero_mulVec]

/-! ### Examples -/

/-- With a scalar input that acts on the state directly, every scalar system
is stabilizable: the feedback `K = −A` makes `A + K = 0` (T3, with T1 for
the Schur stability of `0`). -/
example (A : Matrix (Fin 1) (Fin 1) ℝ) :
    IsStabilizable (complexify A) (complexify (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  refine (isStabilizable_complexify_iff_exists_isSchurStable_add_mul A 1).mpr ⟨-A, ?_⟩
  rw [Matrix.one_mul, add_neg_cancel, isSchurStable_iff_tendsto_pow_mulVec]
  intro x
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [zero_pow (by omega), zero_mulVec]

/-- The identity is not Schur stable, and T4 sees it: no nonzero trajectory of
`x⁺ = x` decays, since every trajectory is constant. -/
example : ∀ μ ∈ spectrum ℂ (complexify (1 : Matrix (Fin 1) (Fin 1) ℝ)), 1 ≤ ‖μ‖ := by
  refine (forall_eq_zero_of_tendsto_iff_one_le_norm _).mp fun x hx => ?_
  simpa using hx

end LinearSystems
