/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/
import RawLeans.Matrix.Complexify
import RawLeans.Matrix.Eigen
import RawLeans.Matrix.Recurrence
import RawLeans.Matrix.EuclideanNorm
import RawLeans.Matrix.Norm
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Schur stability

A real square matrix `A` is *Schur stable* when every complex eigenvalue lies
strictly inside the unit disc. This is the discrete-time stability notion the
`Estimation` track is built on: stabilizing feedbacks `A + BK` and output
injections `A − LC` are Schur, and Schur stability is exactly geometric decay
of the powers `A ^ k`.

Main results:

* `LinearSystems.IsSchurStable` — the defining predicate, via `spectrum ℂ`.
* `LinearSystems.isSchurStable_iff_spectralRadius_lt_one` — the
  `spectralRadius` form.
* `LinearSystems.exists_norm_pow_le_of_spectrum_lt_one` — geometric decay
  `‖M ^ k‖ ≤ c * ρ ^ k` with `ρ < 1` for complex matrices with spectrum in
  the open unit disc (the Gelfand-formula core).
* `LinearSystems.IsSchurStable.exists_norm_pow_le` — Schur stability implies
  `‖A ^ k‖ ≤ c * ρ ^ k` for real matrices (delegates to the complex version
  via `complexify`).
* `LinearSystems.IsSchurStable.transpose` — invariance under transposition.
* `LinearSystems.isSchurStable_iff_exists_norm_pow_le` — Schur stability is
  exactly geometric decay of the powers (the converse by the eigenvector
  argument).
* `LinearSystems.IsSchurStable.exists_opNorm₂_pow_le` — the same decay in the
  spectral norm, `‖Aᵏ‖₂ ≤ cρᵏ` with `c ≥ 1`.
* `LinearSystems.exists_norm_pow_le_of_spectralRadius_complexify_lt` — decay
  at every rate above the spectral radius: `ρ(A) < γ` gives `‖Aᵏ‖ ≤ c γᵏ`
  (Gelfand's formula), with the complex form
  `LinearSystems.exists_norm_pow_le_of_spectralRadius_lt`, the pointwise form
  `LinearSystems.exists_norm_pow_le_of_forall_norm_lt`, a rate below one for a
  Schur matrix (`LinearSystems.IsSchurStable.exists_spectralRadius_lt`),
  finiteness of the spectral radius (`LinearSystems.spectralRadius_ne_top`),
  and the induced Stein operator `δ ↦ AᵏδAᵏᵀ` at the squared rate
  (`LinearSystems.exists_norm_stein_pow_le_of_spectralRadius_complexify_lt`).

Norm conventions: matrix norms in this file are the `L∞` operator norm
(`Matrix.Norms.Operator`), vector norms the sup norm; by finite-dimensional
norm equivalence the *existence* statements are norm-independent.
-/

namespace LinearSystems

open Matrix Filter

open scoped Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A real square matrix is **Schur stable** if every eigenvalue of its
complexification lies strictly inside the unit disc of `ℂ`. -/
def IsSchurStable (A : Matrix ι ι ℝ) : Prop :=
  ∀ μ ∈ spectrum ℂ (complexify A), ‖μ‖ < 1

/-- The zero matrix is Schur stable: its only eigenvalue is `0`. -/
example : IsSchurStable (0 : Matrix (Fin 1) (Fin 1) ℝ) := by
  intro μ hμ
  rw [complexify_zero, spectrum.zero_eq, Set.mem_singleton_iff] at hμ
  simp [hμ]

/-- With an empty index type the matrix algebra is trivial and the spectrum
is empty. -/
private lemma spectrum_complexify_eq_empty (A : Matrix ι ι ℝ)
    (hn : IsEmpty ι) : spectrum ℂ (complexify A) = ∅ := by
  have : Subsingleton (Matrix ι ι ℂ) :=
    ⟨fun M N => by ext i j; exact (hn.false i).elim⟩
  exact spectrum.of_subsingleton _

/-- If every element of the spectrum has norm < 1, then `spectralRadius < 1`.
Handles the `isEmpty`/`Nonempty` dispatch on the index type. -/
private lemma spectralRadius_lt_one_of_forall_norm_lt {M : Matrix ι ι ℂ}
    (hM : ∀ μ ∈ spectrum ℂ M, ‖μ‖ < 1) :
    spectralRadius ℂ M < 1 := by
  rcases isEmpty_or_nonempty ι with hn | hn
  · have : Subsingleton (Matrix ι ι ℂ) :=
      ⟨fun P Q => by ext i j; exact (hn.false i).elim⟩
    rw [spectralRadius, spectrum.of_subsingleton (a := M)]
    simp
  · have : Nontrivial (Matrix ι ι ℂ) := by
      refine ⟨0, 1, fun h => ?_⟩
      obtain ⟨i⟩ := hn
      have hdiagonal := congrFun (congrFun h i) i
      simp at hdiagonal
    have hspectrum_nnnorm_lt : ∀ z ∈ spectrum ℂ M, ‖z‖₊ < 1 := fun z hz => by
      simpa [← NNReal.coe_lt_coe] using hM z hz
    simpa using spectrum.spectralRadius_lt_of_forall_lt M hspectrum_nnnorm_lt

/-- Schur stability is equivalent to `spectralRadius ℂ A < 1`. -/
theorem isSchurStable_iff_spectralRadius_lt_one (A : Matrix ι ι ℝ) :
    IsSchurStable A ↔ spectralRadius ℂ (complexify A) < 1 := by
  constructor
  · exact spectralRadius_lt_one_of_forall_norm_lt
  · intro hrad μ hμ
    have hle : (‖μ‖₊ : ENNReal) ≤ spectralRadius ℂ (complexify A) :=
      le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ (complexify A)) => (‖k‖₊ : ENNReal)) μ hμ
    have hnorm_lt : ‖μ‖₊ < 1 := ENNReal.coe_lt_one_iff.mp (lt_of_le_of_lt hle hrad)
    exact_mod_cast hnorm_lt

/-- **Geometric decay for complex matrices** with spectrum inside the
open unit disc. The Gelfand-formula core: pick `r` between the spectral
radius and `1`, use the `limsup` root bound to get `‖M ^ k‖ ≤ r ^ k`
eventually, then absorb the finite prefix into a multiplicative constant. -/
theorem exists_norm_pow_le_of_spectrum_lt_one {M : Matrix ι ι ℂ}
    (hM : ∀ μ ∈ spectrum ℂ M, ‖μ‖ < 1) :
    ∃ c ρ : ℝ, 0 < c ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k : ℕ, ‖M ^ k‖ ≤ c * ρ ^ k := by
  -- stage: establish spectralRadius < 1 from the pointwise hypothesis
  have hrad : spectralRadius ℂ M < 1 := spectralRadius_lt_one_of_forall_norm_lt hM
  -- stage: pick r with spectralRadius < r < 1
  obtain ⟨r, hrad_lt_r, hr_lt_one⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hrad
  have hr0 : 0 < r := ENNReal.coe_pos.mp (lt_of_le_of_lt bot_le hrad_lt_r)
  have hrlt1 : (r : ℝ) < 1 := by exact_mod_cast hr_lt_one
  -- stage: Gelfand limsup bound gives ‖M ^ k‖^(1/k) < r eventually
  have hev : ∀ᶠ k : ℕ in atTop,
      (‖M ^ k‖₊ : ENNReal) ^ (1 / (k : ℝ)) < (r : ENNReal) :=
    Filter.eventually_lt_of_limsup_lt
      (lt_of_le_of_lt
        (spectrum.limsup_pow_nnnorm_pow_one_div_le_spectralRadius M) hrad_lt_r)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hev
  -- stage: convert the root bound into ‖M ^ k‖ ≤ r ^ k for k ≥ K + 1
  have heventual_pow_bound : ∀ k : ℕ, K + 1 ≤ k → ‖M ^ k‖ ≤ (r : ℝ) ^ k := by
    intro k hk
    have hknz : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hroot_bound := hK k (le_trans (Nat.le_succ K) hk)
    have hpowered_bound : ((‖M ^ k‖₊ : ENNReal) ^ (1 / (k : ℝ))) ^ (k : ℝ)
        ≤ ((r : ENNReal)) ^ (k : ℝ) :=
      ENNReal.rpow_le_rpow hroot_bound.le (Nat.cast_nonneg k)
    rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hknz,
      ENNReal.rpow_one, ENNReal.rpow_natCast] at hpowered_bound
    have hpow_bound : ‖M ^ k‖₊ ≤ r ^ k := by exact_mod_cast hpowered_bound
    calc ‖M ^ k‖ = ((‖M ^ k‖₊ : ℝ)) := rfl
    _ ≤ ((r ^ k : NNReal) : ℝ) := by exact_mod_cast hpow_bound
    _ = (r : ℝ) ^ k := by push_cast; ring
  -- stage: absorb the finite prefix into the constant
  set ρ : ℝ := (r : ℝ)
  refine ⟨1 + ∑ j ∈ Finset.range (K + 1), ‖M ^ j‖ / ρ ^ j, ρ,
    by positivity, hr0, hrlt1, fun k => ?_⟩
  rcases lt_or_ge k (K + 1) with hk | hk
  · -- k in the finite prefix: its own term of the sum dominates.
    have hterm : ‖M ^ k‖ / ρ ^ k
        ≤ ∑ j ∈ Finset.range (K + 1), ‖M ^ j‖ / ρ ^ j :=
      Finset.single_le_sum (f := fun j => ‖M ^ j‖ / ρ ^ j)
        (fun j _ => by positivity) (Finset.mem_range.mpr hk)
    have hpow : (0 : ℝ) < ρ ^ k := by positivity
    calc ‖M ^ k‖ = ‖M ^ k‖ / ρ ^ k * ρ ^ k := by field_simp
    _ ≤ (1 + ∑ j ∈ Finset.range (K + 1), ‖M ^ j‖ / ρ ^ j) * ρ ^ k := by
        have hnormalized_le : ‖M ^ k‖ / ρ ^ k
            ≤ 1 + ∑ j ∈ Finset.range (K + 1), ‖M ^ j‖ / ρ ^ j :=
          le_trans hterm (by linarith)
        exact mul_le_mul_of_nonneg_right hnormalized_le hpow.le
  · -- k beyond the prefix: the Gelfand bound applies and the constant is ≥ 1.
    have htail_bound : ‖M ^ k‖ ≤ ρ ^ k := heventual_pow_bound k hk
    have hconstant_ge_one :
        (1 : ℝ) ≤ 1 + ∑ j ∈ Finset.range (K + 1), ‖M ^ j‖ / ρ ^ j := by
      have hsum_nonneg :
          (0 : ℝ) ≤ ∑ j ∈ Finset.range (K + 1), ‖M ^ j‖ / ρ ^ j :=
        Finset.sum_nonneg fun j _ => by positivity
      linarith
    calc ‖M ^ k‖ ≤ ρ ^ k := htail_bound
    _ = 1 * ρ ^ k := (one_mul _).symm
    _ ≤ (1 + ∑ j ∈ Finset.range (K + 1), ‖M ^ j‖ / ρ ^ j) * ρ ^ k :=
        mul_le_mul_of_nonneg_right hconstant_ge_one (by positivity)

/-- **Schur stability implies geometric decay of powers.** If every eigenvalue
of `A` lies strictly inside the unit disc, then `‖A ^ k‖ ≤ c * ρ ^ k` for some
`c > 0` and `ρ ∈ (0, 1)`, in the `L∞` operator norm. Delegates to the complex
Gelfand argument (`exists_norm_pow_le_of_spectrum_lt_one`) applied to
`complexify A`, transferring the operator norm via `linfty_opNorm_complexify`. -/
theorem IsSchurStable.exists_norm_pow_le {A : Matrix ι ι ℝ}
    (hA : IsSchurStable A) :
    ∃ c ρ : ℝ, 0 < c ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k : ℕ, ‖A ^ k‖ ≤ c * ρ ^ k := by
  -- Apply the complex Gelfand argument to complexify A, then transfer the norm.
  obtain ⟨c, ρ, hc, hρ0, hρ1, hbound⟩ := exists_norm_pow_le_of_spectrum_lt_one hA
  exact ⟨c, ρ, hc, hρ0, hρ1, fun k => by
    have := hbound k
    rwa [← complexify_pow, linfty_opNorm_complexify] at this⟩

/-- Schur stability is invariant under transposition (the spectrum is). -/
lemma IsSchurStable.transpose {A : Matrix ι ι ℝ}
    (hA : IsSchurStable A) : IsSchurStable Aᵀ := by
  intro μ hμ
  refine hA μ ?_
  rcases isEmpty_or_nonempty ι with hn | hn
  · exfalso
    rw [spectrum_complexify_eq_empty Aᵀ hn] at hμ
    exact absurd hμ (Set.notMem_empty μ)
  · rw [Matrix.mem_spectrum_iff_isRoot_charpoly] at hμ ⊢
    rwa [show complexify Aᵀ = (complexify A)ᵀ from rfl,
      Matrix.charpoly_transpose] at hμ

/-! ### The converse: geometric decay implies Schur stability -/

/-- **Geometric decay of powers implies Schur stability.** The converse
direction, by the eigenvector argument: an eigenvalue on or outside the unit
circle would make `‖A ^ k *ᵥ v‖` non-decaying. -/
theorem isSchurStable_of_norm_pow_le {A : Matrix ι ι ℝ} {c ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (h : ∀ k : ℕ, ‖A ^ k‖ ≤ c * ρ ^ k) :
    IsSchurStable A := by
  intro μ hμ
  by_contra hge
  push Not at hge
  -- Extract an eigenvector for `μ`.
  have hspec : μ ∈ spectrum ℂ (Matrix.toLin' (complexify A)) := by
    rw [Matrix.spectrum_toLin']
    exact hμ
  have heig : Module.End.HasEigenvalue (Matrix.toLin' (complexify A)) μ :=
    Module.End.hasEigenvalue_iff_mem_spectrum.mpr hspec
  obtain ⟨v, hv⟩ := heig.exists_hasEigenvector
  have hAv : complexify A *ᵥ v = μ • v := by
    have := hv.apply_eq_smul
    rwa [Matrix.toLin'_apply] at this
  have hpow : ∀ k : ℕ, complexify A ^ k *ᵥ v = μ ^ k • v :=
    Matrix.pow_mulVec_eq_pow_smul_of_mulVec_eq_smul hAv
  have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv.2
  -- The eigenvalue bound `‖μ‖ ^ k ≤ c * ρ ^ k`.
  have hμk : ∀ k : ℕ, ‖μ‖ ^ k ≤ c * ρ ^ k := by
    intro k
    have h1 : ‖μ‖ ^ k * ‖v‖ = ‖complexify A ^ k *ᵥ v‖ := by
      rw [hpow, norm_smul, norm_pow]
    have h2 : ‖complexify A ^ k *ᵥ v‖ ≤ ‖complexify A ^ k‖ * ‖v‖ :=
      Matrix.linfty_opNorm_mulVec _ _
    have h3 : ‖complexify A ^ k‖ = ‖A ^ k‖ := by
      rw [← complexify_pow, linfty_opNorm_complexify]
    have h4 : ‖μ‖ ^ k * ‖v‖ ≤ c * ρ ^ k * ‖v‖ := by
      rw [h1]
      exact le_trans h2 (by rw [h3]; exact mul_le_mul_of_nonneg_right (h k) hvnorm.le)
    exact le_of_mul_le_mul_right h4 hvnorm
  -- But `1 ≤ ‖μ‖ ^ k` while `c * ρ ^ k → 0`.
  have h1k : ∀ k : ℕ, (1 : ℝ) ≤ c * ρ ^ k := fun k =>
    le_trans (one_le_pow₀ hge) (hμk k)
  have htend : Tendsto (fun k : ℕ => c * ρ ^ k) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul c
  have hev : ∀ᶠ k : ℕ in atTop, c * ρ ^ k < 1 :=
    htend.eventually_lt_const one_pos
  obtain ⟨k, hk⟩ := hev.exists
  exact absurd (h1k k) (not_le.mpr hk)

/-- **Schur stability iff geometric decay of powers**, packaged. -/
theorem isSchurStable_iff_exists_norm_pow_le (A : Matrix ι ι ℝ) :
    IsSchurStable A
      ↔ ∃ c ρ : ℝ, 0 < c ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k : ℕ, ‖A ^ k‖ ≤ c * ρ ^ k := by
  constructor
  · exact IsSchurStable.exists_norm_pow_le
  · rintro ⟨c, ρ, _, hρ0, hρ1, h⟩
    exact isSchurStable_of_norm_pow_le hρ0.le hρ1 h

/-- Powers of a Schur-stable matrix send any vector to zero geometrically:
`‖A ^ k *ᵥ x‖ ≤ c * ρ ^ k * ‖x‖`. -/
theorem IsSchurStable.exists_norm_pow_mulVec_le {A : Matrix ι ι ℝ}
    (hA : IsSchurStable A) :
    ∃ c ρ : ℝ, 0 < c ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ (k : ℕ) (x : ι → ℝ), ‖A ^ k *ᵥ x‖ ≤ c * ρ ^ k * ‖x‖ := by
  obtain ⟨c, ρ, hc, hρ0, hρ1, h⟩ := hA.exists_norm_pow_le
  refine ⟨c, ρ, hc, hρ0, hρ1, fun k x => ?_⟩
  calc ‖A ^ k *ᵥ x‖ ≤ ‖A ^ k‖ * ‖x‖ := Matrix.linfty_opNorm_mulVec _ _
  _ ≤ c * ρ ^ k * ‖x‖ := mul_le_mul_of_nonneg_right (h k) (norm_nonneg x)

/-- Schur stability is invariant under transposition. -/
@[simp]
lemma isSchurStable_transpose_iff {A : Matrix ι ι ℝ} :
    IsSchurStable Aᵀ ↔ IsSchurStable A :=
  ⟨fun h => by simpa using h.transpose, IsSchurStable.transpose⟩

/-! ### Decay in the spectral norm -/

section SpectralNorm

open Matrix

open scoped Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **A Schur matrix decays geometrically in the spectral norm**: there are
`c ≥ 1` and `ρ ∈ (0, 1)` with `‖Aᵏ‖₂ ≤ cρᵏ` for every `k`. The `ℓ∞` bound of
`IsSchurStable.exists_norm_pow_le` transfers with the factor `√|ι|`. -/
theorem IsSchurStable.exists_opNorm₂_pow_le {A : Matrix ι ι ℝ} (hA : IsSchurStable A) :
    ∃ c ρ : ℝ, 1 ≤ c ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k : ℕ, opNorm₂ (A ^ k) ≤ c * ρ ^ k := by
  obtain ⟨c, ρ, -, hρ0, hρ1, hpow⟩ := hA.exists_norm_pow_le
  refine ⟨max 1 (Real.sqrt (Fintype.card ι) * c), ρ, le_max_left _ _, hρ0, hρ1, fun k => ?_⟩
  calc opNorm₂ (A ^ k) ≤ Real.sqrt (Fintype.card ι) * ‖A ^ k‖ :=
        opNorm₂_le_sqrt_card_mul_linfty _
    _ ≤ Real.sqrt (Fintype.card ι) * (c * ρ ^ k) :=
        mul_le_mul_of_nonneg_left (hpow k) (Real.sqrt_nonneg _)
    _ ≤ max 1 (Real.sqrt (Fintype.card ι) * c) * ρ ^ k := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hρ0.le _)

end SpectralNorm

end LinearSystems

/-! ### Geometric decay at every rate above the spectral radius -/

namespace LinearSystems

open Matrix Filter

open scoped Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Geometric decay at every rate above the spectral radius** (complex
matrices): if `ρ(M) < γ` then `‖Mᵏ‖ ≤ c γᵏ` for some `c ≥ 1`. Gelfand's formula
gives `‖Mᵏ‖ ≤ γᵏ` for all large `k`; the constant absorbs the earlier powers. -/
theorem exists_norm_pow_le_of_spectralRadius_lt {M : Matrix ι ι ℂ} {γ : ℝ}
    (hγ : spectralRadius ℂ M < ENNReal.ofReal γ) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ k : ℕ, ‖M ^ k‖ ≤ c * γ ^ k := by
  have hγ0 : 0 < γ := ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hγ)
  -- Gelfand: eventually `‖Mᵏ‖^{1/k} < γ`
  have hev : ∀ᶠ k : ℕ in atTop, (‖M ^ k‖₊ : ENNReal) ^ (1 / (k : ℝ)) < ENNReal.ofReal γ :=
    Filter.eventually_lt_of_limsup_lt
      (lt_of_le_of_lt (spectrum.limsup_pow_nnnorm_pow_one_div_le_spectralRadius M) hγ)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hev
  -- hence `‖Mᵏ‖ ≤ γᵏ` beyond `K`
  have htail : ∀ k : ℕ, K + 1 ≤ k → ‖M ^ k‖ ≤ γ ^ k := by
    intro k hk
    have hknz : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hroot := hK k (by omega)
    have hpow : ((‖M ^ k‖₊ : ENNReal) ^ (1 / (k : ℝ))) ^ (k : ℝ)
        ≤ (ENNReal.ofReal γ) ^ (k : ℝ) :=
      ENNReal.rpow_le_rpow hroot.le (Nat.cast_nonneg k)
    rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hknz, ENNReal.rpow_one,
      ENNReal.rpow_natCast, ← ENNReal.ofReal_pow hγ0.le] at hpow
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hpow
    rwa [ENNReal.toReal_ofReal (pow_nonneg hγ0.le k), ENNReal.coe_toReal, coe_nnnorm] at h
  -- the earlier powers go into the constant
  refine ⟨1 + ∑ j ∈ Finset.range (K + 1), ‖M ^ j‖ / γ ^ j, ?_, fun k => ?_⟩
  · have := Finset.sum_nonneg fun j (_ : j ∈ Finset.range (K + 1)) =>
      div_nonneg (norm_nonneg (M ^ j)) (pow_nonneg hγ0.le j)
    linarith
  have hsum0 : 0 ≤ ∑ j ∈ Finset.range (K + 1), ‖M ^ j‖ / γ ^ j :=
    Finset.sum_nonneg fun j _ => div_nonneg (norm_nonneg _) (pow_nonneg hγ0.le j)
  have hγk : 0 < γ ^ k := pow_pos hγ0 k
  rcases lt_or_ge k (K + 1) with hk | hk
  · have hterm : ‖M ^ k‖ / γ ^ k ≤ ∑ j ∈ Finset.range (K + 1), ‖M ^ j‖ / γ ^ j :=
      Finset.single_le_sum (f := fun j => ‖M ^ j‖ / γ ^ j)
        (fun j _ => div_nonneg (norm_nonneg _) (pow_nonneg hγ0.le j)) (Finset.mem_range.mpr hk)
    calc ‖M ^ k‖ = ‖M ^ k‖ / γ ^ k * γ ^ k := by field_simp
    _ ≤ (1 + ∑ j ∈ Finset.range (K + 1), ‖M ^ j‖ / γ ^ j) * γ ^ k := by
        gcongr
        linarith
  · calc ‖M ^ k‖ ≤ 1 * γ ^ k := by rw [one_mul]; exact htail k hk
    _ ≤ (1 + ∑ j ∈ Finset.range (K + 1), ‖M ^ j‖ / γ ^ j) * γ ^ k := by
        gcongr
        linarith

/-- **Geometric decay at every rate above the spectral radius** (real
matrices): if the spectral radius of `A` is below `γ`, then `‖Aᵏ‖ ≤ c γᵏ`
for some `c ≥ 1`. The complex statement applied to `complexify A`, whose `L∞`
operator norm is that of `A`. -/
theorem exists_norm_pow_le_of_spectralRadius_complexify_lt {A : Matrix ι ι ℝ} {γ : ℝ}
    (hγ : spectralRadius ℂ (complexify A) < ENNReal.ofReal γ) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ k : ℕ, ‖A ^ k‖ ≤ c * γ ^ k := by
  obtain ⟨c, hc, hbound⟩ := exists_norm_pow_le_of_spectralRadius_lt hγ
  refine ⟨c, hc, fun k => ?_⟩
  have h := hbound k
  rwa [← complexify_pow, linfty_opNorm_complexify] at h

/-- A Schur-stable matrix has a rate strictly between its spectral radius and
one: some `γ ∈ (0, 1)` with `ρ(A) < γ`. -/
theorem IsSchurStable.exists_spectralRadius_lt {A : Matrix ι ι ℝ} (hA : IsSchurStable A) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ spectralRadius ℂ (complexify A) < ENNReal.ofReal γ := by
  obtain ⟨γ, -, hργ, hγ1⟩ :=
    ENNReal.lt_iff_exists_real_btwn.mp ((isSchurStable_iff_spectralRadius_lt_one A).mp hA)
  exact ⟨γ, ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hργ),
    ENNReal.ofReal_lt_one.mp hγ1, hργ⟩

/-- The spectral radius is below `γ > 0` as soon as every eigenvalue is. -/
theorem spectralRadius_lt_ofReal_of_forall_norm_lt {M : Matrix ι ι ℂ} {γ : ℝ} (hγ0 : 0 < γ)
    (hγ : ∀ μ ∈ spectrum ℂ M, ‖μ‖ < γ) : spectralRadius ℂ M < ENNReal.ofReal γ := by
  rcases isEmpty_or_nonempty ι with hn | hn
  · have : Subsingleton (Matrix ι ι ℂ) := ⟨fun P Q => by ext i j; exact (hn.false i).elim⟩
    rw [spectralRadius, spectrum.of_subsingleton (a := M)]
    simpa using hγ0
  · have : Nontrivial (Matrix ι ι ℂ) := by
      refine ⟨0, 1, fun h => ?_⟩
      obtain ⟨i⟩ := hn
      simpa using congrFun (congrFun h i) i
    have hlt : ∀ z ∈ spectrum ℂ M, ‖z‖₊ < γ.toNNReal := fun z hz => by
      rw [← NNReal.coe_lt_coe, coe_nnnorm, Real.coe_toNNReal _ hγ0.le]
      exact hγ z hz
    simpa [ENNReal.ofReal] using spectrum.spectralRadius_lt_of_forall_lt M hlt

/-- **The spectral radius of a matrix is finite**: it is at most the operator
norm (and `0` for the empty index type). -/
theorem spectralRadius_ne_top (M : Matrix ι ι ℂ) : spectralRadius ℂ M ≠ ⊤ := by
  rcases isEmpty_or_nonempty ι with hn | hn
  · have : Subsingleton (Matrix ι ι ℂ) := ⟨fun P Q => by ext i j; exact (hn.false i).elim⟩
    rw [spectralRadius, spectrum.of_subsingleton (a := M)]
    simp
  · exact ne_top_of_le_ne_top ENNReal.coe_ne_top (spectrum.spectralRadius_le_nnnorm M)

/-- **Geometric decay at every rate above the eigenvalues**: if every
eigenvalue of `A` has modulus below `γ > 0`, then `‖Aᵏ‖ ≤ c γᵏ` for some
`c ≥ 1`. -/
theorem exists_norm_pow_le_of_forall_norm_lt {A : Matrix ι ι ℝ} {γ : ℝ} (hγ0 : 0 < γ)
    (hγ : ∀ μ ∈ spectrum ℂ (complexify A), ‖μ‖ < γ) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ k : ℕ, ‖A ^ k‖ ≤ c * γ ^ k :=
  exists_norm_pow_le_of_spectralRadius_complexify_lt
    (spectralRadius_lt_ofReal_of_forall_norm_lt hγ0 hγ)

/-- **The Stein operator's powers from a power bound**: `ℒ_Aᵏ(δ) = Aᵏ δ (Aᵏ)ᵀ`,
so `‖Aᵏ‖ ≤ c γᵏ` gives `‖Aᵏ δ (Aᵏ)ᵀ‖ ≤ (card ι · c²) γ^{2k} ‖δ‖`. The factor
`card ι` is the cost of the transpose in the `L∞` operator norm. -/
theorem norm_stein_pow_le_of_norm_pow_le {A : Matrix ι ι ℝ} {c γ : ℝ}
    (hA : ∀ k : ℕ, ‖A ^ k‖ ≤ c * γ ^ k) (k : ℕ) (δ : Matrix ι ι ℝ) :
    ‖A ^ k * δ * (A ^ k)ᵀ‖ ≤ (Fintype.card ι * c ^ 2) * γ ^ (2 * k) * ‖δ‖ := by
  have hck : 0 ≤ c * γ ^ k := le_trans (norm_nonneg _) (hA k)
  calc ‖A ^ k * δ * (A ^ k)ᵀ‖ ≤ ‖A ^ k‖ * ‖δ‖ * ‖(A ^ k)ᵀ‖ :=
        Matrix.linfty_opNorm_mul_mul_le _ _ _
  _ ≤ (c * γ ^ k) * ‖δ‖ * (Fintype.card ι * (c * γ ^ k)) := by
      gcongr
      · exact hA k
      · exact le_trans (linfty_opNorm_transpose_le _)
          (mul_le_mul_of_nonneg_left (hA k) (Nat.cast_nonneg _))
  _ = (Fintype.card ι * c ^ 2) * γ ^ (2 * k) * ‖δ‖ := by ring

/-- **The Stein operator decays at the squared rate**: if the spectral radius
of `A` is below `γ`, the Stein operator `ℒ_A(δ) = A δ Aᵀ` satisfies
`‖ℒ_Aᵏ(δ)‖ ≤ c' γ^{2k} ‖δ‖` for some `c' ≥ 0`. -/
theorem exists_norm_stein_pow_le_of_spectralRadius_complexify_lt {A : Matrix ι ι ℝ} {γ : ℝ}
    (hγ : spectralRadius ℂ (complexify A) < ENNReal.ofReal γ) :
    ∃ c' : ℝ, 0 ≤ c' ∧ ∀ (k : ℕ) (δ : Matrix ι ι ℝ),
      ‖A ^ k * δ * (A ^ k)ᵀ‖ ≤ c' * γ ^ (2 * k) * ‖δ‖ := by
  obtain ⟨c, -, hA⟩ := exists_norm_pow_le_of_spectralRadius_complexify_lt hγ
  exact ⟨Fintype.card ι * c ^ 2, by positivity, norm_stein_pow_le_of_norm_pow_le hA⟩

/-- The hypothesis is satisfiable: the zero matrix has spectral radius `0`,
below `γ = 1/2`. -/
example : spectralRadius ℂ (complexify (0 : Matrix (Fin 1) (Fin 1) ℝ))
    < ENNReal.ofReal (1 / 2) := by
  refine spectralRadius_lt_ofReal_of_forall_norm_lt (by norm_num) fun μ hμ => ?_
  rw [complexify_zero, spectrum.zero_eq, Set.mem_singleton_iff] at hμ
  simp [hμ]

end LinearSystems
