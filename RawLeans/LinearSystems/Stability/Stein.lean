/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/
import RawLeans.LinearSystems.Stability.Schur
import RawLeans.Matrix.Recurrence
import RawLeans.Matrix.Topology
import RawLeans.Matrix.Norm
import RawLeans.LinearSystems.Stability.TimeVarying
import RawLeans.Analysis.Geometric

/-!
# The discrete Stein equation

The discrete Stein (Sylvester) equation `X = L X A + d`, with `L` and `A`
Schur stable, has exactly one solution, the limit of the zero-seed iteration
`sylvIter L A d`:

* `sylvIter_succ_sub`: the increments of the iteration are `L^N d A^N`, so
  they decay geometrically;
* `sylvester_exists`: the iteration converges and its limit solves the
  equation;
* `sylvester_unique`: the difference `Δ` of two solutions solves the
  homogeneous equation, so `Δ = L^k Δ A^k` for every `k`, and the right side
  decays geometrically;
* `tendsto_zero_of_posSemidef_stein_le`: a PSD sequence obeying the Löwner
  inequality `D_{T+1} ⪯ F D_T Fᵀ + X_T` with `F` Schur stable and `X_T → 0`
  tends to zero;
* `tendsto_pow_mul_mul_pow`: with `L` and `A` Schur stable, `Lᴺ X Aᴺ → 0`, and
  `tendsto_sylvIter_of_eq`: a solution of `X = L X A + d` is the sum of its
  unrolled series, `sylvIter L A d N → X`.

The discrete Lyapunov equation `S − Fᵀ S F = W` is the case `L = Fᵀ`,
`A = F`.
-/

namespace LinearSystems

open Matrix Filter Topology

open scoped Matrix.Norms.Operator

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The zero-seed iteration `X₀ = 0`, `X_{N+1} = L X_N A + d` of the Stein
map. -/
noncomputable def sylvIter (L : Matrix ι ι ℝ) (A : Matrix κ κ ℝ)
    (d : Matrix ι κ ℝ) : ℕ → Matrix ι κ ℝ
  | 0 => 0
  | N + 1 => L * sylvIter L A d N * A + d

/-- The increments are conjugated drives: `X_{N+1} − X_N = L^N d A^N`
(the unrolled iterate is `X_N = ∑_{j<N} L^j d A^j`). -/
lemma sylvIter_succ_sub (L : Matrix ι ι ℝ) (A : Matrix κ κ ℝ)
    (d : Matrix ι κ ℝ) (N : ℕ) :
    sylvIter L A d (N + 1) - sylvIter L A d N = L ^ N * d * A ^ N := by
  have hunroll := sylvester_rec_unroll' (X := sylvIter L A d) (η := fun _ => d)
    (fun _ => rfl)
  rw [hunroll (N + 1), hunroll N, Finset.sum_range_succ]
  simp [sylvIter]

/-- **Existence for the discrete Stein equation**: with `L` and `A` Schur
stable, the zero-seed iteration converges, and its limit solves
`X = L X A + d`. The increments `L^N d A^N` decay geometrically, so every
entry is a Cauchy sequence; the limit is a fixed point by continuity. -/
theorem sylvester_exists (L : Matrix ι ι ℝ) (A : Matrix κ κ ℝ)
    (d : Matrix ι κ ℝ) (hL : IsSchurStable L) (hA : IsSchurStable A) :
    ∃ X : Matrix ι κ ℝ, X = L * X * A + d
      ∧ Tendsto (sylvIter L A d) atTop (𝓝 X) := by
  obtain ⟨c, ρ, hc, hρ0, hρ1, hpow⟩ := hL.exists_norm_pow_le
  obtain ⟨c', ρ', hc', hρ0', hρ1', hpow'⟩ := hA.exists_norm_pow_le
  have hρρ1 : ρ * ρ' < 1 := by nlinarith
  -- the increments decay geometrically
  have hinc : ∀ N, ‖sylvIter L A d (N + 1) - sylvIter L A d N‖
      ≤ (c * ‖d‖ * c') * (ρ * ρ') ^ N := by
    intro N
    rw [sylvIter_succ_sub]
    calc ‖L ^ N * d * A ^ N‖
        ≤ ‖L ^ N‖ * ‖d‖ * ‖A ^ N‖ := Matrix.linfty_opNorm_mul_mul_le _ _ _
    _ ≤ (c * ρ ^ N) * ‖d‖ * (c' * ρ' ^ N) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right (hpow N)
          (norm_nonneg d)) (hpow' N) (norm_nonneg _) ?_
        positivity
    _ = (c * ‖d‖ * c') * (ρ * ρ') ^ N := by
        rw [mul_pow]
        ring
  -- so each entry is a Cauchy sequence, with a limit `X`
  have hentry_cauchy : ∀ (i : ι) (j : κ),
      CauchySeq (fun N => sylvIter L A d N i j) := by
    intro i j
    refine cauchySeq_of_le_geometric (ρ * ρ') (c * ‖d‖ * c') hρρ1 fun N => ?_
    rw [Real.dist_eq]
    calc |sylvIter L A d N i j - sylvIter L A d (N + 1) i j|
        = |(sylvIter L A d (N + 1) - sylvIter L A d N) i j| := by
          rw [Matrix.sub_apply, abs_sub_comm]
    _ ≤ ‖sylvIter L A d (N + 1) - sylvIter L A d N‖ :=
        Matrix.abs_apply_le_linfty_opNorm _ i j
    _ ≤ (c * ‖d‖ * c') * (ρ * ρ') ^ N := hinc N
  choose X hX using fun i j => cauchySeq_tendsto_of_complete (hentry_cauchy i j)
  have hlim : Tendsto (sylvIter L A d) atTop (𝓝 (Matrix.of X)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hX i j
  refine ⟨Matrix.of X, ?_, hlim⟩
  -- the limit is a fixed point: pass to the limit in `X_{N+1} = L X_N A + d`
  have hnext : Tendsto (fun N => L * sylvIter L A d N * A + d) atTop
      (𝓝 (L * Matrix.of X * A + d)) :=
    ((tendsto_const_nhds.matrix_mul hlim).matrix_mul tendsto_const_nhds).add
      tendsto_const_nhds
  exact tendsto_nhds_unique (hlim.comp (tendsto_add_atTop_nat 1)) hnext

/-- **Uniqueness for the discrete Stein equation**: with `L` and `A` Schur
stable, `X = L X A + d` has at most one solution. -/
theorem sylvester_unique {L : Matrix ι ι ℝ} {A : Matrix κ κ ℝ}
    {d X X' : Matrix ι κ ℝ}
    (hL : IsSchurStable L) (hA : IsSchurStable A)
    (hX : X = L * X * A + d) (hX' : X' = L * X' * A + d) :
    X = X' := by
  -- the difference solves the homogeneous equation, hence `Δ = L^k Δ A^k`
  have hone : X - X' = L * (X - X') * A + 0 := by
    conv_lhs => rw [hX, hX']
    rw [Matrix.mul_sub L X X', Matrix.sub_mul, add_zero]
    abel
  have hdiff : ∀ k : ℕ, X - X' = L ^ k * (X - X') * A ^ k := fun k => by
    simpa using sylvester_rec_unroll (X := fun _ => X - X') (η := fun _ => 0)
      (fun _ => hone) k
  -- and `‖L^k Δ A^k‖` decays geometrically
  obtain ⟨c, ρ, hc, hρ0, hρ1, hpow⟩ := hL.exists_norm_pow_le
  obtain ⟨c', ρ', hc', hρ0', hρ1', hpow'⟩ := hA.exists_norm_pow_le
  have hbound : ∀ k, ‖X - X'‖ ≤ (c * ‖X - X'‖ * c') * (ρ * ρ') ^ k := by
    intro k
    calc ‖X - X'‖ = ‖L ^ k * (X - X') * A ^ k‖ := by rw [← hdiff k]
    _ ≤ ‖L ^ k‖ * ‖X - X'‖ * ‖A ^ k‖ :=
        (linfty_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (linfty_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ (c * ρ ^ k) * ‖X - X'‖ * (c' * ρ' ^ k) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right (hpow k)
          (norm_nonneg _)) (hpow' k) (norm_nonneg _) ?_
        positivity
    _ = (c * ‖X - X'‖ * c') * (ρ * ρ') ^ k := by
        rw [mul_pow]
        ring
  have hρρ0 : 0 ≤ ρ * ρ' := by positivity
  have hρρ1 : ρ * ρ' < 1 := by nlinarith
  have hlim : Tendsto (fun k => (c * ‖X - X'‖ * c') * (ρ * ρ') ^ k) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρρ0 hρρ1).const_mul
      (c * ‖X - X'‖ * c')
  have hle : ‖X - X'‖ ≤ 0 := ge_of_tendsto hlim (Eventually.of_forall hbound)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-- **Decay under a Löwner–Stein inequality**: a PSD sequence obeying
`D_{T+1} ⪯ F D_T Fᵀ + X_T`, with `F` Schur stable and a forcing `X_T → 0`,
tends to zero. Unrolling the inequality dominates `D_T` by
`F^T D_0 (F^T)ᵀ + ∑_j F^{T-1-j} X_j (F^{T-1-j})ᵀ`, whose norm is a geometric
convolution of the forcing. -/
theorem tendsto_zero_of_posSemidef_stein_le {Fm : Matrix ι ι ℝ}
    {D X : ℕ → Matrix ι ι ℝ}
    (hDpsd : ∀ T, (D T).PosSemidef)
    (hstep : ∀ T, (Fm * D T * Fmᵀ + X T - D (T + 1)).PosSemidef)
    (hF : IsSchurStable Fm) (hX : Tendsto X atTop (𝓝 0)) :
    Tendsto D atTop (𝓝 0) := by
  obtain ⟨cf, γ, hcf, hγ0, hγ1, hFpow⟩ := hF.exists_norm_pow_le
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  set K : ℝ := (Fintype.card ι : ℝ) with hK
  have hKnn : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hiter := posSemidef_sylvester_rec_unroll_sub hstep
  -- the conjugation bound
  have hconj : ∀ (k : ℕ) (Mx : Matrix ι ι ℝ),
      ‖Fm ^ k * Mx * (Fm ^ k)ᵀ‖
        ≤ K * cf ^ 2 * (γ * γ) ^ k * ‖Mx‖ := by
    intro k Mx
    have h1 : ‖Fm ^ k * Mx * (Fm ^ k)ᵀ‖
        ≤ ‖Fm ^ k‖ * ‖Mx‖ * ‖(Fm ^ k)ᵀ‖ := Matrix.linfty_opNorm_mul_mul_le _ _ _
    have h2 : ‖(Fm ^ k)ᵀ‖ ≤ K * ‖Fm ^ k‖ :=
      linfty_opNorm_transpose_le _
    have h3 : ‖Fm ^ k‖ * ‖Mx‖ * ‖(Fm ^ k)ᵀ‖
        ≤ (cf * γ ^ k) * ‖Mx‖ * (K * (cf * γ ^ k)) := by
      have hp := hFpow k
      have hnn : (0 : ℝ) ≤ ‖Fm ^ k‖ := norm_nonneg _
      have hb : (0 : ℝ) ≤ cf * γ ^ k := by positivity
      refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
      · exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)
      · exact le_trans h2 (mul_le_mul_of_nonneg_left hp hKnn)
    calc ‖Fm ^ k * Mx * (Fm ^ k)ᵀ‖
        ≤ (cf * γ ^ k) * ‖Mx‖ * (K * (cf * γ ^ k)) := le_trans h1 h3
    _ = K * cf ^ 2 * (γ * γ) ^ k * ‖Mx‖ := by
        rw [mul_pow]; ring
  -- the norm-level unrolled bound
  have hbound : ∀ T, ‖D T‖
      ≤ (K ^ 3 * (K * cf ^ 2) * ‖D 0‖) * (γ * γ) ^ T
        + ∑ j ∈ Finset.range T,
            (γ * γ) ^ (T - 1 - j) * (K ^ 3 * (K * cf ^ 2) * ‖X j‖) := by
    intro T
    set RHS : Matrix ι ι ℝ := Fm ^ T * D 0 * (Fm ^ T)ᵀ
      + (∑ j ∈ Finset.range T,
          Fm ^ (T - 1 - j) * X j * (Fm ^ (T - 1 - j))ᵀ) with hRHS
    have hq : ∀ x, quadForm (D T) x ≤ (K * ‖RHS‖) * ‖x‖ ^ 2 := by
      intro x
      have h1 : quadForm (D T) x ≤ quadForm RHS x :=
        quadForm_le_quadForm_of_posSemidef_sub (hiter T) x
      calc quadForm (D T) x ≤ quadForm RHS x := h1
      _ ≤ K * ‖RHS‖ * ‖x‖ ^ 2 := quadForm_le_card_mul_norm_mul_sq_norm _ _
    have hRnn : (0 : ℝ) ≤ K * ‖RHS‖ := by positivity
    have h2 : ‖D T‖ ≤ K ^ 2 * (K * ‖RHS‖) :=
      Matrix.PosSemidef.norm_le_of_quadForm_le (hDpsd T) hRnn hq
    have h3 : ‖RHS‖ ≤ K * cf ^ 2 * (γ * γ) ^ T * ‖D 0‖
        + ∑ j ∈ Finset.range T,
            K * cf ^ 2 * (γ * γ) ^ (T - 1 - j) * ‖X j‖ := by
      calc ‖RHS‖ ≤ ‖Fm ^ T * D 0 * (Fm ^ T)ᵀ‖
          + ‖∑ j ∈ Finset.range T,
              Fm ^ (T - 1 - j) * X j * (Fm ^ (T - 1 - j))ᵀ‖ :=
            norm_add_le _ _
      _ ≤ K * cf ^ 2 * (γ * γ) ^ T * ‖D 0‖
          + ∑ j ∈ Finset.range T,
              K * cf ^ 2 * (γ * γ) ^ (T - 1 - j) * ‖X j‖ := by
          refine add_le_add (hconj T (D 0)) ?_
          refine le_trans (norm_sum_le _ _) ?_
          exact Finset.sum_le_sum fun j _ => hconj (T - 1 - j) (X j)
    calc ‖D T‖ ≤ K ^ 2 * (K * ‖RHS‖) := h2
    _ = K ^ 3 * ‖RHS‖ := by ring
    _ ≤ K ^ 3 * (K * cf ^ 2 * (γ * γ) ^ T * ‖D 0‖
          + ∑ j ∈ Finset.range T,
              K * cf ^ 2 * (γ * γ) ^ (T - 1 - j) * ‖X j‖) := by
        refine mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (K ^ 3 * (K * cf ^ 2) * ‖D 0‖) * (γ * γ) ^ T
        + ∑ j ∈ Finset.range T,
            (γ * γ) ^ (T - 1 - j) * (K ^ 3 * (K * cf ^ 2) * ‖X j‖) := by
        rw [mul_add, Finset.mul_sum]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun j _ => ?_
          ring
  refine tendsto_zero_of_geometric_conv (a := K ^ 3 * (K * cf ^ 2) * ‖D 0‖)
    (ρ := γ * γ) (by positivity)
    (by nlinarith) (fun T => norm_nonneg _)
    (fun j => by positivity) ?_ hbound
  have h := (tendsto_zero_iff_norm_tendsto_zero.mp hX).const_mul (K ^ 3 * (K * cf ^ 2))
  simpa using h

end LinearSystems

/-! ### Unrolling a Stein equation -/

namespace LinearSystems

open Matrix Filter Topology

open scoped Matrix.Norms.Operator

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **Two-sided Schur powers decay**: with `L` and `A` Schur stable,
`Lᴺ X Aᴺ → 0`. -/
theorem tendsto_pow_mul_mul_pow {L : Matrix ι ι ℝ} {A : Matrix κ κ ℝ}
    (hL : IsSchurStable L) (hA : IsSchurStable A) (X : Matrix ι κ ℝ) :
    Tendsto (fun N : ℕ => L ^ N * X * A ^ N) atTop (𝓝 0) := by
  obtain ⟨c, ρ, hc, hρ0, hρ1, hpow⟩ := hL.exists_norm_pow_le
  obtain ⟨c', ρ', hc', hρ0', hρ1', hpow'⟩ := hA.exists_norm_pow_le
  have hbound : ∀ N : ℕ, ‖L ^ N * X * A ^ N‖ ≤ (c * ‖X‖ * c') * (ρ * ρ') ^ N := by
    intro N
    calc ‖L ^ N * X * A ^ N‖ ≤ ‖L ^ N‖ * ‖X‖ * ‖A ^ N‖ :=
          Matrix.linfty_opNorm_mul_mul_le _ _ _
    _ ≤ (c * ρ ^ N) * ‖X‖ * (c' * ρ' ^ N) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right (hpow N) (norm_nonneg X))
          (hpow' N) (norm_nonneg _) ?_
        positivity
    _ = (c * ‖X‖ * c') * (ρ * ρ') ^ N := by rw [mul_pow]; ring
  have hgeo : Tendsto (fun N : ℕ => (c * ‖X‖ * c') * (ρ * ρ') ^ N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (by nlinarith : ρ * ρ' < 1)).const_mul (c * ‖X‖ * c')
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun N => norm_nonneg _) hbound hgeo)

/-- **Unrolling a Stein equation**: if `X = L X A + d` with `L` and `A` Schur
stable, the partial sums `sylvIter L A d N = ∑_{j<N} Lʲ d Aʲ` converge to `X`,
since `X − sylvIter L A d N = Lᴺ X Aᴺ`. -/
theorem tendsto_sylvIter_of_eq {L : Matrix ι ι ℝ} {A : Matrix κ κ ℝ}
    {d X : Matrix ι κ ℝ} (hL : IsSchurStable L) (hA : IsSchurStable A)
    (hX : X = L * X * A + d) :
    Tendsto (sylvIter L A d) atTop (𝓝 X) := by
  have hunroll : ∀ N : ℕ, X - sylvIter L A d N = L ^ N * X * A ^ N := by
    intro N
    induction N with
    | zero => simp [sylvIter]
    | succ N ih =>
      calc X - sylvIter L A d (N + 1)
          = (L * X * A + d) - (L * sylvIter L A d N * A + d) := by
            conv_lhs => rw [hX]
            rfl
      _ = L * (X - sylvIter L A d N) * A := by
            rw [Matrix.mul_sub, Matrix.sub_mul]
            abel
      _ = L ^ (N + 1) * X * A ^ (N + 1) := by
            rw [ih, pow_succ', pow_succ]
            simp only [Matrix.mul_assoc]
  have hdiff : Tendsto (fun N => X - sylvIter L A d N) atTop (𝓝 0) := by
    simpa only [hunroll] using tendsto_pow_mul_mul_pow hL hA X
  simpa [sub_sub_cancel] using (tendsto_const_nhds (x := X)).sub hdiff

end LinearSystems
