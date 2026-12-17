/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/
import RawLeans.LinearSystems.Spectral.Dynamics
import RawLeans.LinearSystems.Polynomial.Sampling
import RawLeans.Matrix.EuclideanNorm
import RawLeans.Matrix.Norm
import RawLeans.LinearSystems.Spectral.CayleyHamilton
import RawLeans.Matrix.Eigen
import RawLeans.Matrix.Recurrence

/-!
# Growth of matrix powers from the spectrum

Consequences of the adapted-basis scalarization of
`RawLeans.LinearSystems.Spectral.Dynamics` and of the Cayley–Hamilton Gramian
bound of `RawLeans.LinearSystems.Spectral.CayleyHamilton`; no Jordan form is
used.

* `LinearSystems.gramian_growth_sup` (sup norm), from the Euclidean
  `LinearSystems.gramian_growth`: if every eigenvalue of `B` satisfies
  `|μ| ≥ 1`, the sampled Gramian grows linearly, `∑_{k<T} ‖Bᵏv‖² ≥ c T ‖v‖²`;
* `LinearSystems.eq_zero_of_tendsto_pow_mulVec`: with all eigenvalues on or
  outside the unit circle, `Bᵏv → 0` forces `v = 0`;
* `LinearSystems.norm_pow_mulVec_le_poly`: with all eigenvalues in the closed
  unit disc, `‖Bᵏv‖ ≤ c (1+k)^(n-1) ‖v‖`;
* `LinearSystems.norm_pow_le_of_complexify_eq_diagonal`: a real matrix that is
  diagonalizable over `ℂ` with unit-modulus spectrum has bounded forward and
  backward powers;
* `LinearSystems.posSemidef_eq_zero_of_orbit_summable`: a PSD `D` whose energy
  along every `B`-orbit has bounded partial sums vanishes when `Bᵀ` has no
  spectrum in the open unit disc;
* `LinearSystems.exists_cnorm₂_pow_mulVec_bounds`: on the span
  `Matrix.unitCircleEigenspan A` of the eigenvectors with unit-circle
  eigenvalues the orbit is bounded above and below,
  `c̲‖v‖ ≤ ‖Aᵏv‖ ≤ c̄‖v‖`, with the real form
  `LinearSystems.exists_norm₂_pow_mulVec_bounds_of_mem_span_re_im` on the span
  of `Re v` and `Im v`;
* the size of the largest unit-circle Jordan block, defined intrinsically by
  generalized eigenspaces (`Module.End.unitCircleJordanSize`,
  `Matrix.unitCircleJordanSize`) and invariant under inversion;
* `LinearSystems.exists_norm_pow_le_poly` (`L∞`) and
  `LinearSystems.exists_opNorm₂_pow_le_poly` (spectral norm): with all
  eigenvalues in the closed unit disc, `‖Aᵏ‖ ≤ c(1+k)^{d−1}` with `d` the
  largest unit-circle Jordan block, and
  `LinearSystems.exists_opNorm₂_inv_pow_le_poly` for the backward powers of a
  matrix with all eigenvalues on or outside the unit circle;
* `Matrix.exists_ne_zero_forall_norm_pow_mulVec_le_of_mem_spectrum`: a real
  matrix with an eigenvalue `‖μ‖ ≤ 1` has a nonzero real vector with a bounded
  orbit, and `Matrix.exists_ne_zero_forall_norm_inv_pow_mulVec_le` the backward
  form.

The polynomial bounds are proved first for endomorphisms of `ℂⁿ`
(`Module.End.norm_pow_apply_le_poly`,
`Module.End.exists_norm_pow_apply_le_unitCircleJordanSize`): on each
generalized eigenspace the binomial expansion of `fᵏ = (μ + (f − μ))ᵏ`
truncates, at the dimension in general and at the unit-circle block size on
the unit circle. They are then transferred to real matrices through
`complexify`. The existence statements are norm-independent by
finite-dimensional norm equivalence.
-/

namespace LinearSystems

open Matrix Module Finset Filter

variable {n : ℕ}

/-! ### The binomial terms `C(k,r) ρ^{k−r}` -/

/-- Inside the unit disk the binomial terms are bounded:
`C(k,r) ρ^{k−r} ≤ (1 − ρ)^{−(r+1)}` for `0 ≤ ρ < 1`, a term of the series
`Σₙ C(n+r, r) ρⁿ = (1 − ρ)^{−(r+1)}`. -/
theorem choose_mul_pow_sub_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (r k : ℕ) :
    (k.choose r : ℝ) * ρ ^ (k - r) ≤ 1 / (1 - ρ) ^ (r + 1) := by
  have hsum := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) r
    (by rwa [Real.norm_eq_abs, abs_of_nonneg hρ0])
  have hgap : 0 < 1 - ρ := by linarith
  rcases lt_or_ge k r with hkr | hrk
  · rw [Nat.choose_eq_zero_of_lt hkr, Nat.cast_zero, zero_mul]
    positivity
  · have hterm := le_hasSum hsum (k - r) fun n _ => by positivity
    rwa [Nat.sub_add_cancel hrk] at hterm

/-- On the unit circle the binomial terms grow polynomially:
`C(k,r) ρ^{k−r} ≤ (1+k)^r` for `0 ≤ ρ ≤ 1`. -/
theorem choose_mul_pow_sub_le_one_add_pow {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (r k : ℕ) :
    (k.choose r : ℝ) * ρ ^ (k - r) ≤ (1 + k : ℝ) ^ r := by
  have hchoose : (k.choose r : ℝ) ≤ (1 + k : ℝ) ^ r := by
    calc (k.choose r : ℝ) ≤ (k : ℝ) ^ r := by exact_mod_cast Nat.choose_le_pow k r
      _ ≤ (1 + k : ℝ) ^ r := by gcongr; linarith
  calc (k.choose r : ℝ) * ρ ^ (k - r) ≤ (1 + k : ℝ) ^ r * 1 :=
        mul_le_mul hchoose (pow_le_one₀ hρ0 hρ1) (by positivity) (by positivity)
    _ = (1 + k : ℝ) ^ r := mul_one _

section EndoVersions

variable (f : Module.End ℂ (Fin n → ℂ))

/-- Uniform bound for the adapted coordinate functionals: coordinates are
Lipschitz in the vector, with a constant depending only on `f`. -/
private lemma exists_coord_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (j : AdaptedIndex f) (w : Fin n → ℂ),
      ‖(adaptedBasis f).repr w j‖ ≤ C * ‖w‖ := by
  refine ⟨1 + ∑ j : AdaptedIndex f,
    ‖LinearMap.toContinuousLinearMap ((adaptedBasis f).coord j)‖, ?_, ?_⟩
  · have h : (0 : ℝ) ≤ ∑ j : AdaptedIndex f,
        ‖LinearMap.toContinuousLinearMap ((adaptedBasis f).coord j)‖ :=
      Finset.sum_nonneg fun j _ => norm_nonneg _
    linarith
  · intro j w
    have h1 : ‖(adaptedBasis f).repr w j‖
        = ‖LinearMap.toContinuousLinearMap ((adaptedBasis f).coord j) w‖ := by
      rw [LinearMap.coe_toContinuousLinearMap', Basis.coord_apply]
    have h2 := (LinearMap.toContinuousLinearMap ((adaptedBasis f).coord j)).le_opNorm w
    have h3 : ‖LinearMap.toContinuousLinearMap ((adaptedBasis f).coord j)‖
        ≤ 1 + ∑ j' : AdaptedIndex f,
            ‖LinearMap.toContinuousLinearMap ((adaptedBasis f).coord j')‖ := by
      have hle : ‖LinearMap.toContinuousLinearMap ((adaptedBasis f).coord j)‖
          ≤ ∑ j' : AdaptedIndex f,
              ‖LinearMap.toContinuousLinearMap ((adaptedBasis f).coord j')‖ :=
        Finset.single_le_sum (f := fun j' =>
          ‖LinearMap.toContinuousLinearMap ((adaptedBasis f).coord j')‖)
          (fun j' _ => norm_nonneg _) (Finset.mem_univ j)
      linarith
    rw [h1]
    exact le_trans h2 (mul_le_mul_of_nonneg_right h3 (norm_nonneg w))

/-- **Orbit bounds from the adapted basis**: if every adapted basis vector has
`‖fᵏ b_j‖ ≤ C_j g(k)`, then `‖fᵏ v‖ ≤ c g(k) ‖v‖` for every `v`, with `c`
depending only on `f` and the `C_j`. -/
private lemma exists_norm_pow_apply_le_of_adaptedBasis (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k)
    (hb : ∀ j : AdaptedIndex f, ∃ C, ∀ k, ‖(f ^ k) (adaptedBasis f j)‖ ≤ C * g k) :
    ∃ c : ℝ, 0 < c ∧ ∀ (k : ℕ) (v : Fin n → ℂ), ‖(f ^ k) v‖ ≤ c * g k * ‖v‖ := by
  choose C hC using hb
  obtain ⟨Cf, hCf, hCfb⟩ := exists_coord_bound f
  set b := adaptedBasis f
  have hS : 0 ≤ ∑ j, |C j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  refine ⟨1 + Cf * ∑ j, |C j|, add_pos_of_pos_of_nonneg one_pos (mul_nonneg hCf.le hS),
    fun k v => ?_⟩
  calc ‖(f ^ k) v‖ = ‖∑ j, b.repr v j • (f ^ k) (b j)‖ := by
        conv_lhs => rw [← b.sum_repr v]
        simp only [map_sum, map_smul]
    _ ≤ ∑ j, (Cf * ‖v‖) * (|C j| * g k) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_smul]
        exact mul_le_mul (hCfb j v)
          ((hC j k).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (hg k)))
          (norm_nonneg _) (by positivity)
    _ = (Cf * ∑ j, |C j|) * g k * ‖v‖ := by
        rw [← Finset.mul_sum, ← Finset.sum_mul]
        ring
    _ ≤ (1 + Cf * ∑ j, |C j|) * g k * ‖v‖ := by
        nlinarith [mul_nonneg (hg k) (norm_nonneg v)]

open LinearSystems in
/-- **Polynomial growth, endomorphism version**: with all eigenvalues in the
closed unit disc, orbits grow at most like `(1+k)^(n-1)`. On each generalized
eigenspace the binomial expansion of `fᵏ = (μ + (f − μ))ᵏ` stops at `r < n`,
and its coefficients are `C(k,r)|μ|^{k−r} ≤ (1+k)^{n−1}`. -/
theorem _root_.Module.End.norm_pow_apply_le_poly (hf : ∀ μ ∈ spectrum ℂ f, ‖μ‖ ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (k : ℕ) (v : Fin n → ℂ),
      ‖(f ^ k) v‖ ≤ c * (1 + k : ℝ) ^ (n - 1) * ‖v‖ := by
  refine exists_norm_pow_apply_le_of_adaptedBasis f _ (fun k => by positivity) fun j => ?_
  refine ⟨∑ r ∈ range n, ‖((f - j.1 • 1) ^ r) (adaptedBasis f j)‖, fun k => ?_⟩
  have hμ : ‖j.1‖ ≤ 1 := hf j.1 (adaptedBasis_label_mem_spectrum f j)
  rw [pow_apply_eq_sum_of_mem f (adaptedBasis_mem f j) k, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr => ?_)
  rw [norm_smul, norm_mul, norm_pow, Complex.norm_natCast]
  have hr : r ≤ n - 1 := by have := Finset.mem_range.mp hr; omega
  have hcoef := (choose_mul_pow_sub_le_one_add_pow (norm_nonneg _) hμ r k).trans
    (pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg k)) hr)
  exact (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)).trans_eq (mul_comm _ _)

end EndoVersions

section MatrixVersions

/-- Powers of `Matrix.toLin'` act as powers of the matrix. -/
private lemma toLin'_pow_apply (M : Matrix (Fin n) (Fin n) ℂ) (k : ℕ)
    (v : Fin n → ℂ) : ((Matrix.toLin' M) ^ k) v = (M ^ k) *ᵥ v := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, Matrix.toLin'_apply,
      Matrix.mulVec_mulVec, ← pow_succ']

/-- **Quantitative Gramian growth, sup norm**: if every eigenvalue of the real
matrix `B` satisfies `|μ| ≥ 1`, then `∑_{k<T} ‖Bᵏv‖² ≥ c T ‖v‖²` with `c > 0`
depending only on `B`. It follows from the Euclidean form `gramian_growth` by
`‖x‖∞² ≤ ‖x‖₂² ≤ n‖x‖∞²`. -/
theorem gramian_growth_sup (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : ∀ μ ∈ spectrum ℂ (complexify B), 1 ≤ ‖μ‖) :
    ∃ c : ℝ, 0 < c ∧ ∀ (v : Fin n → ℝ) (T : ℕ), 1 ≤ T →
      c * T * ‖v‖ ^ 2 ≤ ∑ k ∈ Finset.range T, ‖B ^ k *ᵥ v‖ ^ 2 := by
  obtain ⟨c, hc, h⟩ := gramian_growth B hB
  set N : ℝ := (Fintype.card (Fin n) : ℝ) + 1 with hN
  have hN0 : 0 < N := by rw [hN]; positivity
  refine ⟨c / N, by positivity, fun v T hT => ?_⟩
  have h2 : ∀ x : Fin n → ℝ, norm₂ x ^ 2 ≤ N * ‖x‖ ^ 2 := fun x => by
    rw [norm₂_sq, hN]
    have := dotProduct_self_le_card_mul_sq_norm x
    nlinarith [sq_nonneg ‖x‖]
  have h3 : ‖v‖ ^ 2 ≤ norm₂ v ^ 2 := by
    rw [norm₂_sq]
    exact sq_norm_le_dotProduct_self _
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  calc c / N * T * ‖v‖ ^ 2 ≤ c / N * T * norm₂ v ^ 2 := by gcongr
    _ = c * T * norm₂ v ^ 2 / N := by ring
    _ ≤ (∑ k ∈ Finset.range T, norm₂ (B ^ k *ᵥ v) ^ 2) / N := by gcongr; exact h v T hT
    _ ≤ (∑ k ∈ Finset.range T, N * ‖B ^ k *ᵥ v‖ ^ 2) / N := by
        gcongr with k
        exact h2 _
    _ = ∑ k ∈ Finset.range T, ‖B ^ k *ᵥ v‖ ^ 2 := by
        rw [← Finset.mul_sum, mul_div_cancel_left₀ _ hN0.ne']

/-- **No decay for autonomous modes on or outside the unit circle**: if every
eigenvalue of `B` satisfies `|μ| ≥ 1` and `Bᵏv → 0`, then `v = 0`: the Cesàro
averages of `‖Bᵏv‖₂²` tend to zero, but `gramian_growth` bounds them below by
`c‖v‖₂²`. -/
theorem eq_zero_of_tendsto_pow_mulVec (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : ∀ μ ∈ spectrum ℂ (complexify B), 1 ≤ ‖μ‖) {v : Fin n → ℝ}
    (hv : Tendsto (fun k => B ^ k *ᵥ v) atTop (nhds 0)) : v = 0 := by
  obtain ⟨c, hc, hgr⟩ := gramian_growth B hB
  by_contra hvne
  have hvpos : 0 < norm₂ v := norm₂_pos_iff.mpr hvne
  have h0 : Tendsto (fun k : ℕ => norm₂ (B ^ k *ᵥ v) ^ 2) atTop (nhds 0) := by
    simpa using ((continuous_norm₂.tendsto 0).comp hv).pow 2
  have hlb : ∀ᶠ T : ℕ in atTop,
      c * norm₂ v ^ 2 ≤ (T : ℝ)⁻¹ • ∑ k ∈ range T, norm₂ (B ^ k *ᵥ v) ^ 2 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with T hT
    have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
    rw [smul_eq_mul, le_inv_mul_iff₀ hTpos]
    calc (T : ℝ) * (c * norm₂ v ^ 2) = c * T * norm₂ v ^ 2 := by ring
    _ ≤ ∑ k ∈ range T, norm₂ (B ^ k *ᵥ v) ^ 2 := hgr v T hT
  have hle : c * norm₂ v ^ 2 ≤ 0 := ge_of_tendsto h0.cesaro hlb
  have hpos : 0 < c * norm₂ v ^ 2 := by positivity
  linarith

/-- **Polynomial growth for spectra in the closed unit disc**: if every
eigenvalue of `B` satisfies `|μ| ≤ 1`, then
`‖Bᵏv‖ ≤ c (1+k)^(n-1) ‖v‖`. -/
theorem norm_pow_mulVec_le_poly (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : ∀ μ ∈ spectrum ℂ (complexify B), ‖μ‖ ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (k : ℕ) (v : Fin n → ℝ),
      ‖B ^ k *ᵥ v‖ ≤ c * (1 + k : ℝ) ^ (n - 1) * ‖v‖ := by
  have hspec : ∀ μ ∈ spectrum ℂ (Matrix.toLin' (complexify B)), ‖μ‖ ≤ 1 := by
    intro μ hμ
    rw [Matrix.spectrum_toLin'] at hμ
    exact hB μ hμ
  obtain ⟨c, hc, hpg⟩ := Module.End.norm_pow_apply_le_poly (Matrix.toLin' (complexify B)) hspec
  refine ⟨c, hc, fun k v => ?_⟩
  have h := hpg k (complexifyVec v)
  rw [norm_complexifyVec, toLin'_pow_apply, ← complexify_pow, complexify_mulVec,
    norm_complexifyVec] at h
  exact h

/-- **The orbit-kill lemma**: a PSD `D` whose energy along every
`B`-orbit has partial sums dominated by a fixed quadratic form
vanishes, provided `Bᵀ` has no spectrum inside the open unit disk.
(The deck's trace/spectral-factorization step, replaced by a PSD
Cauchy–Schwarz floor.) -/
lemma posSemidef_eq_zero_of_orbit_summable
    {B D P : Matrix (Fin n) (Fin n) ℝ} (hD : D.PosSemidef)
    (hB : ∀ μ ∈ spectrum ℂ (complexify Bᵀ), 1 ≤ ‖μ‖)
    (hsum : ∀ (u : Fin n → ℝ) (N : ℕ),
      ∑ k ∈ Finset.range N, quadForm D (B ^ k *ᵥ u) ≤ quadForm P u) :
    D = 0 := by
  by_contra hne
  have hx : ∃ x, 0 < quadForm D x := by
    by_contra hall
    push Not at hall
    exact hne (hD.eq_zero_of_forall_quadForm_eq_zero fun x =>
      le_antisymm (hall x) (hD.quadForm_nonneg x))
  obtain ⟨x, hx⟩ := hx
  have hvne : D *ᵥ x ≠ 0 := by
    intro h0
    rw [quadForm, h0, dotProduct_zero] at hx
    exact lt_irrefl 0 hx
  -- Cauchy–Schwarz floor: summable pairings against Dx
  have hsq : ∀ u : Fin n → ℝ,
      Summable (fun k => ((D *ᵥ x) ⬝ᵥ (B ^ k *ᵥ u)) ^ 2) := by
    intro u
    refine summable_of_sum_range_le (c := quadForm D x * quadForm P u)
      (fun k => sq_nonneg _) fun N => ?_
    calc ∑ k ∈ Finset.range N, ((D *ᵥ x) ⬝ᵥ (B ^ k *ᵥ u)) ^ 2
        ≤ ∑ k ∈ Finset.range N,
            quadForm D (B ^ k *ᵥ u) * quadForm D x := by
          refine Finset.sum_le_sum fun k _ => ?_
          have h1 := PosSemidef.sq_dotProduct_mulVec_le hD x (B ^ k *ᵥ u)
          rwa [show (D *ᵥ x) ⬝ᵥ (B ^ k *ᵥ u)
              = (B ^ k *ᵥ u) ⬝ᵥ (D *ᵥ x) from dotProduct_comm _ _]
    _ = quadForm D x * ∑ k ∈ Finset.range N,
          quadForm D (B ^ k *ᵥ u) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    _ ≤ quadForm D x * quadForm P u :=
          mul_le_mul_of_nonneg_left (hsum u N) hx.le
  -- pairings tend to zero
  have hto : ∀ u : Fin n → ℝ,
      Tendsto (fun k => (D *ᵥ x) ⬝ᵥ (B ^ k *ᵥ u)) atTop (nhds 0) := by
    intro u
    have h1 := (hsq u).tendsto_atTop_zero
    have h2 : Tendsto (fun k => |(D *ᵥ x) ⬝ᵥ (B ^ k *ᵥ u)|)
        atTop (nhds 0) := by
      have h3 : (fun k => |(D *ᵥ x) ⬝ᵥ (B ^ k *ᵥ u)|)
          = fun k => Real.sqrt (((D *ᵥ x) ⬝ᵥ (B ^ k *ᵥ u)) ^ 2) := by
        funext k
        rw [Real.sqrt_sq_eq_abs]
      rw [h3]
      have h4 := (Real.continuous_sqrt.tendsto 0).comp h1
      rw [Real.sqrt_zero] at h4
      exact h4
    exact squeeze_zero_norm (fun k => le_of_eq (Real.norm_eq_abs _)) h2
  -- the transposed orbit of Dx tends to zero, componentwise
  have hcomp : Tendsto (fun k => Bᵀ ^ k *ᵥ (D *ᵥ x)) atTop
      (nhds (0 : Fin n → ℝ)) := by
    rw [tendsto_pi_nhds]
    intro i
    have h1 := hto (Pi.single i 1)
    have h2 : (fun k => (Bᵀ ^ k *ᵥ (D *ᵥ x)) i)
        = fun k => (D *ᵥ x) ⬝ᵥ (B ^ k *ᵥ Pi.single i 1) := by
      funext k
      rw [dotProduct_mulVec_eq, Matrix.transpose_pow]
      simp [dotProduct, Pi.single_apply, mul_ite, Finset.sum_ite_eq']
    rw [h2]
    simpa using h1
  exact hvne (eq_zero_of_tendsto_pow_mulVec Bᵀ hB hcomp)

end MatrixVersions

section Diagonalizable

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped Matrix.Norms.Operator

/-- **Bounded powers of a diagonalizable matrix with unit-modulus spectrum**:
if `complexify M = P · diag(d) · P⁻¹` with `|dᵢ| = 1`, then `M` is invertible
and all forward and backward powers are bounded by `‖P‖·‖P⁻¹‖`. -/
theorem norm_pow_le_of_complexify_eq_diagonal {M : Matrix ι ι ℝ}
    {P : Matrix ι ι ℂ} {d : ι → ℂ} (hP : IsUnit P.det)
    (hM : complexify M = P * Matrix.diagonal d * P⁻¹) (hd : ∀ i, ‖d i‖ = 1) :
    (∀ k : ℕ, ‖M ^ k‖ ≤ ‖P‖ * ‖P⁻¹‖) ∧ (∀ k : ℕ, ‖M⁻¹ ^ k‖ ≤ ‖P‖ * ‖P⁻¹‖) := by
  have hPinv : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP
  have hPinv' : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP
  -- similarity powers
  have hpow : ∀ (e : ι → ℂ) (k : ℕ),
      (P * Matrix.diagonal e * P⁻¹) ^ k
        = P * Matrix.diagonal e ^ k * P⁻¹ := by
    intro e k
    induction k with
    | zero => rw [pow_zero, pow_zero, Matrix.mul_one, hPinv']
    | succ k ih =>
        rw [pow_succ, ih, pow_succ]
        calc P * Matrix.diagonal e ^ k * P⁻¹
            * (P * Matrix.diagonal e * P⁻¹)
            = P * Matrix.diagonal e ^ k * (P⁻¹ * P)
              * Matrix.diagonal e * P⁻¹ := by
              simp only [Matrix.mul_assoc]
        _ = P * (Matrix.diagonal e ^ k * Matrix.diagonal e) * P⁻¹ := by
              rw [hPinv, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
  -- diagonal powers have norm at most one
  have hDk : ∀ k : ℕ, ∀ e : ι → ℂ, (∀ i, ‖e i‖ = 1) →
      ‖(Matrix.diagonal e) ^ k‖ ≤ 1 := by
    intro k e he
    rw [Matrix.diagonal_pow, Matrix.linfty_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    rw [Pi.pow_apply, norm_pow, he i, one_pow]
  -- the similarity bound
  have hsim : ∀ (M : Matrix (ι) (ι) ℂ), ‖P * M * P⁻¹‖
      ≤ ‖P‖ * ‖M‖ * ‖P⁻¹‖ := by
    intro M
    refine (Matrix.linfty_opNorm_mul _ _).trans ?_
    exact mul_le_mul_of_nonneg_right (Matrix.linfty_opNorm_mul _ _)
      (norm_nonneg _)
  refine ⟨fun k => ?_, fun k => ?_⟩
  · -- forward powers
    rw [← linfty_opNorm_complexify, complexify_pow, hM, hpow d]
    calc ‖P * Matrix.diagonal d ^ k * P⁻¹‖
        ≤ ‖P‖ * ‖Matrix.diagonal d ^ k‖ * ‖P⁻¹‖ := hsim _
    _ ≤ ‖P‖ * 1 * ‖P⁻¹‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hDk k d hd) (norm_nonneg _))
          (norm_nonneg _)
    _ = ‖P‖ * ‖P⁻¹‖ := by ring
  · -- backward powers: `Aₘ` is invertible with diagonalizable inverse
    have hdne : ∀ i, d i ≠ 0 := fun i h0 => by
      have h1 := hd i
      rw [h0, norm_zero] at h1
      exact one_ne_zero h1.symm
    set N : Matrix (ι) (ι) ℂ :=
      P * Matrix.diagonal (fun i => (d i)⁻¹) * P⁻¹ with hN
    have hdd : Matrix.diagonal d * Matrix.diagonal (fun i => (d i)⁻¹)
        = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext i
      exact mul_inv_cancel₀ (hdne i)
    have hMN : complexify M * N = 1 := by
      rw [hM, hN]
      calc P * Matrix.diagonal d * P⁻¹
          * (P * Matrix.diagonal (fun i => (d i)⁻¹) * P⁻¹)
          = P * Matrix.diagonal d * (P⁻¹ * P)
            * Matrix.diagonal (fun i => (d i)⁻¹) * P⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = P * (Matrix.diagonal d * Matrix.diagonal (fun i => (d i)⁻¹))
            * P⁻¹ := by
            rw [hPinv, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hdd, Matrix.mul_one, hPinv']
    have hMU : IsUnit M.det := by
      have h1 : IsUnit (complexify M).det := by
        have hdet : (complexify M).det * N.det = 1 := by
          rw [← Matrix.det_mul, hMN, Matrix.det_one]
        exact ⟨⟨(complexify M).det, N.det, hdet,
          by rwa [mul_comm] at hdet⟩, rfl⟩
      have h2 : (complexify M).det = (M.det : ℂ) :=
        (RingHom.map_det (algebraMap ℝ ℂ) M).symm
      rw [h2] at h1
      rw [isUnit_iff_ne_zero]
      intro h0
      rw [h0] at h1
      simp at h1
    have hcinv : complexify M⁻¹ = N := by
      have h1 : complexify M⁻¹ * complexify M = 1 := by
        rw [← complexify_mul, Matrix.nonsing_inv_mul _ hMU,
          complexify_one]
      rw [← Matrix.inv_eq_left_inv h1]
      exact Matrix.inv_eq_right_inv hMN
    rw [← linfty_opNorm_complexify, complexify_pow, hcinv, hN,
      hpow (fun i => (d i)⁻¹)]
    calc ‖P * Matrix.diagonal (fun i => (d i)⁻¹) ^ k * P⁻¹‖
        ≤ ‖P‖ * ‖Matrix.diagonal (fun i => (d i)⁻¹) ^ k‖ * ‖P⁻¹‖ :=
          hsim _
    _ ≤ ‖P‖ * 1 * ‖P⁻¹‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (hDk k (fun i => (d i)⁻¹) fun i => by
              rw [norm_inv, hd i, inv_one])
            (norm_nonneg _))
          (norm_nonneg _)
    _ = ‖P‖ * ‖P⁻¹‖ := by ring

end Diagonalizable

end LinearSystems

/-! ## Bounded orbits on the unit-circle eigenvectors -/

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The span `E ⊆ ℂⁿ` of the eigenvectors of `A` whose eigenvalues lie on the
unit circle. -/
def unitCircleEigenspan (A : Matrix ι ι ℂ) : Submodule ℂ (ι → ℂ) :=
  Submodule.span ℂ {v | v ≠ 0 ∧ ∃ μ : ℂ, ‖μ‖ = 1 ∧ A *ᵥ v = μ • v}

omit [DecidableEq ι] in
/-- For a real matrix, the conjugate of an eigenvector at `μ` is an eigenvector
at `μ̄`. -/
lemma complexify_mulVec_star {A : Matrix ι ι ℝ} {v : ι → ℂ} {μ : ℂ}
    (h : complexify A *ᵥ v = μ • v) :
    complexify A *ᵥ (fun i => starRingEnd ℂ (v i))
      = starRingEnd ℂ μ • fun i => starRingEnd ℂ (v i) := by
  funext i
  have hi := congrArg (starRingEnd ℂ) (congrFun h i)
  simp only [mulVec, dotProduct, complexify_apply, map_sum, map_mul, Complex.conj_ofReal,
    Pi.smul_apply, smul_eq_mul] at hi ⊢
  exact hi

omit [DecidableEq ι] in
/-- **Real directions in `E`**: if `v` is an eigenvector of the real matrix `A`
at a unit-circle eigenvalue, every real vector in the span of `Re v` and `Im v`
lies in the span `E` of the unit-circle eigenvectors, because `Re v` and `Im v`
lie in the span of `v` and of its conjugate, an eigenvector at `μ̄`. -/
theorem complexifyVec_mem_unitCircleEigenspan {A : Matrix ι ι ℝ} {v : ι → ℂ} {μ : ℂ}
    (hμ : ‖μ‖ = 1) (hv : v ≠ 0) (hAv : complexify A *ᵥ v = μ • v) {u : ι → ℝ}
    (hu : u ∈ Submodule.span ℝ {fun i => (v i).re, fun i => (v i).im}) :
    complexifyVec u ∈ (complexify A).unitCircleEigenspan := by
  set E := (complexify A).unitCircleEigenspan
  set w : ι → ℂ := fun i => starRingEnd ℂ (v i)
  -- `v` and its conjugate `v̄` are unit-circle eigenvectors
  have hvE : v ∈ E := Submodule.subset_span ⟨hv, μ, hμ, hAv⟩
  have hwE : w ∈ E := by
    refine Submodule.subset_span ⟨fun hw => hv (funext fun i => ?_), starRingEnd ℂ μ,
      by rw [Complex.norm_conj, hμ], complexify_mulVec_star hAv⟩
    simpa [w] using congrFun hw i
  -- `Re v = ½(v + v̄)` and `Im v = (−i/2)v + (i/2)v̄`
  have hre : complexifyVec (fun i => (v i).re) = (1 / 2 : ℂ) • v + (1 / 2 : ℂ) • w := by
    funext i
    apply Complex.ext
    · simp [w]
      ring
    · simp [w]
  have him : complexifyVec (fun i => (v i).im)
      = (-Complex.I / 2) • v + (Complex.I / 2) • w := by
    funext i
    apply Complex.ext <;> simp [w] <;> ring
  obtain ⟨α, β, rfl⟩ := Submodule.mem_span_pair.mp hu
  have hlin : complexifyVec (α • (fun i => (v i).re) + β • fun i => (v i).im)
      = (α : ℂ) • complexifyVec (fun i => (v i).re)
        + (β : ℂ) • complexifyVec fun i => (v i).im := by
    funext i
    simp
  rw [hlin, hre, him]
  exact E.add_mem (E.smul_mem _ (E.add_mem (E.smul_mem _ hvE) (E.smul_mem _ hwE)))
    (E.smul_mem _ (E.add_mem (E.smul_mem _ hvE) (E.smul_mem _ hwE)))

end Matrix

namespace LinearSystems

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Bounded orbit on the span of unit-circle eigenvectors.** For every square
complex matrix `A` there are `c̲, c̄ > 0` with `c̲‖v‖ ≤ ‖Aᵏv‖ ≤ c̄‖v‖` for every
`v` in the span `E` of the eigenvectors of `A` with unit-circle eigenvalues and
every `k ≥ 0` (Euclidean norm). With an eigenbasis `V` of `E`, `v = Vc` and
`Aᵏv = VΛᵏc` with `‖Λᵏc‖ = ‖c‖`, so `σ‖c‖ ≤ ‖Aᵏv‖ ≤ ‖V‖‖c‖`; the case `k = 0`
eliminates `‖c‖`. -/
theorem exists_cnorm₂_pow_mulVec_bounds (A : Matrix ι ι ℂ) :
    ∃ cl cu : ℝ, 0 < cl ∧ 0 < cu ∧ ∀ v ∈ A.unitCircleEigenspan, ∀ k : ℕ,
      cl * cnorm₂ v ≤ cnorm₂ (A ^ k *ᵥ v) ∧ cnorm₂ (A ^ k *ᵥ v) ≤ cu * cnorm₂ v := by
  classical
  -- an eigenbasis `V = [v₁ ⋯ v_r]` of `E`, `Avⱼ = λⱼvⱼ`, `|λⱼ| = 1`
  obtain ⟨b, hbS, hspan, hli⟩ :=
    exists_linearIndependent ℂ {v : ι → ℂ | v ≠ 0 ∧ ∃ μ : ℂ, ‖μ‖ = 1 ∧ A *ᵥ v = μ • v}
  have : Finite b := hli.finite_of_isNoetherian
  let : Fintype b := Fintype.ofFinite b
  choose μ hμ using fun j : b => (hbS j.2).2
  set V : Matrix ι b ℂ := Matrix.of fun i j => (j : ι → ℂ) i with hVdef
  have hV : ∀ c : b → ℂ, V *ᵥ c = ∑ j, c j • (j : ι → ℂ) := fun c => by
    funext i
    simp [hVdef, mulVec, dotProduct, Finset.sum_apply, mul_comm]
  -- `AᵏVc = VΛᵏc` with `Λ = diag(λⱼ)`
  have hAV : ∀ (k : ℕ) (c : b → ℂ), A ^ k *ᵥ (V *ᵥ c) = V *ᵥ fun j => μ j ^ k * c j := by
    intro k c
    rw [hV, hV, mulVec_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mulVec_smul, pow_mulVec_eq_pow_smul_of_mulVec_eq_smul (hμ j).2 k, smul_smul, mul_comm]
  -- `‖Λᵏc‖ = ‖c‖`, since `|λⱼ| = 1`
  have hΛ : ∀ (k : ℕ) (c : b → ℂ), cnorm₂ (fun j => μ j ^ k * c j) = cnorm₂ c := by
    intro k c
    have hsq : cnorm₂ (fun j => μ j ^ k * c j) ^ 2 = cnorm₂ c ^ 2 := by
      rw [cnorm₂_sq, cnorm₂_sq]
      simp [norm_pow, (hμ _).1]
    exact (sq_eq_sq₀ (cnorm₂_nonneg _) (cnorm₂_nonneg _)).mp hsq
  -- the columns of `V` are independent, so `‖c‖ ≤ K‖Vc‖`
  have hinj : Function.Injective (toEuclideanLin V) := by
    intro x y hxy
    have hVxy : V *ᵥ (EuclideanSpace.equiv b ℂ x) = V *ᵥ (EuclideanSpace.equiv b ℂ y) :=
      congrArg (EuclideanSpace.equiv ι ℂ) hxy
    rw [hV, hV] at hVxy
    exact (EuclideanSpace.equiv b ℂ).injective (hli.fintypeLinearCombination_injective hVxy)
  obtain ⟨K, hK0, hK⟩ := (toEuclideanLin V).injective_iff_antilipschitz.mp hinj
  have hlow : ∀ c : b → ℂ, cnorm₂ c ≤ K * cnorm₂ (V *ᵥ c) := fun c =>
    ZeroHomClass.bound_of_antilipschitz (toEuclideanLin V) hK ((EuclideanSpace.equiv b ℂ).symm c)
  -- `‖Vc‖ ≤ ‖V‖‖c‖`
  set C : ℝ := (opNormC V + 1) * K with hC
  have hup : ∀ c : b → ℂ, cnorm₂ (V *ᵥ c) ≤ (opNormC V + 1) * cnorm₂ c := fun c =>
    (cnorm₂_mulVec_le V c).trans (by nlinarith [cnorm₂_nonneg c])
  have hK0' : (0 : ℝ) < K := hK0
  have hC0 : 0 < C := by
    have := opNormC_nonneg V
    positivity
  refine ⟨C⁻¹, C, inv_pos.mpr hC0, hC0, fun v hv k => ?_⟩
  -- `v = Vc`
  have hvb : v ∈ Submodule.span ℂ (Set.range ((↑) : b → ι → ℂ)) := by
    rwa [Subtype.range_coe, hspan]
  obtain ⟨c, rfl⟩ := Submodule.mem_span_range_iff_exists_fun ℂ |>.mp hvb
  rw [← hV, hAV]
  have hc := hlow c
  have hcΛ := hlow fun j => μ j ^ k * c j
  have hVc := hup c
  have hVcΛ := hup fun j => μ j ^ k * c j
  rw [hΛ] at hcΛ hVcΛ
  have hop := opNormC_nonneg V
  constructor
  · -- `‖v‖ ≤ ‖V‖‖c‖ ≤ ‖V‖K‖VΛᵏc‖`
    rw [inv_mul_le_iff₀ hC0, hC, mul_assoc]
    exact hVc.trans (mul_le_mul_of_nonneg_left hcΛ (by linarith))
  · -- `‖VΛᵏc‖ ≤ ‖V‖‖c‖ ≤ ‖V‖K‖v‖`
    rw [hC, mul_assoc]
    exact hVcΛ.trans (mul_le_mul_of_nonneg_left hc (by linarith))

/-- **The real orbit on the span of `Re v` and `Im v`.** If `v` is an
eigenvector of the real matrix `A` at a unit-circle eigenvalue, there are
`c̲, c̄ > 0` with `c̲‖u‖ ≤ ‖Aᵏu‖ ≤ c̄‖u‖` for every real `u` in the span of `Re v`
and `Im v` and every `k ≥ 0`: `u` lies in the span of the unit-circle
eigenvectors (`Matrix.complexifyVec_mem_unitCircleEigenspan`), where
`exists_cnorm₂_pow_mulVec_bounds` applies. -/
theorem exists_norm₂_pow_mulVec_bounds_of_mem_span_re_im (A : Matrix ι ι ℝ) {v : ι → ℂ}
    {μ : ℂ} (hμ : ‖μ‖ = 1) (hv : v ≠ 0) (hAv : complexify A *ᵥ v = μ • v) :
    ∃ cl cu : ℝ, 0 < cl ∧ 0 < cu ∧
      ∀ u ∈ Submodule.span ℝ {fun i => (v i).re, fun i => (v i).im}, ∀ k : ℕ,
        cl * norm₂ u ≤ norm₂ (A ^ k *ᵥ u) ∧ norm₂ (A ^ k *ᵥ u) ≤ cu * norm₂ u := by
  obtain ⟨cl, cu, hcl, hcu, hbound⟩ := exists_cnorm₂_pow_mulVec_bounds (complexify A)
  refine ⟨cl, cu, hcl, hcu, fun u hu k => ?_⟩
  have hE := complexifyVec_mem_unitCircleEigenspan hμ hv hAv hu
  rw [← cnorm₂_complexifyVec u, ← cnorm₂_complexifyVec (A ^ k *ᵥ u), ← complexify_mulVec,
    complexify_pow]
  exact hbound _ hE k

end LinearSystems

section UnitCircleExamples

open Matrix

/-- The eigenvector `1` of the `1 × 1` identity, whose eigenvalue `1` lies on
the unit circle, is in the span `E`. -/
example : (fun _ => 1 : Fin 1 → ℂ) ∈ (1 : Matrix (Fin 1) (Fin 1) ℂ).unitCircleEigenspan :=
  Submodule.subset_span ⟨fun h => one_ne_zero (congrFun h 0), 1, norm_one, by
    rw [one_mulVec, one_smul]⟩

/-- A real unit-circle eigenvector: the `1 × 1` matrix `−1` has the eigenvector
`1` at `−1`, and the real orbit of `1` is bounded above and below. -/
example : ∃ cl cu : ℝ, 0 < cl ∧ 0 < cu ∧
    ∀ u ∈ Submodule.span ℝ {fun i => ((fun _ => 1 : Fin 1 → ℂ) i).re,
        fun i => ((fun _ => 1 : Fin 1 → ℂ) i).im}, ∀ k : ℕ,
      cl * norm₂ u ≤ norm₂ ((-1 : Matrix (Fin 1) (Fin 1) ℝ) ^ k *ᵥ u) ∧
        norm₂ ((-1 : Matrix (Fin 1) (Fin 1) ℝ) ^ k *ᵥ u) ≤ cu * norm₂ u :=
  LinearSystems.exists_norm₂_pow_mulVec_bounds_of_mem_span_re_im _ (μ := -1) (by simp)
    (fun h => one_ne_zero (congrFun h 0)) (by
      funext i
      fin_cases i
      simp [Matrix.mulVec, dotProduct, complexify_apply])

end UnitCircleExamples

/-! ## Polynomial growth with the unit-circle Jordan block size -/

section UnitCircleGrowth

open Module Finset

/-! ### The Jordan-chain calculus -/


/-! ### The largest unit-circle Jordan block, intrinsically -/

namespace Module.End

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- `k` bounds the unit-circle Jordan blocks of `f`: for every `|μ| = 1`, the
generalized eigenspace is already `ker (f − μ)ᵏ`. -/
def BoundsUnitCircleBlocks (f : End ℂ V) (k : ℕ) : Prop :=
  ∀ μ : ℂ, ‖μ‖ = 1 → f.maxGenEigenspace μ ≤ f.genEigenspace μ k

/-- The dimension bounds the unit-circle blocks. -/
lemma boundsUnitCircleBlocks_finrank (f : End ℂ V) :
    f.BoundsUnitCircleBlocks (finrank ℂ V) :=
  fun μ _ => (f.maxGenEigenspace_eq_genEigenspace_finrank μ).le

/-- `BoundsUnitCircleBlocks` is satisfiable: the dimension bounds the blocks of
the zero endomorphism of `ℂ¹`. -/
example : (0 : End ℂ (Fin 1 → ℂ)).BoundsUnitCircleBlocks (finrank ℂ (Fin 1 → ℂ)) :=
  boundsUnitCircleBlocks_finrank _

/-- **The size of the largest Jordan block of `f` at a unit-circle eigenvalue**,
`1` if there is none: `max 1 k₀`, where `k₀` is the least `k` with
`ker (f − μ)ᵏ = ker (f − μ)^∞` for every `|μ| = 1`; in a Jordan form of `f` this
is the size of the largest block at a unit-circle eigenvalue. -/
noncomputable def unitCircleJordanSize (f : End ℂ V) : ℕ :=
  open Classical in max 1 (Nat.find ⟨_, f.boundsUnitCircleBlocks_finrank⟩)

/-- The unit-circle block size is at least one. -/
lemma one_le_unitCircleJordanSize (f : End ℂ V) : 1 ≤ f.unitCircleJordanSize :=
  le_max_left _ _

/-- The unit-circle block size is at most the dimension (or one). -/
lemma unitCircleJordanSize_le (f : End ℂ V) :
    f.unitCircleJordanSize ≤ max 1 (finrank ℂ V) := by
  classical
  unfold unitCircleJordanSize
  exact max_le_max le_rfl (Nat.find_min' _ f.boundsUnitCircleBlocks_finrank)

/-- The minimal bound is itself a bound, and every bound dominates it. -/
private lemma boundsUnitCircleBlocks_iff_le (f : End ℂ V) (k : ℕ) :
    f.BoundsUnitCircleBlocks k ↔
      (open Classical in Nat.find ⟨_, f.boundsUnitCircleBlocks_finrank⟩) ≤ k := by
  classical
  refine ⟨fun hk => Nat.find_min' _ hk, fun hk μ hμ => ?_⟩
  exact (Nat.find_spec ⟨_, f.boundsUnitCircleBlocks_finrank⟩ μ hμ).trans
    ((f.genEigenspace μ).monotone (by exact_mod_cast hk))

/-- The unit-circle block size bounds the unit-circle blocks:
`ker (f − μ)ᵈ = ker (f − μ)^∞` for every `|μ| = 1`, with `d = unitCircleJordanSize f`. -/
lemma boundsUnitCircleBlocks_unitCircleJordanSize (f : End ℂ V) :
    f.BoundsUnitCircleBlocks f.unitCircleJordanSize := by
  classical
  exact (f.boundsUnitCircleBlocks_iff_le _).mpr (le_max_right _ _)

end Module.End

namespace Module.End

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {f : End ℂ V}

omit [FiniteDimensional ℂ V] in
/-- `ker (g − μ⁻¹)ᵏ = ker (f − μ)ᵏ` for `g = f⁻¹` and `μ ≠ 0`:
`g − μ⁻¹ = −μ⁻¹ g (f − μ)` with commuting factors and `g` invertible. -/
lemma genEigenspace_inv_of_mul_eq_one {g : End ℂ V} (hfg : f * g = 1) (hgf : g * f = 1)
    {μ : ℂ} (hμ : μ ≠ 0) (k : ℕ) :
    g.genEigenspace μ⁻¹ k = f.genEigenspace μ k := by
  have hfac : g - μ⁻¹ • (1 : End ℂ V) = (-μ⁻¹) • (g * (f - μ • 1)) := by
    rw [mul_sub, hgf, mul_smul_comm, mul_one, smul_sub, smul_smul, neg_mul,
      inv_mul_cancel₀ hμ, neg_smul, neg_smul, one_smul, sub_neg_eq_add, neg_add_eq_sub]
  have hcomm : Commute g (f - μ • 1) := by
    refine (Commute.sub_right ?_ ((Commute.one_right g).smul_right μ))
    exact hgf.trans hfg.symm
  have hpow : (g - μ⁻¹ • (1 : End ℂ V)) ^ k = (-μ⁻¹) ^ k • (g ^ k * (f - μ • 1) ^ k) := by
    rw [hfac, smul_pow, hcomm.mul_pow]
  have hgk : Function.Injective (g ^ k) := by
    have : f ^ k * g ^ k = 1 := by
      rw [← (show Commute f g from hfg.trans hgf.symm).mul_pow, hfg, one_pow]
    exact fun a b hab => by
      have := congrArg (f ^ k) hab
      rwa [← Module.End.mul_apply, ← Module.End.mul_apply, ‹f ^ k * g ^ k = 1›] at this
  ext x
  rw [mem_genEigenspace_nat, mem_genEigenspace_nat, LinearMap.mem_ker, LinearMap.mem_ker, hpow,
    LinearMap.smul_apply, Module.End.mul_apply, smul_eq_zero, or_iff_right
    (pow_ne_zero _ (neg_ne_zero.mpr (inv_ne_zero hμ)))]
  exact ⟨fun h => hgk (by rw [h, map_zero]), fun h => by rw [h, map_zero]⟩

/-- **The unit-circle block size is invariant under inversion**, so a growth
bound for the powers of `f⁻¹` can be stated with the block size of `f`: the
generalized eigenspaces of `f⁻¹` at `μ⁻¹` are those of `f` at `μ`, exponent by
exponent, and `μ ↦ μ⁻¹` preserves the unit circle. -/
theorem unitCircleJordanSize_eq_of_mul_eq_one {g : End ℂ V} (hfg : f * g = 1)
    (hgf : g * f = 1) : g.unitCircleJordanSize = f.unitCircleJordanSize := by
  classical
  have hmax : ∀ μ : ℂ, μ ≠ 0 → g.maxGenEigenspace μ⁻¹ = f.maxGenEigenspace μ := by
    intro μ hμ
    rw [g.maxGenEigenspace_eq_genEigenspace_finrank, f.maxGenEigenspace_eq_genEigenspace_finrank,
      genEigenspace_inv_of_mul_eq_one hfg hgf hμ]
  have hbounds : ∀ k, g.BoundsUnitCircleBlocks k ↔ f.BoundsUnitCircleBlocks k := by
    intro k
    refine ⟨fun hg μ hμ => ?_, fun hf μ hμ => ?_⟩
    · have hμ0 : μ ≠ 0 := fun h => by simp [h] at hμ
      have h := hg μ⁻¹ (by rw [norm_inv, hμ, inv_one])
      rwa [hmax μ hμ0, genEigenspace_inv_of_mul_eq_one hfg hgf hμ0] at h
    · have hμ0 : μ ≠ 0 := fun h => by simp [h] at hμ
      have h := hf μ⁻¹ (by rw [norm_inv, hμ, inv_one])
      have e1 : g.maxGenEigenspace μ = f.maxGenEigenspace μ⁻¹ := by
        simpa using hmax μ⁻¹ (inv_ne_zero hμ0)
      have e2 : g.genEigenspace μ k = f.genEigenspace μ⁻¹ k := by
        simpa using genEigenspace_inv_of_mul_eq_one hfg hgf (inv_ne_zero hμ0) k
      rw [e1, e2]
      exact h
  unfold unitCircleJordanSize
  congr 1
  exact Nat.find_congr' (hbounds _)

end Module.End

/-! ### Matrices -/

namespace Matrix

open LinearSystems

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The size of the largest Jordan block of a real matrix at a unit-circle
eigenvalue** (`1` if there is none), read off its complexification. -/
noncomputable def unitCircleJordanSize (A : Matrix ι ι ℝ) : ℕ :=
  Module.End.unitCircleJordanSize (toLin' (complexify A))

/-- **Block sizes of `A⁻¹` and `A` agree on the unit circle.** -/
theorem unitCircleJordanSize_inv {A : Matrix ι ι ℝ} (hA : IsUnit A.det) :
    A⁻¹.unitCircleJordanSize = A.unitCircleJordanSize := by
  unfold unitCircleJordanSize
  refine Module.End.unitCircleJordanSize_eq_of_mul_eq_one ?_ ?_
  · rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, ← complexify_mul, mul_nonsing_inv A hA,
      complexify_one, toLin'_one, Module.End.one_eq_id]
  · rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, ← complexify_mul, nonsing_inv_mul A hA,
      complexify_one, toLin'_one, Module.End.one_eq_id]

end Matrix

namespace LinearSystems

open Matrix

open scoped Matrix.Norms.Operator

variable {n : ℕ}

/-- **Polynomial growth for spectra in the closed unit disk** (endomorphism form):
`‖fᵏv‖ ≤ c(1+k)^{d−1}‖v‖` with `d` the largest unit-circle Jordan block. On a
generalized eigenspace at `|μ| = 1`, `(f − μ)ᵈ` already vanishes
(`Module.End.boundsUnitCircleBlocks_unitCircleJordanSize`), so the binomial
expansion of `fᵏ = (μ + (f − μ))ᵏ` stops at `r < d` and its coefficients are
`C(k,r) ≤ (1+k)^{d−1}`; inside the disk the coefficients `C(k,r)|μ|^{k−r}` are
bounded (`choose_mul_pow_sub_le`). -/
theorem _root_.Module.End.exists_norm_pow_apply_le_unitCircleJordanSize
    (f : Module.End ℂ (Fin n → ℂ)) (hf : ∀ μ ∈ spectrum ℂ f, ‖μ‖ ≤ 1) :
    ∃ c, 0 < c ∧ ∀ (k : ℕ) (v : Fin n → ℂ),
      ‖(f ^ k) v‖ ≤ c * (1 + k : ℝ) ^ (f.unitCircleJordanSize - 1) * ‖v‖ := by
  set d := f.unitCircleJordanSize
  refine exists_norm_pow_apply_le_of_adaptedBasis f _ (fun k => by positivity) fun j => ?_
  set μ := j.1
  set x := adaptedBasis f j
  have hx : x ∈ f.maxGenEigenspace μ := adaptedBasis_mem f j
  have hμ : ‖μ‖ ≤ 1 := hf μ (adaptedBasis_label_mem_spectrum f j)
  have hk1 : ∀ k : ℕ, (1 : ℝ) ≤ 1 + k := fun k => le_add_of_nonneg_right (Nat.cast_nonneg k)
  rcases hμ.eq_or_lt with hμ1 | hμ1
  · -- on the circle the expansion stops at `d`
    have hd : ((f - μ • 1) ^ d) x = 0 := by
      have h := f.boundsUnitCircleBlocks_unitCircleJordanSize μ hμ1 hx
      rwa [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker] at h
    refine ⟨∑ r ∈ range d, ‖((f - μ • 1) ^ r) x‖, fun k => ?_⟩
    rw [pow_apply_eq_sum_of_pow_sub_smul_eq_zero f hd k, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr => ?_)
    rw [norm_smul, norm_mul, norm_pow, Complex.norm_natCast]
    have hr : r ≤ d - 1 := by have := Finset.mem_range.mp hr; omega
    have hcoef := (choose_mul_pow_sub_le_one_add_pow (norm_nonneg _) hμ r k).trans
      (pow_le_pow_right₀ (hk1 k) hr)
    exact (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)).trans_eq (mul_comm _ _)
  · -- inside the disk the coefficients are bounded
    refine ⟨∑ r ∈ range n, 1 / (1 - ‖μ‖) ^ (r + 1) * ‖((f - μ • 1) ^ r) x‖, fun k => ?_⟩
    rw [pow_apply_eq_sum_of_mem f hx k]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun r _ => ?_).trans
      (le_mul_of_one_le_right (Finset.sum_nonneg fun r _ => by
        have : 0 < 1 - ‖μ‖ := by linarith
        positivity) (one_le_pow₀ (hk1 k))))
    rw [norm_smul, norm_mul, norm_pow, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right (choose_mul_pow_sub_le (norm_nonneg _) hμ1 r k)
      (norm_nonneg _)

/-- **Polynomial growth for spectra in the closed unit disk** (`L∞` operator
norm): if every eigenvalue of `A` has `|λ| ≤ 1`, then `‖Aᵏ‖ ≤ c(1+k)^{d−1}` for
`k ≥ 0`, where `d` is the size of the largest Jordan block of `A` at a
unit-circle eigenvalue (`d = 1` if none). Since `d ≤ max 1 n`
(`Module.End.unitCircleJordanSize_le`), this sharpens the exponent `n − 1` of
`norm_pow_mulVec_le_poly`. -/
theorem exists_norm_pow_le_poly (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ μ ∈ spectrum ℂ (complexify A), ‖μ‖ ≤ 1) :
    ∃ c, 0 < c ∧ ∀ k : ℕ, ‖A ^ k‖ ≤ c * (1 + k : ℝ) ^ (A.unitCircleJordanSize - 1) := by
  have hspec : ∀ μ ∈ spectrum ℂ (toLin' (complexify A)), ‖μ‖ ≤ 1 := fun μ hμ =>
    hA μ (by rwa [Matrix.spectrum_toLin'] at hμ)
  obtain ⟨c, hc, hgrowth⟩ :=
    Module.End.exists_norm_pow_apply_le_unitCircleJordanSize (toLin' (complexify A)) hspec
  refine ⟨c, hc, fun k => ?_⟩
  -- the sup-norm orbit bound, read through the complexification
  have hvec : ∀ x : Fin n → ℝ,
      ‖A ^ k *ᵥ x‖ ≤ c * (1 + k : ℝ) ^ (A.unitCircleJordanSize - 1) * ‖x‖ := fun x => by
    have h := hgrowth k (complexifyVec x)
    rwa [← Matrix.toLin'_pow, Matrix.toLin'_apply, ← complexify_pow, complexify_mulVec,
      norm_complexifyVec, norm_complexifyVec] at h
  rw [Matrix.linfty_opNorm_eq_opNorm]
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) hvec

/-- **Polynomial growth for spectra in the closed unit disk** (spectral norm):
if every eigenvalue of `A` has `|λ| ≤ 1`, then `‖Aᵏ‖₂ ≤ c(1+k)^{d−1}` for
`k ≥ 0`, where `d` is the size of the largest Jordan block of `A` at a
unit-circle eigenvalue (`d = 1` if none). -/
theorem exists_opNorm₂_pow_le_poly (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ μ ∈ spectrum ℂ (complexify A), ‖μ‖ ≤ 1) :
    ∃ c, 0 < c ∧ ∀ k : ℕ, opNorm₂ (A ^ k) ≤ c * (1 + k : ℝ) ^ (A.unitCircleJordanSize - 1) := by
  obtain ⟨c, hc, hpow⟩ := exists_norm_pow_le_poly A hA
  refine ⟨(Real.sqrt (Fintype.card (Fin n)) + 1) * c, by positivity, fun k => ?_⟩
  -- `‖Aᵏ‖₂ ≤ √n ‖Aᵏ‖∞`
  calc opNorm₂ (A ^ k) ≤ Real.sqrt (Fintype.card (Fin n)) * ‖A ^ k‖ :=
        opNorm₂_le_sqrt_card_mul_linfty _
    _ ≤ (Real.sqrt (Fintype.card (Fin n)) + 1)
          * (c * (1 + k : ℝ) ^ (A.unitCircleJordanSize - 1)) :=
        mul_le_mul (by linarith) (hpow k) (norm_nonneg _) (by positivity)
    _ = (Real.sqrt (Fintype.card (Fin n)) + 1) * c
          * (1 + k : ℝ) ^ (A.unitCircleJordanSize - 1) := by ring

/-- **Backward powers of an antistable matrix**: if every eigenvalue of `A` has
`|λ| ≥ 1`, then `A` is invertible and `‖A⁻ˡ‖₂ ≤ c(1+l)^{d−1}` with `d` the
largest unit-circle Jordan block of `A`. The growth bound applies to `A⁻¹`,
whose eigenvalues are the inverses (in the closed disk), and whose unit-circle
block size is that of `A` (`Matrix.unitCircleJordanSize_inv`). -/
theorem exists_opNorm₂_inv_pow_le_poly (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ μ ∈ spectrum ℂ (complexify A), 1 ≤ ‖μ‖) :
    ∃ c, 0 < c ∧ ∀ l : ℕ, opNorm₂ (A⁻¹ ^ l) ≤ c * (1 + l : ℝ) ^ (A.unitCircleJordanSize - 1) := by
  have hdet : IsUnit A.det := isUnit_iff_ne_zero.mpr
    (det_ne_zero_of_zero_notMem_spectrum fun h0 => by have h := hA 0 h0; norm_num at h)
  set f := toLin' (complexify A) with hf
  set g := toLin' (complexify A⁻¹) with hg
  have hfg : f * g = 1 := by
    rw [hf, hg, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, ← complexify_mul,
      mul_nonsing_inv A hdet, complexify_one, toLin'_one, Module.End.one_eq_id]
  -- the eigenvalues of `A⁻¹` are inverses of those of `A`, hence in the closed disk
  have hdisk : ∀ μ ∈ spectrum ℂ (complexify A⁻¹), ‖μ‖ ≤ 1 := by
    intro μ hμ
    rw [← Matrix.spectrum_toLin', ← hg, ← Module.End.hasEigenvalue_iff_mem_spectrum] at hμ
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hgv : g v = μ • v := hv.apply_eq_smul
    have hv_eq : v = μ • f v := by
      rw [← map_smul, ← hgv, ← Module.End.mul_apply, hfg, Module.End.one_apply]
    have hμ0 : μ ≠ 0 := fun h => hv.2 (by rw [hv_eq, h, zero_smul])
    have hfv : f v = μ⁻¹ • v := by
      rw [hv_eq, smul_smul, inv_mul_cancel₀ hμ0, one_smul]; conv_lhs => rw [← hv_eq]
    have hinv_mem : μ⁻¹ ∈ spectrum ℂ (complexify A) := by
      rw [← Matrix.spectrum_toLin', ← hf]
      exact (Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr hfv, hv.2⟩).mem_spectrum
    have h1 := hA _ hinv_mem
    rw [norm_inv] at h1
    have hpos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ0
    exact (one_le_inv₀ hpos).mp h1
  obtain ⟨c, hc, hgrowth⟩ := exists_opNorm₂_pow_le_poly A⁻¹ hdisk
  exact ⟨c, hc, fun l => by simpa [unitCircleJordanSize_inv hdet] using hgrowth l⟩

/-- A non-vacuous instance: the identity on `Fin 2` has every eigenvalue in the
closed unit disk, so its powers grow at most polynomially. -/
example : ∃ c, 0 < c ∧ ∀ k : ℕ, opNorm₂ ((1 : Matrix (Fin 2) (Fin 2) ℝ) ^ k) ≤
    c * (1 + k : ℝ) ^ ((1 : Matrix (Fin 2) (Fin 2) ℝ).unitCircleJordanSize - 1) :=
  exists_opNorm₂_pow_le_poly 1 fun μ hμ => by
    rw [complexify_one, spectrum.one_eq] at hμ
    simp_all

end LinearSystems

end UnitCircleGrowth

/-! ## A bounded real orbit at an eigenvalue in the closed unit disc -/

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **A bounded real orbit from an eigenpair**: if `complexify B w = ν w` with
`w ≠ 0` and `‖ν‖ ≤ 1`, the real or the imaginary part `u` of `w` is nonzero and
`‖Bᵏ u‖ ≤ ‖w‖` for every `k`. -/
theorem exists_ne_zero_forall_norm_pow_mulVec_le {B : Matrix ι ι ℝ} {ν : ℂ} {w : ι → ℂ}
    (hw : w ≠ 0) (hBw : complexify B *ᵥ w = ν • w) (hν : ‖ν‖ ≤ 1) :
    ∃ u : ι → ℝ, u ≠ 0 ∧ ∀ k : ℕ, ‖B ^ k *ᵥ u‖ ≤ ‖w‖ := by
  -- the complex orbit is `νᵏ w`, entrywise at most `‖w‖`
  have hpow : ∀ k : ℕ, complexify (B ^ k) *ᵥ w = ν ^ k • w := fun k => by
    rw [complexify_pow]
    exact Matrix.pow_mulVec_eq_pow_smul_of_mulVec_eq_smul hBw k
  have hentry : ∀ (k : ℕ) (i : ι), ‖ν ^ k * w i‖ ≤ ‖w‖ := fun k i => by
    rw [norm_mul, norm_pow]
    calc ‖ν‖ ^ k * ‖w i‖ ≤ 1 * ‖w i‖ :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg ν) hν) (norm_nonneg _)
    _ ≤ ‖w‖ := by rw [one_mul]; exact norm_le_pi_norm w i
  -- the real and the imaginary part each have a bounded real orbit
  have hre : ∀ k : ℕ, ‖B ^ k *ᵥ fun j => (w j).re‖ ≤ ‖w‖ := fun k => by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg w)).mpr fun i => ?_
    rw [← complexify_mulVec_re, hpow, Real.norm_eq_abs, Pi.smul_apply, smul_eq_mul]
    exact le_trans (Complex.abs_re_le_norm _) (hentry k i)
  have him : ∀ k : ℕ, ‖B ^ k *ᵥ fun j => (w j).im‖ ≤ ‖w‖ := fun k => by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg w)).mpr fun i => ?_
    rw [← complexify_mulVec_im, hpow, Real.norm_eq_abs, Pi.smul_apply, smul_eq_mul]
    exact le_trans (Complex.abs_im_le_norm _) (hentry k i)
  -- one of the two parts is nonzero
  by_cases h0 : (fun j => (w j).re) = 0
  · refine ⟨fun j => (w j).im, fun h1 => hw ?_, him⟩
    funext j
    exact Complex.ext (congrFun h0 j) (congrFun h1 j)
  · exact ⟨fun j => (w j).re, h0, hre⟩

/-- **A bounded real orbit at an eigenvalue in the closed unit disc**: a real
matrix with an eigenvalue `‖μ‖ ≤ 1` has a nonzero real vector `u` with
`sup_k ‖Bᵏ u‖ < ∞`. -/
theorem exists_ne_zero_forall_norm_pow_mulVec_le_of_mem_spectrum {B : Matrix ι ι ℝ} {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (complexify B)) (h1 : ‖μ‖ ≤ 1) :
    ∃ u : ι → ℝ, u ≠ 0 ∧ ∃ c : ℝ, ∀ k : ℕ, ‖B ^ k *ᵥ u‖ ≤ c := by
  obtain ⟨w, hw, hBw⟩ := exists_mulVec_eq_smul_of_mem_spectrum hμ
  obtain ⟨u, hu, hb⟩ := exists_ne_zero_forall_norm_pow_mulVec_le hw hBw h1
  exact ⟨u, hu, ‖w‖, hb⟩

/-- **A bounded backward orbit at an eigenvalue on or outside the unit
circle**: an invertible real matrix `A` with an eigenvalue `‖μ‖ ≥ 1` has a
nonzero real vector `u` with `sup_k ‖(A⁻¹)ᵏ u‖ < ∞`. An eigenvector for `μ` is
one for `μ⁻¹` under `A⁻¹`. -/
theorem exists_ne_zero_forall_norm_inv_pow_mulVec_le {A : Matrix ι ι ℝ} (hA : IsUnit A.det)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (complexify A)) (h1 : 1 ≤ ‖μ‖) :
    ∃ u : ι → ℝ, u ≠ 0 ∧ ∃ c : ℝ, ∀ k : ℕ, ‖(A⁻¹) ^ k *ᵥ u‖ ≤ c := by
  obtain ⟨w, hw, hAw⟩ := exists_mulVec_eq_smul_of_mem_spectrum hμ
  have hμ0 : μ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le one_pos h1)
  -- `A⁻¹` sends the eigenvector to `μ⁻¹ w`
  have hinv : complexify A⁻¹ *ᵥ w = μ⁻¹ • w := by
    have hid : complexify A⁻¹ * complexify A = 1 := by
      rw [← complexify_mul, Matrix.nonsing_inv_mul A hA, complexify_one]
    have h := congrArg (complexify A⁻¹ *ᵥ ·) hAw
    simp only [mulVec_mulVec, hid, one_mulVec, mulVec_smul] at h
    calc complexify A⁻¹ *ᵥ w = μ⁻¹ • (μ • (complexify A⁻¹ *ᵥ w)) := by
          rw [smul_smul, inv_mul_cancel₀ hμ0, one_smul]
    _ = μ⁻¹ • w := by rw [← h]
  have hν : ‖μ⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ h1
  obtain ⟨u, hu, hb⟩ := exists_ne_zero_forall_norm_pow_mulVec_le hw hinv hν
  exact ⟨u, hu, ‖w‖, hb⟩

/-- The hypotheses are satisfiable: the identity of `ℝ¹` is invertible with the
eigenvalue `1`. -/
example : IsUnit (1 : Matrix (Fin 1) (Fin 1) ℝ).det ∧
    (1 : ℂ) ∈ spectrum ℂ (complexify (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  refine ⟨by simp, ?_⟩
  rw [complexify_one]
  exact mem_spectrum_of_mulVec_eq_smul (v := fun _ => 1)
    (fun h => by simpa using congrFun h 0) (by simp)

end Matrix
