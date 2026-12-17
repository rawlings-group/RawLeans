/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/
import RawLeans.LinearSystems.Spectral.Growth
import RawLeans.Matrix.EigenBounds
import RawLeans.LinearSystems.Observability

/-!
# The observability-type Gramian of a matrix

`gramian B T = Σ_{k<T} (Bᵏ)ᵀBᵏ`, its quadratic form `v'W_T v = Σ_{k<T} ‖Bᵏv‖₂²`,
and `λ̲(W_T) → ∞` when every eigenvalue of `B` satisfies `|μ| ≥ 1`
(from the linear Gramian growth `LinearSystems.gramian_growth`).

* `LinearSystems.eigMin_gramian_mono`: `λ̲(W_T)` is nondecreasing in `T`;
* `LinearSystems.spectrum_complexify_pow`: `spec(Aᵐ) = {λᵐ : λ ∈ spec(A)}`, so
  `|λ| ≥ 1` passes to `Aᵐ` (`LinearSystems.one_le_norm_of_mem_spectrum_pow`);
* `LinearSystems.eigMin_gramian_pow_tendsto`: the sampled Gramian
  `gramian (A ^ m) κ = Σ_{j<κ} (A^{jm})'A^{jm}` diverges, by compactness: a
  bounded `λ̲` would give, along a convergent sequence of unit minimizers, a
  unit vector with summable sampled orbit energy, whose sampled orbit would
  decay, which `LinearSystems.eq_zero_of_tendsto_pow_mulVec` forbids;
* `LinearSystems.injectionGramian A H κ = Σ_{j<κ} (HAʲ)'(HAʲ)`, with quadratic
  form `v'G_κ v = Σ_{j<κ} ‖HAʲv‖₂²` and nondecreasing `λ_min`;
* `LinearSystems.eq_zero_of_tendsto_mul_pow_mulVec`: for an observable pair
  `(A, H)` whose eigenvalues satisfy `|λ| ≥ 1`, `HAʲv → 0` forces `v = 0`: the
  observability matrix `O` stacks `H, HA, …, HA^{n-1}`, so `HAʲv → 0` gives
  `OAʲv → 0`; `O` has a left inverse, so `Aʲv → 0`; and no orbit of `A` decays;
* `LinearSystems.tendsto_eigMin_injectionGramian`: for such a pair the injected
  gramian diverges however rank-deficient `H'H` is, by the same compactness
  argument as the sampled Gramian, with the previous item as the no-decay fact;
* `LinearSystems.exists_pos_le_sum_norm₂_sq_of_isObservable`: `n` consecutive
  injections see the whole state, `Σ_{i<n} ‖HAⁱw‖₂² ≥ c₀‖w‖₂²`.
-/

namespace LinearSystems

open Matrix Filter

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Gramian `W_T = Σ_{k<T} (Bᵏ)ᵀBᵏ`. -/
noncomputable def gramian (B : Matrix ι ι ℝ) (T : ℕ) :
    Matrix ι ι ℝ :=
  ∑ k ∈ Finset.range T, (B ^ k)ᵀ * B ^ k

/-- The Gramian is symmetric. -/
lemma gramian_isHermitian (B : Matrix ι ι ℝ) (T : ℕ) :
    (gramian B T).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  unfold gramian
  rw [Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

/-- `v'W_T v = Σ_{k<T} ‖Bᵏv‖₂²`. -/
lemma quadForm_gramian (B : Matrix ι ι ℝ) (T : ℕ) (v : ι → ℝ) :
    quadForm (gramian B T) v = ∑ k ∈ Finset.range T, norm₂ (B ^ k *ᵥ v) ^ 2 := by
  unfold gramian quadForm
  rw [Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [norm₂_sq, ← Matrix.mulVec_mulVec, dotProduct_mulVec, Matrix.vecMul_transpose]

end

/-- **The Gramian's smallest eigenvalue diverges**: if every eigenvalue of `B`
satisfies `|μ| ≥ 1` (and `n ≥ 1`), then `λ̲(W_T) → ∞`, read off
`W_T ⪰ c·T·I` at a unit eigenvector of `λ̲(W_T)`. -/
theorem eigMin_gramian_tendsto {n : ℕ} (hn : 0 < n) (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : ∀ μ ∈ spectrum ℂ (complexify B), 1 ≤ ‖μ‖) :
    Tendsto (fun T => eigMin (gramian_isHermitian B T)) atTop atTop := by
  obtain ⟨c, hc, hbound⟩ := gramian_growth B hB
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hlow : ∀ T, 1 ≤ T → c * T ≤ eigMin (gramian_isHermitian B T) := by
    intro T hT
    obtain ⟨x, hx1, hxq⟩ := exists_unit_quadForm_eq_eigMin (gramian_isHermitian B T)
    rw [← hxq, quadForm_gramian]
    have h := hbound x T hT
    rwa [norm₂_sq, hx1, mul_one] at h
  refine tendsto_atTop_mono' atTop (Filter.eventually_atTop.2 ⟨1, hlow⟩) ?_
  exact tendsto_natCast_atTop_atTop.const_mul_atTop hc

end LinearSystems

/-! ### The sampled Gramian, by compactness -/

namespace LinearSystems

open Matrix Filter Topology

section Monotone

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `λ_min` of the Gramian `W_T = Σ_{k<T} (Bᵏ)'Bᵏ` is nondecreasing in `T`: `W_T`
grows by the PSD terms `(Bᵏ)'Bᵏ`, and `λ_min` is the least Rayleigh quotient. -/
theorem eigMin_gramian_mono [Nonempty ι] (B : Matrix ι ι ℝ) :
    Monotone fun T => eigMin (gramian_isHermitian B T) := by
  intro T T' hTT'
  dsimp only
  obtain ⟨x, hx1, hxq⟩ := exists_unit_quadForm_eq_eigMin (gramian_isHermitian B T')
  have hlow := eigMin_dotProduct_le_quadForm (gramian_isHermitian B T) x
  rw [hx1, mul_one] at hlow
  refine hlow.trans ?_
  rw [← hxq, quadForm_gramian, quadForm_gramian]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hTT') fun _ _ _ => sq_nonneg _

end Monotone

section SpectralMapping

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Spectral mapping for powers**: for `m ≥ 1`, the eigenvalues of `Aᵐ` are the
`m`-th powers of those of `A`. -/
theorem spectrum_complexify_pow (A : Matrix ι ι ℝ) {m : ℕ} (hm : 0 < m) :
    spectrum ℂ (complexify (A ^ m)) = (· ^ m) '' spectrum ℂ (complexify A) := by
  rw [complexify_pow]
  exact spectrum.map_pow_of_pos _ hm

/-- If every eigenvalue of `A` has modulus at least one, so does every
eigenvalue of `Aᵐ`, `m ≥ 1`. -/
lemma one_le_norm_of_mem_spectrum_pow {A : Matrix ι ι ℝ}
    (hA : ∀ μ ∈ spectrum ℂ (complexify A), 1 ≤ ‖μ‖) {m : ℕ} (hm : 0 < m) :
    ∀ μ ∈ spectrum ℂ (complexify (A ^ m)), 1 ≤ ‖μ‖ := by
  intro μ hμ
  rw [spectrum_complexify_pow A hm] at hμ
  obtain ⟨ν, hν, rfl⟩ := hμ
  rw [norm_pow]
  exact one_le_pow₀ (hA ν hν)

end SpectralMapping

variable {n : ℕ}

/-- The Euclidean unit sphere `{x : x'x = 1}` is compact. -/
private lemma isCompact_unitSphere : IsCompact {x : Fin n → ℝ | x ⬝ᵥ x = 1} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact isClosed_eq (continuous_id.dotProduct continuous_id) continuous_const
  · refine isBounded_iff_forall_norm_le.mpr ⟨1, fun x hx => (norm_le_norm₂ x).trans ?_⟩
    rw [norm₂, Set.mem_ofPred_eq.mp hx, Real.sqrt_one]

/-- **The sampled state-energy Gramian diverges**: if every eigenvalue of `A`
satisfies `|λ| ≥ 1` (and `n ≥ 1`), then for every sampling period `m ≥ 1`,
`λ_min(Σ_{j<κ} (A^{jm})'A^{jm}) → ∞` as `κ → ∞`. The proof is by compactness:
a bounded `λ_min` would give, along a convergent sequence of unit minimizers, a
unit vector with summable sampled orbit energy, whose sampled orbit therefore
decays, which the no-decay fact forbids. -/
theorem eigMin_gramian_pow_tendsto (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ μ ∈ spectrum ℂ (complexify A), 1 ≤ ‖μ‖) {m : ℕ} (hm : 0 < m) :
    Tendsto (fun κ => eigMin (gramian_isHermitian (A ^ m) κ)) atTop atTop := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine tendsto_atTop_atTop_of_monotone (eigMin_gramian_mono _) fun M => ?_
  by_contra hbdd
  push Not at hbdd
  -- unit vectors attaining `λ_min(G_κ) < M`, and a convergent subsequence
  choose v hv1 hvq using fun κ => exists_unit_quadForm_eq_eigMin (gramian_isHermitian (A ^ m) κ)
  obtain ⟨v₀, hv₀, φ, hφ, hlim⟩ := isCompact_unitSphere.tendsto_subseq (x := v) hv1
  -- every finite sampled energy of the limit is at most `M`
  have hbound : ∀ N, quadForm (gramian (A ^ m) N) v₀ ≤ M := fun N => by
    have hcont : Continuous fun x => quadForm (gramian (A ^ m) N) x :=
      continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
    refine le_of_tendsto ((hcont.tendsto v₀).comp hlim) ?_
    filter_upwards [eventually_ge_atTop N] with κ hκ
    have hNφ : N ≤ φ κ := hκ.trans (hφ.id_le κ)
    calc quadForm (gramian (A ^ m) N) (v (φ κ))
        ≤ quadForm (gramian (A ^ m) (φ κ)) (v (φ κ)) := by
          rw [quadForm_gramian, quadForm_gramian]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNφ)
            fun _ _ _ => sq_nonneg _
      _ = eigMin (gramian_isHermitian (A ^ m) (φ κ)) := hvq _
      _ ≤ M := (hbdd _).le
  -- so the sampled orbit energy is summable and the sampled orbit decays
  have hsum : Summable fun j => norm₂ ((A ^ m) ^ j *ᵥ v₀) ^ 2 :=
    summable_of_sum_range_le (fun _ => sq_nonneg _) fun N => by
      rw [← quadForm_gramian]
      exact hbound N
  have hdecay : Tendsto (fun j => (A ^ m) ^ j *ᵥ v₀) atTop (𝓝 0) := by
    rw [← tendsto_norm₂_zero_iff]
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsum.tendsto_atTop_zero
    simpa [Function.comp_def, Real.sqrt_sq (norm₂_nonneg _)] using hsqrt
  -- the no-decay fact on `Aᵐ` gives `v₀ = 0`, which is not a unit vector
  have hv₀0 := eq_zero_of_tendsto_pow_mulVec (A ^ m) (one_le_norm_of_mem_spectrum_pow hA hm) hdecay
  rw [Set.mem_ofPred_eq, hv₀0, zero_dotProduct] at hv₀
  exact zero_ne_one hv₀

/-- The sampled Gramian of `A = 2` (one state, period one) diverges. -/
example : Tendsto (fun κ => eigMin (gramian_isHermitian (((2 : ℝ) • 1 :
    Matrix (Fin 1) (Fin 1) ℝ) ^ 1) κ)) atTop atTop := by
  refine eigMin_gramian_pow_tendsto Nat.one_pos _ (fun μ hμ => ?_) Nat.one_pos
  have hA : complexify ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = algebraMap ℂ _ 2 := by
    ext i j
    simp [complexify_apply, Matrix.one_apply, Matrix.algebraMap_matrix_apply]
    split <;> simp
  rw [hA, spectrum.scalar_eq] at hμ
  rw [Set.mem_singleton_iff.mp hμ]
  norm_num

end LinearSystems

/-! ### The Gramian of an observable injection -/

namespace LinearSystems

open Matrix Filter Topology

variable {n p : ℕ}

section InjectionGramian

variable {ι π : Type*} [Fintype ι] [DecidableEq ι] [Fintype π]

/-- The injected state-energy gramian `∑_{j<κ} (Aʲ)ᵀHᵀHAʲ`. -/
noncomputable def injectionGramian (A : Matrix ι ι ℝ) (H : Matrix π ι ℝ)
    (κ : ℕ) : Matrix ι ι ℝ :=
  ∑ j ∈ Finset.range κ, (H * A ^ j)ᵀ * (H * A ^ j)

/-- The injected gramian is symmetric. -/
lemma injectionGramian_isHermitian (A : Matrix ι ι ℝ) (H : Matrix π ι ℝ)
    (κ : ℕ) : (injectionGramian A H κ).IsHermitian := by
  rw [IsHermitian, injectionGramian, conjTranspose_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose]

/-- `v'G_κ v = Σ_{j<κ} ‖HAʲv‖₂²` for the injected gramian `G_κ = Σ_{j<κ} (HAʲ)'(HAʲ)`. -/
lemma quadForm_injectionGramian (A : Matrix ι ι ℝ) (H : Matrix π ι ℝ) (κ : ℕ) (v : ι → ℝ) :
    quadForm (injectionGramian A H κ) v = ∑ j ∈ Finset.range κ, norm₂ ((H * A ^ j) *ᵥ v) ^ 2 := by
  rw [injectionGramian, quadForm_sum]
  exact Finset.sum_congr rfl fun j _ => quadForm_transpose_mul_self _ v

/-- `λ_min` of the injected gramian is nondecreasing in `κ`: the gramian grows by the
PSD terms `(HAʲ)'(HAʲ)`, and `λ_min` is the least Rayleigh quotient. -/
theorem eigMin_injectionGramian_mono [Nonempty ι] (A : Matrix ι ι ℝ) (H : Matrix π ι ℝ) :
    Monotone fun κ => eigMin (injectionGramian_isHermitian A H κ) := by
  intro κ κ' hκκ'
  dsimp only
  obtain ⟨x, hx1, hxq⟩ := exists_unit_quadForm_eq_eigMin (injectionGramian_isHermitian A H κ')
  have hlow := eigMin_dotProduct_le_quadForm (injectionGramian_isHermitian A H κ) x
  rw [hx1, mul_one] at hlow
  refine hlow.trans ?_
  rw [← hxq, quadForm_injectionGramian, quadForm_injectionGramian]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hκκ') fun _ _ _ => sq_nonneg _

end InjectionGramian

/-- An observable pair sees the whole state in `n` steps:
`∑_{i<n} ‖HAⁱw‖₂² ≥ c₀‖w‖₂²` with `c₀ > 0`. -/
theorem exists_pos_le_sum_norm₂_sq_of_isObservable {A : Matrix (Fin n) (Fin n) ℝ}
    {H : Matrix (Fin p) (Fin n) ℝ} (hobs : IsObservable A H) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ w : Fin n → ℝ,
      c₀ * norm₂ w ^ 2 ≤ ∑ i ∈ Finset.range n, norm₂ ((H * A ^ i) *ᵥ w) ^ 2 := by
  set O := observabilityMatrix A H
  have hinj : Function.Injective O.mulVec :=
    (isObservable_iff_injective_mulVec_observabilityMatrix A H).mp hobs
  have hPD : (Oᵀ * O).PosDef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using PosDef.conjTranspose_mul_self O hinj
  refine ⟨eigMinPos hPD, eigMinPos_pos hPD, fun w => ?_⟩
  have hlow := eigMinPos_mul_dotProduct_le_quadForm hPD w
  rw [← norm₂_sq] at hlow
  refine hlow.trans (le_of_eq ?_)
  -- `‖Ow‖₂² = ∑_{i<n} ‖HAⁱw‖₂²`, the observability matrix stacking the `HAⁱ`
  rw [quadForm, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hO : (O *ᵥ w) ⬝ᵥ (O *ᵥ w)
      = ∑ k : Fin (Fintype.card (Fin n)), norm₂ ((H * A ^ (k : ℕ)) *ᵥ w) ^ 2 := by
    simp only [dotProduct, Fintype.sum_prod_type, norm₂_sq]
    rfl
  rw [hO, Fin.sum_univ_eq_sum_range (fun i => norm₂ ((H * A ^ i) *ᵥ w) ^ 2),
    Fintype.card_fin]

/-- **An observed orbit that decays is zero**: if every eigenvalue of `A` has
`|λ| ≥ 1` and `(A, H)` is observable, then `HAʲv → 0` forces `v = 0`. Row block
`k` of `OAʲv`, `O` the observability matrix, is `HA^{k+j}v`, so `OAʲv → 0`;
`O` is injective, so its left inverse `(O'O)⁻¹O'` gives `Aʲv → 0`; and no orbit of
`A` decays (`eq_zero_of_tendsto_pow_mulVec`). -/
theorem eq_zero_of_tendsto_mul_pow_mulVec {A : Matrix (Fin n) (Fin n) ℝ}
    {H : Matrix (Fin p) (Fin n) ℝ} (hA : ∀ μ ∈ spectrum ℂ (complexify A), 1 ≤ ‖μ‖)
    (hobs : IsObservable A H) {v : Fin n → ℝ}
    (hv : Tendsto (fun j => (H * A ^ j) *ᵥ v) atTop (𝓝 0)) : v = 0 := by
  set O := observabilityMatrix A H
  -- `OAʲv → 0`: each row block is a shift of the decaying output `HAʲv`
  have hO : Tendsto (fun j => O *ᵥ (A ^ j *ᵥ v)) atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]
    rintro ⟨k, i⟩
    have hshift := (continuous_apply i).tendsto 0 |>.comp (hv.comp (tendsto_add_atTop_nat k))
    refine hshift.congr fun j => ?_
    simp only [Function.comp_apply, O, observabilityMatrix_mulVec_apply, mulVec_mulVec,
      Matrix.mul_assoc, ← pow_add, add_comm j k]
  -- `O` has the left inverse `L = (O'O)⁻¹O'`, so `Aʲv = L(OAʲv) → 0`
  have hinj : Function.Injective O.mulVec :=
    (isObservable_iff_injective_mulVec_observabilityMatrix A H).mp hobs
  have hPD : (Oᵀ * O).PosDef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using PosDef.conjTranspose_mul_self O hinj
  have hLO : (Oᵀ * O)⁻¹ * Oᵀ * O = 1 := by
    rw [Matrix.mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hPD.isUnit)]
  have hdecay : Tendsto (fun j => A ^ j *ᵥ v) atTop (𝓝 0) := by
    have hL := ((continuous_const.matrix_mulVec continuous_id
      (A := fun _ => (Oᵀ * O)⁻¹ * Oᵀ)).tendsto 0).comp hO
    simpa [Function.comp_def, mulVec_mulVec, ← Matrix.mul_assoc, hLO] using hL
  exact eq_zero_of_tendsto_pow_mulVec A hA hdecay

/-- **The injected gramian diverges**: if every eigenvalue of `A` has `|λ| ≥ 1`
and `(A, H)` is observable, then `λ_min(Σ_{j<κ} (Aʲ)'H'HAʲ) → ∞`, however
rank-deficient `H'H` is. The proof is by compactness: a bounded `λ_min` would
give, along a convergent sequence of unit minimizers, a unit vector `v` with
summable injected energy `Σ_j ‖HAʲv‖₂²`, so `HAʲv → 0`, and observability with
no decay (`eq_zero_of_tendsto_mul_pow_mulVec`) gives `v = 0`. -/
theorem tendsto_eigMin_injectionGramian [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    {H : Matrix (Fin p) (Fin n) ℝ} (hA : ∀ μ ∈ spectrum ℂ (complexify A), 1 ≤ ‖μ‖)
    (hobs : IsObservable A H) :
    Tendsto (fun κ => eigMin (injectionGramian_isHermitian A H κ)) atTop atTop := by
  refine tendsto_atTop_atTop_of_monotone (eigMin_injectionGramian_mono A H) fun M => ?_
  by_contra hbdd
  push Not at hbdd
  -- unit vectors attaining `λ_min(G_κ) < M`, and a convergent subsequence
  choose v hv1 hvq using fun κ =>
    exists_unit_quadForm_eq_eigMin (injectionGramian_isHermitian A H κ)
  obtain ⟨v₀, hv₀, φ, hφ, hlim⟩ := isCompact_unitSphere.tendsto_subseq (x := v) hv1
  -- every finite injected energy of the limit is at most `M`
  have hbound : ∀ N, quadForm (injectionGramian A H N) v₀ ≤ M := fun N => by
    have hcont : Continuous fun x => quadForm (injectionGramian A H N) x :=
      continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
    refine le_of_tendsto ((hcont.tendsto v₀).comp hlim) ?_
    filter_upwards [eventually_ge_atTop N] with κ hκ
    have hNφ : N ≤ φ κ := hκ.trans (hφ.id_le κ)
    calc quadForm (injectionGramian A H N) (v (φ κ))
        ≤ quadForm (injectionGramian A H (φ κ)) (v (φ κ)) := by
          rw [quadForm_injectionGramian, quadForm_injectionGramian]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNφ)
            fun _ _ _ => sq_nonneg _
      _ = eigMin (injectionGramian_isHermitian A H (φ κ)) := hvq _
      _ ≤ M := (hbdd _).le
  -- so the injected energy is summable and the observed orbit decays
  have hsum : Summable fun j => norm₂ ((H * A ^ j) *ᵥ v₀) ^ 2 :=
    summable_of_sum_range_le (fun _ => sq_nonneg _) fun N => by
      rw [← quadForm_injectionGramian]
      exact hbound N
  have hdecay : Tendsto (fun j => (H * A ^ j) *ᵥ v₀) atTop (𝓝 0) := by
    rw [← tendsto_norm₂_zero_iff]
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsum.tendsto_atTop_zero
    simpa [Function.comp_def, Real.sqrt_sq (norm₂_nonneg _)] using hsqrt
  -- observability and no decay give `v₀ = 0`, which is not a unit vector
  have hv₀0 := eq_zero_of_tendsto_mul_pow_mulVec hA hobs hdecay
  rw [Set.mem_ofPred_eq, hv₀0, zero_dotProduct] at hv₀
  exact zero_ne_one hv₀

/-- The injected gramian of `A = 2`, `H = 1` (one state) diverges. -/
example : Tendsto (fun κ => eigMin (injectionGramian_isHermitian ((2 : ℝ) • 1 :
    Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) κ)) atTop atTop := by
  refine tendsto_eigMin_injectionGramian (fun μ hμ => ?_) fun x hx => ?_
  · have hA : complexify ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = algebraMap ℂ _ 2 := by
      ext i j
      simp [complexify_apply, Matrix.one_apply, Matrix.algebraMap_matrix_apply]
      split <;> simp
    rw [hA, spectrum.scalar_eq] at hμ
    rw [Set.mem_singleton_iff.mp hμ]
    norm_num
  · simpa using hx ⟨0, by simp⟩

end LinearSystems
