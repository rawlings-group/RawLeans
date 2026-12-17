/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Geometric decay and geometric convolutions

Scalar facts about real sequences that decay geometrically:

* `IsGeometricDecay f`: `f T ≤ C ρ^T` for some `C ≥ 0` and `0 < ρ < 1`,
  closed under domination, sums and nonnegative multiples;
* `exists_geom_conv_le`: the convolution `∑_{j<T} ρ^{T-1-j} σ^j` is at most
  `C ρ'^T` for every `ρ'` strictly above `ρ` and `σ` (widening the rate
  absorbs the linear factor at equal rates), and
  `exists_rate_of_le_geom_add_conv`: a sequence dominated by a geometric head
  plus such a convolution decays geometrically;
* `tendsto_zero_of_geometric_conv`: a nonnegative sequence dominated by
  `a ρ^T + ∑_{j<T} ρ^{T-1-j} e_j`, with `ρ < 1` and `e_j → 0`, tends to zero;
* `IsGeometricDecayBelow r f`: `f` decays at every rate strictly above `r`,
  `∀ γ > r, ∃ C ≥ 0, ∀ T, f T ≤ C γᵀ`. Unlike `IsGeometricDecay` it names the
  rate, which survives sums, nonnegative multiples, geometric convolutions
  (`IsGeometricDecayBelow.conv`) and polynomial factors
  (`IsGeometricDecayBelow.of_le_poly_mul_pow`); below `r < 1` it is geometric
  decay (`IsGeometricDecayBelow.isGeometricDecay`).
-/

open Filter Topology

/-! ### Geometric decay -/

/-- A real sequence decays geometrically: `f T ≤ C ρ^T` for some `C ≥ 0`
and `0 < ρ < 1`. -/
def IsGeometricDecay (f : ℕ → ℝ) : Prop :=
  ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ T, f T ≤ C * ρ ^ T

/-- A sequence dominated by a geometrically decaying one decays geometrically. -/
lemma IsGeometricDecay.mono {f g : ℕ → ℝ} (h : IsGeometricDecay f)
    (hle : ∀ T, g T ≤ f T) : IsGeometricDecay g := by
  obtain ⟨C, ρ, hC, hρ0, hρ1, hb⟩ := h
  exact ⟨C, ρ, hC, hρ0, hρ1, fun T => le_trans (hle T) (hb T)⟩

/-- The sum of two geometrically decaying sequences decays geometrically, at the
slower of the two rates. -/
lemma IsGeometricDecay.add {f g : ℕ → ℝ} (hf : IsGeometricDecay f)
    (hg : IsGeometricDecay g) : IsGeometricDecay (fun T => f T + g T) := by
  obtain ⟨C₁, ρ₁, hC₁, hρ₁0, hρ₁1, hb₁⟩ := hf
  obtain ⟨C₂, ρ₂, hC₂, hρ₂0, hρ₂1, hb₂⟩ := hg
  refine ⟨C₁ + C₂, max ρ₁ ρ₂, add_nonneg hC₁ hC₂,
    lt_max_of_lt_left hρ₁0, max_lt hρ₁1 hρ₂1, fun T => ?_⟩
  have h1 : ρ₁ ^ T ≤ (max ρ₁ ρ₂) ^ T :=
    pow_le_pow_left₀ hρ₁0.le (le_max_left _ _) T
  have h2 : ρ₂ ^ T ≤ (max ρ₁ ρ₂) ^ T :=
    pow_le_pow_left₀ hρ₂0.le (le_max_right _ _) T
  calc f T + g T ≤ C₁ * ρ₁ ^ T + C₂ * ρ₂ ^ T :=
        add_le_add (hb₁ T) (hb₂ T)
  _ ≤ C₁ * (max ρ₁ ρ₂) ^ T + C₂ * (max ρ₁ ρ₂) ^ T :=
      add_le_add (mul_le_mul_of_nonneg_left h1 hC₁)
        (mul_le_mul_of_nonneg_left h2 hC₂)
  _ = (C₁ + C₂) * (max ρ₁ ρ₂) ^ T := by ring

/-- A nonnegative multiple of a geometrically decaying sequence decays
geometrically. -/
lemma IsGeometricDecay.const_mul {f : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : IsGeometricDecay f) : IsGeometricDecay (fun T => c * f T) := by
  obtain ⟨C, ρ, hC, hρ0, hρ1, hb⟩ := hf
  refine ⟨c * C, ρ, mul_nonneg hc hC, hρ0, hρ1, fun T => ?_⟩
  calc c * f T ≤ c * (C * ρ ^ T) :=
        mul_le_mul_of_nonneg_left (hb T) hc
  _ = c * C * ρ ^ T := by ring

/-- `c ρ^T` decays geometrically for `c ≥ 0` and `0 < ρ < 1`. -/
lemma isGeometricDecay_const_mul_pow {c ρ : ℝ} (hc : 0 ≤ c) (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) : IsGeometricDecay (fun T => c * ρ ^ T) :=
  ⟨c, ρ, hc, hρ0, hρ1, fun _ => le_rfl⟩

/-- The hypotheses of `IsGeometricDecay` are satisfiable: `2⁻ᵀ` decays
geometrically. -/
example : IsGeometricDecay fun T => (2⁻¹ : ℝ) ^ T :=
  ⟨1, 2⁻¹, zero_le_one, by norm_num, by norm_num, fun T => by rw [one_mul]⟩

/-- A geometrically decaying sequence is bounded above. -/
lemma IsGeometricDecay.bound {f : ℕ → ℝ} (h : IsGeometricDecay f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ T, f T ≤ B := by
  obtain ⟨C, ρ, hC, hρ0, hρ1, hb⟩ := h
  refine ⟨C, hC, fun T => le_trans (hb T) ?_⟩
  calc C * ρ ^ T ≤ C * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ hρ0.le hρ1.le) hC
  _ = C := mul_one C

/-! ### Geometric convolutions -/

/-- `(t+1)·q^t` is bounded for `q < 1`. -/
lemma exists_bound_nat_succ_mul_pow {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ, ((t : ℝ) + 1) * q ^ t ≤ C := by
  have hq' : ‖q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hq0]
    exact hq1
  have hsum := summable_pow_mul_geometric_of_norm_lt_one
    (R := ℝ) 1 hq'
  have h1 : Tendsto (fun t : ℕ => (t : ℝ) ^ 1 * q ^ t) atTop
      (nhds 0) := hsum.tendsto_atTop_zero
  have h2 : Tendsto (fun t : ℕ => q ^ t) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  have h3 : Tendsto (fun t : ℕ => ((t : ℝ) + 1) * q ^ t) atTop
      (nhds 0) := by
    have h4 := h1.add h2
    simp only [pow_one] at h4
    have h5 : (fun t : ℕ => ((t : ℝ) + 1) * q ^ t)
        = fun t : ℕ => (t : ℝ) * q ^ t + q ^ t := by
      funext t
      ring
    rw [h5]
    simpa using h4
  obtain ⟨C, hC⟩ := h3.bddAbove_range
  exact ⟨max C 0, le_max_right _ _, fun t => (hC ⟨t, rfl⟩).trans (le_max_left _ _)⟩

/-- **The geometric convolution bound**: a `ρ`-kernel against a
`σ`-drive is dominated at any rate strictly above both. -/
lemma exists_geom_conv_le {ρ σ ρ' : ℝ} (hρ0 : 0 ≤ ρ) (hσ0 : 0 ≤ σ)
    (hρ : ρ < ρ') (hσ : σ < ρ') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ,
      ∑ j ∈ Finset.range T, ρ ^ (T - 1 - j) * σ ^ j
        ≤ C * ρ' ^ T := by
  have hρ'0 : 0 < ρ' := lt_of_le_of_lt hρ0 hρ
  set m : ℝ := max ρ σ with hm
  have hm0 : 0 ≤ m := le_trans hρ0 (le_max_left _ _)
  have hmρ' : m < ρ' := max_lt hρ hσ
  set q : ℝ := m / ρ' with hq
  have hq0 : 0 ≤ q := div_nonneg hm0 hρ'0.le
  have hq1 : q < 1 := (div_lt_one hρ'0).mpr hmρ'
  obtain ⟨Cg, hCg0, hCgb⟩ := exists_bound_nat_succ_mul_pow hq0 hq1
  refine ⟨Cg / ρ', by positivity, fun T => ?_⟩
  cases T with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, pow_zero,
      mul_one]
    positivity
  | succ t =>
    have hterm : ∀ j ∈ Finset.range (t + 1),
        ρ ^ (t + 1 - 1 - j) * σ ^ j ≤ m ^ t := by
      intro j hj
      have hj' : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have h1 : ρ ^ (t - j) ≤ m ^ (t - j) :=
        pow_le_pow_left₀ hρ0 (le_max_left _ _) _
      have h2 : σ ^ j ≤ m ^ j :=
        pow_le_pow_left₀ hσ0 (le_max_right _ _) _
      have h3 : t + 1 - 1 - j = t - j := by omega
      calc ρ ^ (t + 1 - 1 - j) * σ ^ j
          = ρ ^ (t - j) * σ ^ j := by rw [h3]
      _ ≤ m ^ (t - j) * m ^ j := by
          refine mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = m ^ (t - j + j) := (pow_add m _ _).symm
      _ = m ^ t := by rw [Nat.sub_add_cancel hj']
    have hmq : m ^ t = q ^ t * ρ' ^ t := by
      rw [hq, div_pow]
      field_simp
    calc ∑ j ∈ Finset.range (t + 1), ρ ^ (t + 1 - 1 - j) * σ ^ j
        ≤ ∑ _j ∈ Finset.range (t + 1), m ^ t :=
          Finset.sum_le_sum hterm
    _ = ((t : ℝ) + 1) * m ^ t := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
    _ = (((t : ℝ) + 1) * q ^ t) * ρ' ^ t := by
        rw [hmq]
        ring
    _ ≤ Cg * ρ' ^ t :=
        mul_le_mul_of_nonneg_right (hCgb t) (by positivity)
    _ = Cg / ρ' * ρ' ^ (t + 1) := by
        rw [pow_succ]
        field_simp

/-- **The master rate lemma**: a sequence dominated by a geometric
head plus a geometric convolution is geometric. -/
lemma exists_rate_of_le_geom_add_conv {x : ℕ → ℝ} {a ρ₀ K ρ₁ σ : ℝ}
    (ha : 0 ≤ a) (hK : 0 ≤ K)
    (hρ₀0 : 0 ≤ ρ₀) (hρ₀1 : ρ₀ < 1)
    (hρ₁0 : 0 ≤ ρ₁) (hρ₁1 : ρ₁ < 1) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (hx : ∀ T, x T ≤ a * ρ₀ ^ T
      + K * ∑ j ∈ Finset.range T, ρ₁ ^ (T - 1 - j) * σ ^ j) :
    ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ T, x T ≤ C * ρ ^ T := by
  set m : ℝ := max ρ₀ (max ρ₁ σ) with hm
  have hm0 : 0 ≤ m := le_trans hρ₀0 (le_max_left _ _)
  have hm1 : m < 1 := by
    rw [hm, max_lt_iff, max_lt_iff]
    exact ⟨hρ₀1, hρ₁1, hσ1⟩
  set ρ : ℝ := (m + 1) / 2 with hρdef
  have hρ0 : 0 < ρ := by rw [hρdef]; linarith
  have hρ1 : ρ < 1 := by rw [hρdef]; linarith
  have hmρ : m < ρ := by rw [hρdef]; linarith
  obtain ⟨C₁, hC₁0, hC₁b⟩ := exists_geom_conv_le hρ₁0 hσ0
    (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _))
      hmρ)
    (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _))
      hmρ)
  refine ⟨a + K * C₁, ρ, by positivity, hρ0, hρ1, fun T => ?_⟩
  have h1 : ρ₀ ^ T ≤ ρ ^ T :=
    pow_le_pow_left₀ hρ₀0
      (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hmρ)) T
  calc x T ≤ a * ρ₀ ^ T
      + K * ∑ j ∈ Finset.range T, ρ₁ ^ (T - 1 - j) * σ ^ j := hx T
  _ ≤ a * ρ ^ T + K * (C₁ * ρ ^ T) := by
      refine add_le_add (mul_le_mul_of_nonneg_left h1 ha) ?_
      exact mul_le_mul_of_nonneg_left (hC₁b T) hK
  _ = (a + K * C₁) * ρ ^ T := by ring

/-! ### A geometric kernel against a null sequence -/

/-- **Geometric kernel against a null sequence.** -/
lemma tendsto_zero_of_geometric_conv {a ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {x e : ℕ → ℝ}
    (hx : ∀ T, 0 ≤ x T) (he : ∀ j, 0 ≤ e j)
    (hetend : Tendsto e atTop (nhds 0))
    (hbound : ∀ T, x T ≤ a * ρ ^ T
      + ∑ j ∈ Finset.range T, ρ ^ (T - 1 - j) * e j) :
    Tendsto x atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := ε * (1 - ρ) / 3 with hδ
  have hδ0 : 0 < δ := by
    have : 0 < 1 - ρ := by linarith
    positivity
  -- the input is eventually below δ
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    (hetend.eventually_lt_const hδ0)
  -- the head mass
  set H : ℝ := ∑ j ∈ Finset.range M, e j with hH
  have hH0 : 0 ≤ H := Finset.sum_nonneg fun j _ => he j
  -- pick N beyond which the seed and the head are small
  have hρpow : Tendsto (fun T : ℕ => ρ ^ T) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1
  have hseed : Tendsto (fun T : ℕ => a * ρ ^ T) atTop (nhds 0) := by
    simpa using hρpow.const_mul a
  have hhead : Tendsto (fun T : ℕ => H * ρ ^ T) atTop (nhds 0) := by
    simpa using hρpow.const_mul H
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (hseed.eventually_lt_const (by positivity : (0:ℝ) < ε / 3))
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    (hhead.eventually_lt_const (by positivity : (0:ℝ) < ε / 3))
  refine ⟨max (max N₁ (N₂ + M + 1)) (M + 1), fun T hT => ?_⟩
  have hTN₁ : N₁ ≤ T := le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) hT)
  have hTN₂ : N₂ + M + 1 ≤ T := le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) hT)
  have hTM : M + 1 ≤ T := le_trans (le_max_right _ _) hT
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hx T)]
  -- split the convolution at M
  have hsplit : ∑ j ∈ Finset.range T, ρ ^ (T - 1 - j) * e j
      = ∑ j ∈ Finset.range M, ρ ^ (T - 1 - j) * e j
        + ∑ j ∈ Finset.Ico M T, ρ ^ (T - 1 - j) * e j := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : M ≤ T)]
  -- head: each kernel weight is at most ρ^(T-M)
  have hhead' : ∑ j ∈ Finset.range M, ρ ^ (T - 1 - j) * e j
      ≤ H * ρ ^ (T - M) := by
    rw [hH, Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    have h1 : T - M ≤ T - 1 - j := by omega
    have h2 : ρ ^ (T - 1 - j) ≤ ρ ^ (T - M) :=
      pow_le_pow_of_le_one hρ0.le hρ1.le h1
    calc ρ ^ (T - 1 - j) * e j ≤ ρ ^ (T - M) * e j :=
          mul_le_mul_of_nonneg_right h2 (he j)
    _ = e j * ρ ^ (T - M) := mul_comm _ _
  -- tail: kernel is summable, input below δ
  have htail : ∑ j ∈ Finset.Ico M T, ρ ^ (T - 1 - j) * e j
      ≤ δ / (1 - ρ) := by
    have h1 : ∑ j ∈ Finset.Ico M T, ρ ^ (T - 1 - j) * e j
        ≤ ∑ j ∈ Finset.Ico M T, ρ ^ (T - 1 - j) * δ := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hjM := (Finset.mem_Ico.mp hj).1
      exact mul_le_mul_of_nonneg_left (le_of_lt (hM j hjM))
        (pow_nonneg hρ0.le _)
    have h2 : ∑ j ∈ Finset.Ico M T, ρ ^ (T - 1 - j) * δ
        ≤ (1 - ρ)⁻¹ * δ := by
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ hδ0.le
      -- the kernel weights are distinct powers of ρ, each appearing once
      have h3 : ∑ j ∈ Finset.Ico M T, ρ ^ (T - 1 - j)
          ≤ ∑ k ∈ Finset.range T, ρ ^ k := by
        have himg : ∑ k ∈ (Finset.Ico M T).image (fun j => T - 1 - j),
              ρ ^ k
            = ∑ j ∈ Finset.Ico M T, ρ ^ (T - 1 - j) := by
          refine Finset.sum_image ?_
          intro j₁ h₁ j₂ h₂ hf
          dsimp only at hf
          have e₁ := (Finset.mem_Ico.mp h₁).2
          have e₂ := (Finset.mem_Ico.mp h₂).2
          omega
        rw [← himg]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro k hk
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
          have := (Finset.mem_Ico.mp hj).2
          exact Finset.mem_range.mpr (by omega)
        · intro k _ _
          exact pow_nonneg hρ0.le _
      have h4 : ∑ k ∈ Finset.range T, ρ ^ k ≤ (1 - ρ)⁻¹ := by
        have h5 : 0 < 1 - ρ := by linarith
        have h6 := geom_sum_mul ρ T
        rw [inv_eq_one_div, le_div_iff₀ h5]
        nlinarith [pow_nonneg hρ0.le T]
      exact le_trans h3 h4
    calc ∑ j ∈ Finset.Ico M T, ρ ^ (T - 1 - j) * e j
        ≤ (1 - ρ)⁻¹ * δ := le_trans h1 h2
    _ = δ / (1 - ρ) := by rw [div_eq_inv_mul]
  have hδdiv : δ / (1 - ρ) = ε / 3 := by
    rw [hδ]
    have : (0:ℝ) < 1 - ρ := by linarith
    field_simp
  have hseed' : a * ρ ^ T < ε / 3 := hN₁ T hTN₁
  have hhead'' : H * ρ ^ (T - M) < ε / 3 := by
    have := hN₂ (T - M) (by omega)
    simpa using this
  calc x T ≤ a * ρ ^ T
        + ∑ j ∈ Finset.range T, ρ ^ (T - 1 - j) * e j := hbound T
  _ = a * ρ ^ T + (∑ j ∈ Finset.range M, ρ ^ (T - 1 - j) * e j
        + ∑ j ∈ Finset.Ico M T, ρ ^ (T - 1 - j) * e j) := by
      rw [hsplit]
  _ ≤ a * ρ ^ T + (H * ρ ^ (T - M) + δ / (1 - ρ)) := by
      have := add_le_add hhead' htail
      linarith
  _ < ε / 3 + (ε / 3 + ε / 3) := by
      rw [hδdiv] at *
      have := hseed'
      have := hhead''
      linarith
  _ = ε := by ring

/-! ### Geometric decay at every rate above a given one -/

/-- **`f` decays geometrically at every rate above `r`**: for every `γ > r`
there is `C ≥ 0` with `f T ≤ C γᵀ` for all `T`. -/
def IsGeometricDecayBelow (r : ℝ) (f : ℕ → ℝ) : Prop :=
  ∀ γ : ℝ, r < γ → ∃ C : ℝ, 0 ≤ C ∧ ∀ T, f T ≤ C * γ ^ T

namespace IsGeometricDecayBelow

variable {r r' : ℝ} {f g : ℕ → ℝ}

/-- A bound `f T ≤ c rᵀ` with `r ≥ 0` gives decay at every rate above `r`. -/
lemma of_le_pow {c : ℝ} (hr : 0 ≤ r) (hf : ∀ T, f T ≤ c * r ^ T) :
    IsGeometricDecayBelow r f := by
  intro γ hγ
  refine ⟨max c 0, le_max_right _ _, fun T => ?_⟩
  calc f T ≤ c * r ^ T := hf T
  _ ≤ max c 0 * r ^ T := mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hr T)
  _ ≤ max c 0 * γ ^ T :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hγ.le T) (le_max_right _ _)

/-- `2⁻ᵀ` decays at every rate above `1/2`. -/
example : IsGeometricDecayBelow (1 / 2) fun T => (1 / 2 : ℝ) ^ T :=
  of_le_pow (c := 1) (by norm_num) fun T => by rw [one_mul]

/-- A sequence dominated by one decaying below `r` decays below `r`. -/
lemma mono (hf : IsGeometricDecayBelow r f) (hle : ∀ T, g T ≤ f T) :
    IsGeometricDecayBelow r g := fun γ hγ => by
  obtain ⟨C, hC, hb⟩ := hf γ hγ
  exact ⟨C, hC, fun T => le_trans (hle T) (hb T)⟩

/-- Decay below `r` is decay below every larger `r'`. -/
lemma mono_rate (hf : IsGeometricDecayBelow r f) (hrr' : r ≤ r') :
    IsGeometricDecayBelow r' f := fun γ hγ => hf γ (lt_of_le_of_lt hrr' hγ)

/-- The sum of two sequences decaying below `r` decays below `r`. -/
lemma add (hf : IsGeometricDecayBelow r f) (hg : IsGeometricDecayBelow r g) :
    IsGeometricDecayBelow r (fun T => f T + g T) := fun γ hγ => by
  obtain ⟨C₁, hC₁, hb₁⟩ := hf γ hγ
  obtain ⟨C₂, hC₂, hb₂⟩ := hg γ hγ
  exact ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun T => by
    calc f T + g T ≤ C₁ * γ ^ T + C₂ * γ ^ T := add_le_add (hb₁ T) (hb₂ T)
    _ = (C₁ + C₂) * γ ^ T := by ring⟩

/-- A nonnegative multiple of a sequence decaying below `r` decays below `r`. -/
lemma const_mul (hf : IsGeometricDecayBelow r f) {c : ℝ} (hc : 0 ≤ c) :
    IsGeometricDecayBelow r (fun T => c * f T) := fun γ hγ => by
  obtain ⟨C, hC, hb⟩ := hf γ hγ
  exact ⟨c * C, mul_nonneg hc hC, fun T => by
    calc c * f T ≤ c * (C * γ ^ T) := mul_le_mul_of_nonneg_left (hb T) hc
    _ = c * C * γ ^ T := by ring⟩

/-- **The geometric convolution keeps the rate**: if
`x T ≤ a rᵀ + K ∑_{j<T} r^{T-1-j} d j` with `a, K ≥ 0` and the drive `d`
decaying below `r ≥ 0`, then `x` decays below `r`. For `γ > r` the drive is
bounded at the midpoint rate `(r + γ)/2`, and the convolution of two rates
below `γ` is bounded at `γ` (`exists_geom_conv_le`). -/
lemma conv {x d : ℕ → ℝ} {a K : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (hK : 0 ≤ K)
    (hd : IsGeometricDecayBelow r d)
    (hx : ∀ T, x T ≤ a * r ^ T + K * ∑ j ∈ Finset.range T, r ^ (T - 1 - j) * d j) :
    IsGeometricDecayBelow r x := by
  intro γ hγ
  set γ' := (r + γ) / 2
  have hrγ' : r < γ' := by simp only [γ']; linarith
  have hγ'γ : γ' < γ := by simp only [γ']; linarith
  obtain ⟨Cd, hCd, hdb⟩ := hd γ' hrγ'
  obtain ⟨Cc, hCc, hcb⟩ := exists_geom_conv_le hr (by linarith) hγ hγ'γ
  refine ⟨a + K * Cd * Cc, by positivity, fun T => ?_⟩
  have hsum : ∑ j ∈ Finset.range T, r ^ (T - 1 - j) * d j
      ≤ Cd * (Cc * γ ^ T) := by
    calc ∑ j ∈ Finset.range T, r ^ (T - 1 - j) * d j
        ≤ ∑ j ∈ Finset.range T, r ^ (T - 1 - j) * (Cd * γ' ^ j) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hdb j) (pow_nonneg hr _)
    _ = Cd * ∑ j ∈ Finset.range T, r ^ (T - 1 - j) * γ' ^ j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ Cd * (Cc * γ ^ T) := mul_le_mul_of_nonneg_left (hcb T) hCd
  calc x T ≤ a * r ^ T + K * ∑ j ∈ Finset.range T, r ^ (T - 1 - j) * d j := hx T
  _ ≤ a * γ ^ T + K * (Cd * (Cc * γ ^ T)) := by gcongr
  _ = (a + K * Cd * Cc) * γ ^ T := by ring

/-- **A polynomial factor does not change the rate**: a bound
`f T ≤ c (1+T)^d rᵀ` with `r ≥ 0` gives decay at every rate above `r`. For
`γ > r`, bound `rᵀ` at the midpoint `γ' = (r + γ)/2`; with `q = γ'/γ < 1` the
factor `(1+T)^d qᵀ` tends to zero, so it is bounded. -/
lemma of_le_poly_mul_pow {c : ℝ} {d : ℕ} (hr : 0 ≤ r)
    (hf : ∀ T, f T ≤ c * (1 + T : ℝ) ^ d * r ^ T) :
    IsGeometricDecayBelow r f := by
  intro γ hγ
  set γ' := (r + γ) / 2
  have hγ'0 : 0 < γ' := by simp only [γ']; linarith
  have hγ'γ : γ' < γ := by simp only [γ']; linarith
  have hrγ' : r ≤ γ' := by simp only [γ']; linarith
  have hγ0 : 0 < γ := hγ'0.trans hγ'γ
  set q := γ' / γ
  have hq0 : 0 < q := div_pos hγ'0 hγ0
  have hq1 : q < 1 := (div_lt_one hγ0).mpr hγ'γ
  -- `(1+T)^d q^{T+1}` tends to zero, so it is bounded by some `B ≥ 0`
  have hlim : Tendsto (fun T : ℕ => ((T + 1 : ℕ) : ℝ) ^ d * q ^ (T + 1)) atTop (𝓝 0) :=
    (tendsto_pow_const_mul_const_pow_of_abs_lt_one d (by rwa [abs_of_pos hq0])).comp
      (tendsto_add_atTop_nat 1)
  obtain ⟨B, hB⟩ := hlim.bddAbove_range
  have hBT : ∀ T : ℕ, (1 + T : ℝ) ^ d * q ^ (T + 1) ≤ B := fun T => by
    have h := hB ⟨T, rfl⟩
    simp only [Nat.cast_add, Nat.cast_one] at h
    rwa [add_comm (1 : ℝ)]
  have hB0 : 0 ≤ B := le_trans (by positivity) (hBT 0)
  refine ⟨max c 0 * (B / q), by positivity, fun T => ?_⟩
  have hγ'eq : γ' = q * γ := by simp only [q]; field_simp
  calc f T ≤ c * (1 + T : ℝ) ^ d * r ^ T := hf T
  _ ≤ max c 0 * (1 + T : ℝ) ^ d * γ' ^ T := by
      gcongr
      · exact le_max_left _ _
  _ = max c 0 * ((1 + T : ℝ) ^ d * q ^ (T + 1)) / q * γ ^ T := by
      rw [hγ'eq, mul_pow, pow_succ]
      field_simp
  _ ≤ max c 0 * B / q * γ ^ T := by gcongr; exact hBT T
  _ = max c 0 * (B / q) * γ ^ T := by ring

/-- `(1+T) 2⁻ᵀ` decays at every rate above `1/2`. -/
example : IsGeometricDecayBelow (1 / 2) fun T => (1 + T : ℝ) * (1 / 2 : ℝ) ^ T :=
  of_le_poly_mul_pow (c := 1) (d := 1) (by norm_num) fun T => by rw [one_mul, pow_one]

/-- **Decay below every rate above `r` is decay below `r`.** -/
lemma of_forall_lt (hf : ∀ r', r < r' → IsGeometricDecayBelow r' f) :
    IsGeometricDecayBelow r f :=
  fun γ hγ => hf ((r + γ) / 2) (by linarith) γ (by linarith)

/-- **Decay below `r < 1` is geometric decay**, at the midpoint rate
`(max r 0 + 1)/2`. -/
lemma isGeometricDecay (hf : IsGeometricDecayBelow r f) (hr1 : r < 1) :
    IsGeometricDecay f := by
  set γ := (max r 0 + 1) / 2
  have hγ0 : 0 < γ := by simp only [γ]; have := le_max_right r 0; linarith
  have hγ1 : γ < 1 := by simp only [γ]; have := max_lt hr1 one_pos; linarith
  have hrγ : r < γ := by
    simp only [γ]
    have := le_max_left r 0
    have := max_lt hr1 one_pos
    linarith
  obtain ⟨C, hC, hb⟩ := hf γ hrγ
  exact ⟨C, γ, hC, hγ0, hγ1, hb⟩

/-- A sequence decaying below `r < 1` is bounded above. -/
lemma bound (hf : IsGeometricDecayBelow r f) (hr1 : r < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ T, f T ≤ B :=
  (hf.isGeometricDecay hr1).bound

/-- A nonnegative sequence decaying below `r < 1` tends to zero. -/
lemma tendsto_zero (hf : IsGeometricDecayBelow r f) (hr1 : r < 1) (hf0 : ∀ T, 0 ≤ f T) :
    Tendsto f atTop (𝓝 0) := by
  obtain ⟨C, ρ, -, hρ0, hρ1, hb⟩ := hf.isGeometricDecay hr1
  refine squeeze_zero hf0 hb ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).const_mul C

end IsGeometricDecayBelow
