import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Lagrange

/-!
# Sampled lower bound for polynomials

For a complex polynomial `q` of degree at most `d` and `T ≥ 1`,
`γ_d · T · |q(0)|² ≤ ∑_{k<T} |q(k)|²` with `γ_d = 1 / (2^{2d+2} (2d+1)²)`
(`Polynomial.polySamplingConst_mul_le_sum_sq_norm_eval`). The proof is by
Lagrange interpolation:

* `P := q · q̄` is a complex polynomial of degree at most `2d` with
  `P(x) = |q(x)|²` at every real `x`;
* Lagrange interpolation at the `2d+1` nodes `h, 2h, …, (2d+1)h` reproduces
  `P`, so `P(0) = ∑_r β_r P(rh)` with
  `β_r = ∏_{s≠r} (−s)/(r−s) = (−1)^{r−1} C(2d+1, r)`
  (`LinearSystems.prod_erase_neg_succ_div_sub`), and `|β_r| ≤ 2^{2d+1}` gives
  the stride bound `Polynomial.sq_norm_eval_zero_le_stride`;
* summing over strides `h ≤ H := ⌊(T−1)/(2d+1)⌋` hits each sample at most
  `2d+1` times (`LinearSystems.sum_sum_mul_le`), and `H ≳ T/(2(2d+1))` for
  `T ≥ 2(2d+1)`; smaller `T` are absorbed by the `k = 0` term.
-/

namespace LinearSystems

open Finset Polynomial

/-- **Multiplicity count**: summing `F((i+1)·h)` over strides `h ∈ [1, H]` and
offsets `i < d+1` hits each sample point below `T` at most `d+1` times. -/
lemma sum_sum_mul_le (d H T : ℕ) (F : ℕ → ℝ) (hF : ∀ k, 0 ≤ F k)
    (hHT : (d + 1) * H ≤ T - 1) (hT : 1 ≤ T) :
    ∑ h ∈ Icc 1 H, ∑ i ∈ range (d + 1), F ((i + 1) * h)
      ≤ (d + 1 : ℝ) * ∑ k ∈ range T, F k := by
  rw [Finset.sum_comm]
  have hoffset_sum_le : ∀ i ∈ range (d + 1),
      ∑ h ∈ Icc 1 H, F ((i + 1) * h) ≤ ∑ k ∈ range T, F k := by
    intro i hi
    rw [Finset.mem_range] at hi
    have himage_sum : ∑ k ∈ (Icc 1 H).image (fun h => (i + 1) * h), F k
        = ∑ h ∈ Icc 1 H, F ((i + 1) * h) := by
      refine Finset.sum_image fun x _ y _ hxy => ?_
      exact Nat.eq_of_mul_eq_mul_left (by omega) hxy
    rw [← himage_sum]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => hF k)
    intro k hk
    rw [Finset.mem_image] at hk
    obtain ⟨h, hh, rfl⟩ := hk
    rw [Finset.mem_Icc] at hh
    rw [Finset.mem_range]
    have hsample_le : (i + 1) * h ≤ (d + 1) * H :=
      Nat.mul_le_mul (by omega) hh.2
    exact Nat.lt_of_le_of_lt (le_trans hsample_le hHT) (Nat.sub_lt hT one_pos)
  calc ∑ i ∈ range (d + 1), ∑ h ∈ Icc 1 H, F ((i + 1) * h)
      ≤ ∑ _i ∈ range (d + 1), ∑ k ∈ range T, F k :=
        Finset.sum_le_sum hoffset_sum_le
  _ = (d + 1 : ℝ) * ∑ k ∈ range T, F k := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      ring

/-- The sampling constant `γ_d = 1 / (2^{2d+2} (2d+1)²)`. -/
noncomputable def polySamplingConst (d : ℕ) : ℝ :=
  ((2 : ℝ) ^ (2 * d + 2) * (2 * (d : ℝ) + 1) ^ 2)⁻¹

/-- The sampling constant is positive. -/
lemma polySamplingConst_pos (d : ℕ) : 0 < polySamplingConst d := by
  unfold polySamplingConst
  positivity

/-! ### The Lagrange coefficients at equispaced nodes -/

/-- `∏_{j < N, j ≠ i} (j+1) = N! / (i+1)`. -/
private lemma prod_erase_succ (N i : ℕ) (hi : i < N) :
    ∏ j ∈ (range N).erase i, ((j : ℝ) + 1)
      = (N.factorial : ℝ) / ((i : ℝ) + 1) := by
  have hfactor_out := Finset.mul_prod_erase (range N) (fun j => ((j : ℝ) + 1))
    (mem_range.mpr hi)
  have hfac : ∏ j ∈ range N, ((j : ℝ) + 1) = (N.factorial : ℝ) := by
    rw [Nat.factorial_eq_prod_range_add_one]
    push_cast
    rfl
  rw [hfac] at hfactor_out
  rw [eq_div_iff (by positivity), mul_comm]
  exact hfactor_out

/-- `∏_{j < N, j ≠ i} (i − j) = (−1)^{N−1−i} · i! · (N−1−i)!`. -/
private lemma prod_erase_sub (N i : ℕ) (hi : i < N) :
    ∏ j ∈ (range N).erase i, ((i : ℝ) - j)
      = (-1) ^ (N - 1 - i) * (i.factorial : ℝ)
        * ((N - 1 - i).factorial : ℝ) := by
  have hsplit : (range N).erase i = range i ∪ Ico (i + 1) N := by
    ext j
    simp only [mem_erase, mem_range, mem_union, mem_Ico]
    omega
  have hdisj : Disjoint (range i) (Ico (i + 1) N) := by
    rw [Finset.disjoint_left]
    intro j hj hj'
    simp only [mem_range, mem_Ico] at hj hj'
    omega
  rw [hsplit, prod_union hdisj]
  -- the lower block: `∏_{j<i} (i − j) = i!`
  have hlower_product : ∏ j ∈ range i, ((i : ℝ) - j) = (i.factorial : ℝ) := by
    rw [Nat.factorial_eq_prod_range_add_one]
    push_cast
    rw [← Finset.prod_range_reflect (fun j => ((j : ℝ) + 1)) i]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    have hc : ((i - 1 - j : ℕ) : ℝ) = (i : ℝ) - 1 - j := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hc]
    ring
  -- the upper block: `∏_{i<j<N} (i − j) = (−1)^{N−1−i} (N−1−i)!`
  have hupper_product : ∏ j ∈ Ico (i + 1) N, ((i : ℝ) - j)
      = (-1) ^ (N - 1 - i) * ((N - 1 - i).factorial : ℝ) := by
    rw [Finset.prod_Ico_eq_prod_range]
    rw [show N - (i + 1) = N - 1 - i from by omega]
    have hterm : ∀ k ∈ range (N - 1 - i),
        ((i : ℝ) - ((i + 1 + k : ℕ) : ℝ)) = (-1) * ((k : ℝ) + 1) := by
      intro k _
      push_cast
      ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib,
      Finset.prod_const, card_range, Nat.factorial_eq_prod_range_add_one]
    push_cast
    rfl
  rw [hlower_product, hupper_product]
  ring

/-- **The Lagrange coefficient** for evaluating at `0` from the nodes
`1, …, N` (any common stride cancels):
`β_r = ∏_{s≠r} (−s)/(r−s) = (−1)^{r−1} C(N, r)`, written with `r = i+1`. -/
theorem prod_erase_neg_succ_div_sub (N i : ℕ) (hi : i < N) :
    ∏ j ∈ (range N).erase i, ((-((j : ℝ) + 1)) / ((i : ℝ) - j))
      = (-1) ^ i * (N.choose (i + 1) : ℝ) := by
  rw [Finset.prod_div_distrib]
  have hneg : ∏ j ∈ (range N).erase i, (-((j : ℝ) + 1))
      = (-1) ^ (N - 1) * ∏ j ∈ (range N).erase i, ((j : ℝ) + 1) := by
    have hterm : ∀ j ∈ (range N).erase i,
        (-((j : ℝ) + 1)) = (-1) * ((j : ℝ) + 1) := fun j _ => by ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib,
      Finset.prod_const, card_erase_of_mem (mem_range.mpr hi), card_range]
  rw [hneg, prod_erase_succ N i hi, prod_erase_sub N i hi]
  have hchoose : (N.choose (i + 1) : ℝ) * ((i + 1).factorial : ℝ)
      * ((N - (i + 1)).factorial : ℝ) = (N.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial
      (by omega : i + 1 ≤ N)
  rw [show N - (i + 1) = N - 1 - i from by omega] at hchoose
  have hfs : ((i + 1).factorial : ℝ) = ((i : ℝ) + 1) * (i.factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  rw [hfs] at hchoose
  have hsign : ((-1 : ℝ) ^ (N - 1)) = (-1) ^ (N - 1 - i) * (-1) ^ i := by
    rw [← pow_add]
    congr 1
    omega
  rw [hsign]
  have hi1 : ((i : ℝ) + 1) ≠ 0 := by positivity
  have hif : (i.factorial : ℝ) ≠ 0 := by positivity
  have hNf : ((N - 1 - i).factorial : ℝ) ≠ 0 := by positivity
  have hpm : ((-1 : ℝ) ^ (N - 1 - i)) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [div_eq_iff (mul_ne_zero (mul_ne_zero hpm hif) hNf), ← hchoose]
  field_simp

/-- The coefficient magnitudes are binomials, hence at most `2^N`
(`∑_r |β_r| = 2^N − 1 < 2^N`). -/
private lemma abs_prod_erase_neg_succ_div_sub_le (N i : ℕ) (hi : i < N) :
    |∏ j ∈ (range N).erase i, ((-((j : ℝ) + 1)) / ((i : ℝ) - j))|
      ≤ (2 : ℝ) ^ N := by
  rw [prod_erase_neg_succ_div_sub N i hi, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  have hchoose_le_sum : N.choose (i + 1) ≤ ∑ m ∈ range (N + 1), N.choose m :=
    Finset.single_le_sum (fun m _ => Nat.zero_le _)
      (mem_range.mpr (by omega))
  rw [Nat.sum_range_choose] at hchoose_le_sum
  exact_mod_cast hchoose_le_sum

end LinearSystems

namespace Polynomial

open Finset LinearSystems

/-! ### The stride bound and the sampled bound -/

/-- **The stride bound**: for `q` of degree `≤ d` and
any stride `h ≥ 1`, `|q(0)|² ≤ 2^{2d+1} ∑_{r=1}^{2d+1} |q(rh)|²`, via
`P = q·q̄` of degree `≤ 2d` interpolated at the nodes `rh`. -/
theorem sq_norm_eval_zero_le_stride (d : ℕ) (q : Polynomial ℂ)
    (hq : q.natDegree ≤ d) (h : ℕ) (hh : 1 ≤ h) :
    ‖q.eval 0‖ ^ 2
      ≤ (2 : ℝ) ^ (2 * d + 1)
        * ∑ i ∈ range (2 * d + 1), ‖q.eval (((i + 1) * h : ℕ) : ℂ)‖ ^ 2 := by
  classical
  set N := 2 * d + 1 with hN
  -- `P = q·q̄`, real-valued `|q|²` on the real axis
  set P : Polynomial ℂ := q * q.map (starRingEnd ℂ) with hP
  have hPeval : ∀ x : ℝ,
      P.eval (x : ℂ) = ((‖q.eval (x : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [hP, eval_mul, eval_map]
    have hconj_eval : q.eval₂ (starRingEnd ℂ) (x : ℂ)
        = (starRingEnd ℂ) (q.eval (x : ℂ)) := by
      conv_lhs => rw [← Complex.conj_ofReal x]
      exact eval₂_hom _ _
    rw [hconj_eval, Complex.mul_conj']
    push_cast
    ring
  have hPdeg : P.natDegree ≤ 2 * d := by
    rw [hP]
    refine natDegree_mul_le.trans ?_
    have hmap_degree : (q.map (starRingEnd ℂ)).natDegree ≤ d :=
      natDegree_map_le.trans hq
    omega
  -- the nodes `v i = (i+1)h`, distinct
  set v : ℕ → ℂ := fun i => (((i + 1) * h : ℕ) : ℂ) with hv
  have hvs : Set.InjOn v (range N : Set ℕ) := by
    intro i _ j _ hij
    simp only [hv] at hij
    have hmul_eq : (i + 1) * h = (j + 1) * h := by exact_mod_cast hij
    have hoffset_eq : i + 1 = j + 1 :=
      Nat.eq_of_mul_eq_mul_right (by omega) hmul_eq
    omega
  have hdeg : P.degree < ((range N).card : WithBot ℕ) := by
    rw [card_range]
    refine lt_of_le_of_lt degree_le_natDegree ?_
    exact_mod_cast (show P.natDegree < N by omega)
  -- Lagrange reproduces `P`; evaluate at `0`
  have hinterpolate := Lagrange.eq_interpolate (s := range N) (v := v) hvs hdeg
  have hP_zero_sum := congrArg (Polynomial.eval (0 : ℂ)) hinterpolate
  rw [Lagrange.interpolate_eq_sum, eval_finsetSum] at hP_zero_sum
  -- each term: `P(v i) · β_i` with `β_i = ∏ (0 − v j)/(v i − v j)`
  have hterm : ∀ i ∈ range N,
      Polynomial.eval 0 (C (P.eval (v i) / ∏ j ∈ (range N).erase i, (v i - v j))
          * ∏ j ∈ (range N).erase i, (X - C (v j)))
        = P.eval (v i)
          * ((∏ j ∈ (range N).erase i, ((-((j : ℝ) + 1)) / ((i : ℝ) - j)) : ℝ) : ℂ) := by
    intro i hi
    rw [mem_range] at hi
    rw [eval_mul, eval_C, eval_prod]
    simp only [eval_sub, eval_X, eval_C, zero_sub]
    rw [div_mul_eq_mul_div, mul_div_assoc, ← Finset.prod_div_distrib]
    congr 1
    push_cast
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [mem_erase, mem_range] at hj
    simp only [hv]
    push_cast
    have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
    have hij : ((i : ℂ) - j) ≠ 0 := by
      have : (i : ℂ) ≠ j := by exact_mod_cast hj.1.symm
      exact sub_ne_zero.mpr this
    have hden : ((i : ℂ) + 1) * h - ((j : ℂ) + 1) * h ≠ 0 := by
      have : ((i : ℂ) + 1) * h - ((j : ℂ) + 1) * h = ((i : ℂ) - j) * h := by
        ring
      rw [this]
      exact mul_ne_zero hij hh0
    rw [div_eq_div_iff hden hij]
    ring
  rw [Finset.sum_congr rfl hterm] at hP_zero_sum
  -- `|q(0)|² = |P(0)| ≤ ∑ |P(v i)| |β_i| ≤ 2^N ∑ |q((i+1)h)|²`
  have hq0 : ‖q.eval 0‖ ^ 2 = ‖P.eval 0‖ := by
    have hP_zero : P.eval 0 = ((‖q.eval 0‖ ^ 2 : ℝ) : ℂ) := by
      simpa using hPeval 0
    rw [hP_zero, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  rw [hq0, hP_zero_sum]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [mem_range] at hi
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hPv : ‖P.eval (v i)‖ = ‖q.eval (((i + 1) * h : ℕ) : ℂ)‖ ^ 2 := by
    have hP_sample := hPeval (((i + 1) * h : ℕ) : ℝ)
    simp only [Complex.ofReal_natCast] at hP_sample
    simp only [hv]
    rw [hP_sample, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  rw [hPv]
  have hβ := abs_prod_erase_neg_succ_div_sub_le N i hi
  have hnn : (0 : ℝ) ≤ ‖q.eval (((i + 1) * h : ℕ) : ℂ)‖ ^ 2 := by positivity
  calc ‖q.eval (((i + 1) * h : ℕ) : ℂ)‖ ^ 2
        * |∏ j ∈ (range N).erase i, ((-((j : ℝ) + 1)) / ((i : ℝ) - j))|
      ≤ ‖q.eval (((i + 1) * h : ℕ) : ℂ)‖ ^ 2 * (2 : ℝ) ^ N :=
        mul_le_mul_of_nonneg_left hβ hnn
    _ = (2 : ℝ) ^ (2 * d + 1) * ‖q.eval (((i + 1) * h : ℕ) : ℂ)‖ ^ 2 := by
        rw [hN]; ring

/-- **Sampled lower bound for polynomials**: a complex polynomial of degree at most `d` satisfies
`∑_{k<T} |q(k)|² ≥ γ_d · T · |q(0)|²` for every `T ≥ 1`, with
`γ_d = 1 / (2^{2d+2} (2d+1)²)` — Lagrange interpolation of `|q|²` at
equispaced strides, then the multiplicity count over strides. -/
theorem polySamplingConst_mul_le_sum_sq_norm_eval (d : ℕ) (q : Polynomial ℂ)
    (hq : q.natDegree ≤ d) (T : ℕ) (hT : 1 ≤ T) :
    polySamplingConst d * T * ‖q.eval 0‖ ^ 2
      ≤ ∑ k ∈ range T, ‖q.eval (k : ℂ)‖ ^ 2 := by
  have hFnonneg : ∀ k : ℕ, (0 : ℝ) ≤ ‖q.eval (k : ℂ)‖ ^ 2 :=
    fun k => by positivity
  set N := 2 * d + 1 with hN
  have hNr : (N : ℝ) = 2 * (d : ℝ) + 1 := by rw [hN]; push_cast; ring
  have hpow : (2 : ℝ) ^ (2 * d + 2) = 2 * (2 : ℝ) ^ N := by
    rw [hN, pow_succ]; ring
  rcases lt_or_ge T (2 * N) with hsmall | hlarge
  · -- small horizons: the `k = 0` term alone
    have hzero_term_le :
        ‖q.eval ((0 : ℕ) : ℂ)‖ ^ 2 ≤ ∑ k ∈ range T, ‖q.eval (k : ℂ)‖ ^ 2 :=
      Finset.single_le_sum (fun k _ => hFnonneg k)
        (Finset.mem_range.mpr (by omega))
    have hγT : polySamplingConst d * T ≤ 1 := by
      unfold polySamplingConst
      rw [inv_mul_le_iff₀ (by positivity), mul_one]
      have hT_le_twoN : (T : ℝ) ≤ 2 * N := by exact_mod_cast hsmall.le
      have hdenom_bound :
          (2 : ℝ) * N ≤ (2 : ℝ) ^ (2 * d + 2) * (2 * (d : ℝ) + 1) ^ 2 := by
        rw [← hNr]
        have hN_le_pow : (N : ℝ) ≤ (2 : ℝ) ^ N := by
          exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
        have hN1 : (1 : ℝ) ≤ N := by rw [hNr]; linarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)]
        rw [hpow]
        nlinarith [hN_le_pow, hN1, sq_nonneg ((N : ℝ) - 1)]
      linarith
    calc polySamplingConst d * T * ‖q.eval 0‖ ^ 2
        ≤ 1 * ‖q.eval 0‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hγT (by positivity)
      _ = ‖q.eval ((0 : ℕ) : ℂ)‖ ^ 2 := by simp
      _ ≤ _ := hzero_term_le
  · -- large horizons: strides
    set H : ℕ := (T - 1) / N with hH
    have hHle : N * H ≤ T - 1 := by
      rw [hH, mul_comm]
      exact Nat.div_mul_le_self (T - 1) N
    have hTH : T ≤ 2 * (N * H) := by
      -- `T = N*H + r + 1` with `r < N` and `H ≥ 1`, so `T ≤ 2NH`.
      have hquotient_remainder := Nat.div_add_mod (T - 1) N
      rw [← hH] at hquotient_remainder
      have hmodlt : (T - 1) % N < N := Nat.mod_lt _ (by omega)
      have hHge_one : 1 ≤ H := by
        rw [hH]
        exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have hN_le_NH : N ≤ N * H := Nat.le_mul_of_pos_right N hHge_one
      omega
    -- sum the stride bound over `h ∈ [1, H]`
    have hsumstride : (H : ℝ) * ‖q.eval 0‖ ^ 2
        ≤ (2 : ℝ) ^ N *
          ∑ h ∈ Icc 1 H, ∑ i ∈ range N, ‖q.eval (((i + 1) * h : ℕ) : ℂ)‖ ^ 2 := by
      have hstride_sum : ∑ _h ∈ Icc 1 H, ‖q.eval 0‖ ^ 2
          ≤ ∑ h ∈ Icc 1 H, (2 : ℝ) ^ N *
              ∑ i ∈ range N, ‖q.eval (((i + 1) * h : ℕ) : ℂ)‖ ^ 2 := by
        refine Finset.sum_le_sum fun h hh => ?_
        rw [mem_Icc] at hh
        exact sq_norm_eval_zero_le_stride d q hq h hh.1
      rw [Finset.sum_const, Nat.card_Icc, ← Finset.mul_sum, nsmul_eq_mul] at hstride_sum
      simpa [Nat.add_sub_cancel] using hstride_sum
    have hmultiplicity := sum_sum_mul_le (2 * d) H T
      (fun k => ‖q.eval (k : ℂ)‖ ^ 2)
      hFnonneg hHle hT
    -- chain the two bounds
    have hchain : (H : ℝ) * ‖q.eval 0‖ ^ 2
        ≤ (2 : ℝ) ^ N * ((N : ℝ) *
            ∑ k ∈ range T, ‖q.eval (k : ℂ)‖ ^ 2) := by
      refine le_trans hsumstride (mul_le_mul_of_nonneg_left ?_ (by positivity))
      -- each sample is hit by at most N strides
      simpa [hN, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hmultiplicity
    -- convert `T ≤ 2NH` into the target inequality
    have hTr : (T : ℝ) ≤ 2 * ((N : ℝ) * H) := by exact_mod_cast hTH
    unfold polySamplingConst
    rw [inv_mul_eq_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc (T : ℝ) * ‖q.eval 0‖ ^ 2
        ≤ (2 * ((N : ℝ) * H)) * ‖q.eval 0‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hTr (by positivity)
      _ = (2 * (N : ℝ)) * ((H : ℝ) * ‖q.eval 0‖ ^ 2) := by ring
      _ ≤ (2 * (N : ℝ)) * ((2 : ℝ) ^ N * ((N : ℝ) *
            ∑ k ∈ range T, ‖q.eval (k : ℂ)‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hchain (by positivity)
      _ = (∑ k ∈ range T, ‖q.eval (k : ℂ)‖ ^ 2)
            * ((2 : ℝ) ^ (2 * d + 2) * (2 * (d : ℝ) + 1) ^ 2) := by
          rw [hpow, ← hNr]
          ring

end Polynomial
