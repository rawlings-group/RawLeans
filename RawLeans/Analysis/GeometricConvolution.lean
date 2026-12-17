import Mathlib
import RawLeans.Matrix.Pseudoinverse
import Mathlib.Analysis.SpecificLimits.Basic
set_option linter.style.header false

namespace GeomSum

/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/

/-
Geometric sums and the convolution of two geometric sequences.

`lem:P2low` needs `∑_{j<k} ρ^{k-1-j} λ^{T-j} ≤ λ^{T-k} · λ/(1-ρλ)`: a Schur
mode driven by an anti-stable one, where the driving term decays *backwards*
from the horizon.  `lem:Wioss` will want the same shape for its cascade.
-/

open Finset

/-- `∑_{i<N} r^i ≤ 1/(1-r)`, uniformly in `N`. -/
lemma geom_sum_le_inv' {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ i ∈ range N, r ^ i ≤ 1 / (1 - r) := by
  have hpos : (0:ℝ) < 1 - r := by linarith
  have h1 : (∑ i ∈ range N, r ^ i) * (r - 1) = r ^ N - 1 := geom_sum_mul r N
  have h2 : (∑ i ∈ range N, r ^ i) * (1 - r) = -((∑ i ∈ range N, r ^ i) * (r - 1)) := by
    ring
  rw [le_div_iff₀ hpos, h2, h1]
  have : (0:ℝ) ≤ r ^ N := pow_nonneg hr N
  linarith

/-- **The convolution bound.**  A Schur mode `ρ` driven by a term that decays
backwards from the horizon at rate `λ` stays of the size of the driving term:

    ∑_{j<k} ρ^{k-1-j} λ^{T-j} ≤ λ^{T-k} · λ/(1-ρλ)      (k ≤ T)

Each summand is `λ^{T-k}` times `(ρλ)^{k-1-j}λ`, so the sum is geometric. -/
lemma geom_convolution {r lam : ℝ} (hr : 0 ≤ r) (hlam : 0 ≤ lam) (hlam1 : lam < 1)
    (hr1 : r < 1) (T k : ℕ) (hk : k ≤ T) :
    ∑ j ∈ range k, r ^ (k - 1 - j) * lam ^ (T - j)
      ≤ lam ^ (T - k) * (lam / (1 - r * lam)) := by
  have hrl : (0:ℝ) ≤ r * lam := mul_nonneg hr hlam
  have hrl1 : r * lam < 1 := by nlinarith
  have hterm : ∀ j ∈ range k, r ^ (k - 1 - j) * lam ^ (T - j)
      = lam ^ (T - k) * ((r * lam) ^ (k - 1 - j) * lam) := by
    intro j hj
    have hjk : j < k := mem_range.1 hj
    have h1 : T - j = (T - k) + (k - 1 - j) + 1 := by omega
    have h2 : (r * lam) ^ (k - 1 - j) = r ^ (k - 1 - j) * lam ^ (k - 1 - j) :=
      mul_pow r lam _
    rw [h1, h2, pow_add, pow_add]
    ring
  rw [sum_congr rfl hterm, ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hlam _)
  rw [← sum_mul, div_eq_mul_inv, mul_comm lam _]
  refine mul_le_mul_of_nonneg_right ?_ hlam
  rw [← one_div, Finset.sum_range_reflect (fun i => (r * lam) ^ i) k]
  exact geom_sum_le_inv' hrl hrl1 k

/-- A sum that decays backwards from the horizon is still geometric. -/
lemma geom_sum_reflect_le {lam : ℝ} (hlam : 0 ≤ lam) (hlam1 : lam < 1) (T : ℕ) :
    ∑ k ∈ range T, lam ^ (T - k) ≤ lam / (1 - lam) := by
  have hidx : ∀ k ∈ range T, lam ^ (T - k) = lam ^ ((T - 1 - k) + 1) := by
    intro k hk
    have : k < T := mem_range.1 hk
    congr 1
    omega
  rw [sum_congr rfl hidx, sum_range_reflect (fun i => lam ^ (i + 1)) T]
  have : ∑ i ∈ range T, lam ^ (i + 1) = lam * ∑ i ∈ range T, lam ^ i := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [pow_succ']
  rw [this, div_eq_mul_inv, ← one_div]
  exact mul_le_mul_of_nonneg_left (geom_sum_le_inv' hlam hlam1 T) hlam

/-- **The cost of a two-rate deviation.**  A quantity bounded by a forward
geometric term plus a backward one has a square sum bounded uniformly in the
horizon.  This is what makes `lem:P2low`'s constant independent of `T`. -/
lemma sum_sq_two_rate {a b rho lam : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hrho : 0 ≤ rho) (hrho1 : rho < 1) (hlam : 0 ≤ lam) (hlam1 : lam < 1)
    {T : ℕ} (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k)
    (hbd : ∀ k ∈ range T, f k ≤ a * rho ^ k + b * lam ^ (T - k)) :
    ∑ k ∈ range T, (f k) ^ 2
      ≤ 2 * a ^ 2 * (1 / (1 - rho ^ 2)) + 2 * b ^ 2 * (lam ^ 2 / (1 - lam ^ 2)) := by
  have hr2 : (0:ℝ) ≤ rho ^ 2 := sq_nonneg _
  have hr21 : rho ^ 2 < 1 := by nlinarith
  have hl2 : (0:ℝ) ≤ lam ^ 2 := sq_nonneg _
  have hl21 : lam ^ 2 < 1 := by nlinarith
  have hstep : ∀ k ∈ range T,
      (f k) ^ 2 ≤ 2 * a ^ 2 * (rho ^ 2) ^ k + 2 * b ^ 2 * (lam ^ 2) ^ (T - k) := by
    intro k hk
    have h1 := hbd k hk
    have h2 := hf k
    have hpr : (0:ℝ) ≤ a * rho ^ k := mul_nonneg ha (pow_nonneg hrho _)
    have hpl : (0:ℝ) ≤ b * lam ^ (T - k) := mul_nonneg hb (pow_nonneg hlam _)
    have e1 : (rho ^ 2) ^ k = (rho ^ k) ^ 2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    have e2 : (lam ^ 2) ^ (T - k) = (lam ^ (T - k)) ^ 2 := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    rw [e1, e2]
    nlinarith [sq_nonneg (a * rho ^ k - b * lam ^ (T - k))]
  refine le_trans (sum_le_sum hstep) ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have hA : ∑ k ∈ range T, (rho ^ 2) ^ k ≤ 1 / (1 - rho ^ 2) := geom_sum_le_inv' hr2 hr21 T
  have hB : ∑ k ∈ range T, (lam ^ 2) ^ (T - k) ≤ lam ^ 2 / (1 - lam ^ 2) :=
    geom_sum_reflect_le hl2 hl21 T
  have hca : (0:ℝ) ≤ 2 * a ^ 2 := by positivity
  have hcb : (0:ℝ) ≤ 2 * b ^ 2 := by positivity
  exact add_le_add (mul_le_mul_of_nonneg_left hA hca) (mul_le_mul_of_nonneg_left hB hcb)

end GeomSum
