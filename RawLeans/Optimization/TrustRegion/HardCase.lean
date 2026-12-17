import Mathlib
import RawLeans.Matrix.Pseudoinverse
import RawLeans.Optimization.TrustRegion.Problem
import RawLeans.Optimization.QuadMinSemidef
import RawLeans.Optimization.Saddle
set_option linter.style.header false

namespace Optimization

/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/

/-
Completing the existence half of prop:conquad part 2: a multiplier `λ*` and a
unit-norm `w*` exist for EVERY `d`, so `conquad_saddle` always applies.

Three cases, by where the secular function
`g(λ) = ∑ᵢ cᵢ²/(λ-μᵢ)²` sits relative to one at the top of the spectrum `a`:

  * `c` does not vanish at `a`.  Then `g(λ) → ∞` as `λ ↘ a` and the root is
    `secular_root`, already in `Conquad`.
  * `c` vanishes at `a` and `g(a) > 1`.  Then `g` is finite and continuous at
    `a`, decreasing to zero, so the root is above `a` by the intermediate value
    theorem -- `secular_root_of_gt_one` below.  This case had no theorem.
  * `c` vanishes at `a` and `g(a) ≤ 1`.  The hard case: no root above `a`, and
    the optimum sits at `λ = a` with the free coordinates of the stationary set
    used to reach unit norm -- `exists_unit_stationary_at_top` below.  `Conquad`
    treats this through `exists_unit_stationary`, which needs the pseudoinverse
    bound `‖(D-aI)⁺d‖ ≤ 1` as a hypothesis; here it is built directly in
    eigencoordinates, so the spectral condition `g(a) ≤ 1` is what is assumed
    and no pseudoinverse appears.

The three combine as `conquad_saddle_exists`.
-/

open Matrix Set

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The secular function above the spectrum -/

/-- `g(λ) = ∑ᵢ cᵢ²/(λ-μᵢ)²` is continuous up to the end point when `c` vanishes
there: those terms are identically zero and the rest have no pole. -/
theorem secular_continuousOn {ι : Type*} [Fintype ι] (c μ : ι → ℝ) {a : ℝ}
    (hμ : ∀ i, μ i ≤ a) (hz0 : ∀ i, μ i = a → c i = 0) :
    ContinuousOn (fun lam : ℝ => ∑ i, (c i) ^ 2 / (lam - μ i) ^ 2) (Ici a) := by
  refine continuousOn_finsetSum _ fun i _ => ?_
  rcases eq_or_lt_of_le (hμ i) with heq | hlt
  · rw [hz0 i heq]
    have hconst : (fun lam : ℝ => (0:ℝ) ^ 2 / (lam - μ i) ^ 2) = fun _ => (0:ℝ) := by
      funext lam
      norm_num
    rw [hconst]
    exact continuousOn_const
  · refine ContinuousOn.div continuousOn_const
      (((continuous_id.sub continuous_const).pow 2).continuousOn) fun x hx => ?_
    have hax : a ≤ x := mem_Ici.mp hx
    have hpos : (0:ℝ) < x - μ i := by linarith
    positivity

/-- **The missing root.**  If `c` vanishes at the top of the spectrum but the
secular function still exceeds one there, the equation has a root above the
spectrum.  `secular_root` cannot reach this case: it works from the pole that
a nonvanishing `cⱼ` creates, and here there is none. -/
theorem secular_root_of_gt_one {ι : Type*} [Fintype ι] (c μ : ι → ℝ) {a : ℝ}
    (hμ : ∀ i, μ i ≤ a) (hz0 : ∀ i, μ i = a → c i = 0)
    (h1 : 1 < ∑ i, (c i) ^ 2 / (a - μ i) ^ 2) :
    ∃ lam, a < lam ∧ (∑ i, (c i) ^ 2 / (lam - μ i) ^ 2) = 1 := by
  set g : ℝ → ℝ := fun lam => ∑ i, (c i) ^ 2 / (lam - μ i) ^ 2 with hg
  set K : ℝ := ∑ i, (c i) ^ 2 with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun i _ => sq_nonneg (c i)
  set b : ℝ := a + Real.sqrt K + 1 with hb
  have hsq0 : 0 ≤ Real.sqrt K := Real.sqrt_nonneg K
  have hab : a < b := by rw [hb]; linarith
  -- far out, `g` is below one
  have hgb : g b < 1 := by
    have hterm : ∀ i ∈ Finset.univ, (c i) ^ 2 / (b - μ i) ^ 2 ≤ (c i) ^ 2 / (b - a) ^ 2 := by
      intro i _
      have h1' : (0:ℝ) < b - a := by linarith
      have h2' : b - a ≤ b - μ i := by linarith [hμ i]
      have h3' : (0:ℝ) < b - μ i := by linarith
      gcongr
    have hsum : g b ≤ K / (b - a) ^ 2 := by
      rw [hg, hK, Finset.sum_div]
      exact Finset.sum_le_sum hterm
    have hba : b - a = Real.sqrt K + 1 := by rw [hb]; ring
    have hKle : K ≤ (Real.sqrt K) ^ 2 := by
      rw [Real.sq_sqrt hK0]
    have hden : K < (b - a) ^ 2 := by
      rw [hba]
      nlinarith [hsq0, hKle]
    have hden0 : (0:ℝ) < (b - a) ^ 2 := by positivity
    have : K / (b - a) ^ 2 < 1 := by
      rw [div_lt_one hden0]
      exact hden
    linarith
  -- and at `a` it is above one, so the intermediate value theorem applies
  have hcont : ContinuousOn g (Icc a b) :=
    (secular_continuousOn c μ hμ hz0).mono (fun x hx => mem_Ici.mpr (mem_Icc.mp hx).1)
  have hmem : (1:ℝ) ∈ Icc (g b) (g a) := ⟨le_of_lt hgb, le_of_lt h1⟩
  obtain ⟨lam, hlammem, hlam⟩ := intermediate_value_Icc' (le_of_lt hab) hcont hmem
  refine ⟨lam, ?_, hlam⟩
  rcases eq_or_lt_of_le (mem_Icc.mp hlammem).1 with heq | hlt
  · exfalso
    rw [← heq] at hlam
    linarith [hlam, h1]
  · exact hlt

/-! ### The hard case, built in eigencoordinates

`Conquad.exists_unit_stationary` takes the bound `‖(D-aI)⁺d‖ ≤ 1` as a
hypothesis, phrased with the pseudoinverse.  Here the same vector is built
directly: the stationary set at `a` is `{y : (μᵢ-a)yᵢ = -cᵢ}`, whose coordinates
at the top eigenvalue are FREE, and one of them absorbs whatever is needed to
reach unit norm.
-/

/-- **The hard case.**  If `c` vanishes at the top of the spectrum and the
secular function is at most one there, a unit-norm stationary point exists at
`λ = a`. -/
theorem exists_unit_stationary_at_top {D : Matrix n n ℝ} (hD : D.IsHermitian) (d : n → ℝ)
    {a : ℝ} (ha : ∀ i, hD.eigenvalues i ≤ a) {j : n} (hj : hD.eigenvalues j = a)
    (hz0 : ∀ i, hD.eigenvalues i = a →
      ((hD.eigenvectorUnitary : Matrix n n ℝ)ᵀ *ᵥ d) i = 0)
    (hle : ∑ i, (((hD.eigenvectorUnitary : Matrix n n ℝ)ᵀ *ᵥ d) i) ^ 2
              / (a - hD.eigenvalues i) ^ 2 ≤ 1) :
    ∃ w : n → ℝ, (D - a • (1 : Matrix n n ℝ)) *ᵥ w + d = 0 ∧ w ⬝ᵥ w = 1 := by
  set U : Matrix n n ℝ := (hD.eigenvectorUnitary : Matrix n n ℝ) with hU
  set μ : n → ℝ := hD.eigenvalues with hmu
  have hUt : star U = Uᵀ := by
    simp [hU, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hsu : star U * U = 1 := Unitary.coe_star_mul_self _
  have hus : U * star U = 1 := Unitary.coe_mul_star_self _
  have hspec : D = U * diagonal μ * star U := by
    conv_lhs => rw [hD.spectral_theorem]
    simp [hU, hmu, Unitary.conjStarAlgAut_apply]
  set c : n → ℝ := Uᵀ *ᵥ d with hc
  have hUc : U *ᵥ c = d := by
    rw [hc, Matrix.mulVec_mulVec, ← hUt, hus, Matrix.one_mulVec]
  have hkey : ∀ y : n → ℝ, (D - a • (1 : Matrix n n ℝ)) *ᵥ (U *ᵥ y)
      = U *ᵥ (fun i => (μ i - a) * y i) := by
    intro y
    have hDw : D *ᵥ (U *ᵥ y) = U *ᵥ (fun i => μ i * y i) := by
      rw [hspec, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hsu,
        Matrix.mul_one, ← Matrix.mulVec_mulVec]
      congr 1
      funext i
      exact Matrix.mulVec_diagonal μ y i
    have hlw : (a • (1 : Matrix n n ℝ)) *ᵥ (U *ᵥ y) = U *ᵥ (fun i => a * y i) := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_smul]
      congr 1
    rw [Matrix.sub_mulVec, hDw, hlw, ← Matrix.mulVec_sub]
    congr 1
    funext i
    simp only [Pi.sub_apply]
    ring
  set S : ℝ := ∑ i, (c i) ^ 2 / (a - μ i) ^ 2 with hS
  set t : ℝ := Real.sqrt (1 - S) with ht
  have ht2 : t ^ 2 = 1 - S := Real.sq_sqrt (by linarith)
  set y : n → ℝ := fun i => c i / (a - μ i) + (if i = j then t else 0) with hy
  have hcj : c j = 0 := hz0 j hj
  refine ⟨U *ᵥ y, ?_, ?_⟩
  · -- stationarity
    rw [hkey, ← hUc, ← Matrix.mulVec_add]
    have hzz : (fun i => (μ i - a) * y i) + c = 0 := by
      funext i
      simp only [Pi.add_apply, Pi.zero_apply, hy]
      rcases eq_or_lt_of_le (ha i) with heq | hlt
      · rw [hz0 i heq, heq]
        simp
      · have hne : a - μ i ≠ 0 := by linarith
        have hij : i ≠ j := by
          intro h
          rw [h, hj] at hlt
          exact absurd rfl (ne_of_lt hlt)
        rw [if_neg hij, add_zero]
        field_simp
        ring
    rw [hzz, Matrix.mulVec_zero]
  · -- unit norm
    have horth : (U *ᵥ y) ⬝ᵥ (U *ᵥ y) = y ⬝ᵥ y := by
      rw [← dot_transpose' U y (U *ᵥ y), Matrix.mulVec_mulVec, ← hUt, hsu, Matrix.one_mulVec]
    rw [horth, dotProduct]
    have hexp : ∀ i, y i * y i
        = (c i) ^ 2 / (a - μ i) ^ 2 + (if i = j then t ^ 2 else 0) := by
      intro i
      by_cases hij : i = j
      · subst hij
        rw [hy]
        simp only [hcj]
        rw [hj]
        simp
        ring
      · rw [hy]
        simp only [if_neg hij, add_zero]
        rw [div_mul_div_comm, ← pow_two, ← pow_two]
    calc ∑ i, y i * y i
        = ∑ i, ((c i) ^ 2 / (a - μ i) ^ 2 + (if i = j then t ^ 2 else 0)) :=
          Finset.sum_congr rfl fun i _ => hexp i
      _ = S + t ^ 2 := by
          rw [Finset.sum_add_distrib, ← hS, Finset.sum_ite_eq' Finset.univ j (fun _ => t ^ 2)]
          simp
      _ = 1 := by rw [ht2]; ring

/-! ### Existence of the multiplier, unconditionally -/

/-- **Prop 15 part 2, existence, for every `d`.**  A multiplier at or above the
spectrum and a unit-norm `w*` always exist, so `conquad_saddle` always applies
and `max_{w ∈ W} V` is always attained with a Lagrangian saddle point behind it.

This is what the reduction chain of prop:conminmaxalt needs at each fixed `u`,
with `D = M₂₂` and `d = M₁₂'u + d₂`. -/
theorem conquad_saddle_exists [Nonempty n] {D : Matrix n n ℝ} (hD : D.IsHermitian)
    (d : n → ℝ) :
    ∃ lam ws, (∀ i, hD.eigenvalues i ≤ lam)
      ∧ (D - lam • (1 : Matrix n n ℝ)) *ᵥ ws + d = 0
      ∧ ws ⬝ᵥ ws = 1
      ∧ IsSaddle (Lcon D d) univ univ lam ws := by
  classical
  obtain ⟨j, hjmax⟩ := exists_max_eigenvalue hD
  have hDsym : Dᵀ = D := Matrix.isHermitian_iff_isSymm.mp hD
  set U : Matrix n n ℝ := (hD.eigenvectorUnitary : Matrix n n ℝ) with hU
  set μ : n → ℝ := hD.eigenvalues with hmu
  set c : n → ℝ := Uᵀ *ᵥ d with hc
  set a : ℝ := μ j with ha
  have hμa : ∀ i, μ i ≤ a := hjmax
  by_cases hnh : ∃ k, μ k = a ∧ c k ≠ 0
  · -- the transformed data does not vanish at the top: a root above the spectrum
    obtain ⟨k, hk, hck⟩ := hnh
    obtain ⟨lam, hlam, hsec⟩ := secular_root c μ a hμa hk hck
    have hlt : ∀ i, μ i < lam := fun i => lt_of_le_of_lt (hμa i) hlam
    obtain ⟨w, hstat, hnorm, -⟩ := exists_stationary_of_gt_eigenvalues hD d lam hlt
    have hn1 : w ⬝ᵥ w = 1 := by rw [hnorm]; exact hsec
    exact ⟨lam, w, fun i => (hlt i).le, hstat, hn1,
      conquad_saddle D d hDsym lam
        (shift_nonpos_of_ge_eigenvalues hD lam fun i => (hlt i).le) w hstat hn1⟩
  · push Not at hnh
    by_cases hgt : 1 < ∑ i, (c i) ^ 2 / (a - μ i) ^ 2
    · -- it vanishes, but the secular function is still above one: a root above
      obtain ⟨lam, hlam, hsec⟩ := secular_root_of_gt_one c μ hμa hnh hgt
      have hlt : ∀ i, μ i < lam := fun i => lt_of_le_of_lt (hμa i) hlam
      obtain ⟨w, hstat, hnorm, -⟩ := exists_stationary_of_gt_eigenvalues hD d lam hlt
      have hn1 : w ⬝ᵥ w = 1 := by rw [hnorm]; exact hsec
      exact ⟨lam, w, fun i => (hlt i).le, hstat, hn1,
        conquad_saddle D d hDsym lam
          (shift_nonpos_of_ge_eigenvalues hD lam fun i => (hlt i).le) w hstat hn1⟩
    · -- the hard case: the optimum sits at the top of the spectrum
      push Not at hgt
      obtain ⟨w, hstat, hn1⟩ := exists_unit_stationary_at_top hD d hμa rfl hnh hgt
      exact ⟨a, w, hμa, hstat, hn1,
        conquad_saddle D d hDsym a (shift_nonpos_of_ge_eigenvalues hD a hμa) w hstat hn1⟩

end Optimization
