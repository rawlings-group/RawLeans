import Mathlib
import RawLeans.Matrix.Pseudoinverse
set_option linter.style.header false

namespace Optimization

/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/

/-
Proposition 20.a (`prop:conminmaxalt`): the existence argument for the outer
problems (eq:lamr) and (eq:lamf), which the v3 change list records as new in
that version -- "the second version asserted without proof".

The two cases of the note's argument are exactly the two lemmas below.  They are
stated for an abstract `L : ℝ → ℝ` with continuity, coercivity and the left end
point blow up as hypotheses.  Until 2026-08-30 nothing discharged those
hypotheses for the actual `L(λ) = -½d̃'M̃₁₁⁺(λ)d̃ + λ/2`, so these lemmas were
applied to nothing and the existence of `λ⁰` was not established; `Bridge`
now supplies the identification and applies them (`exists_min_Lred`,
`exists_min_Lred_Ioi`).
-/

open Set

/-- **Case (i).**  `d ∈ R(M(‖M₂₂‖))`, so `L` is finite and continuous on the
closed half line and coercive: the minimum is attained. -/
theorem exists_min_Ici {a : ℝ} {L : ℝ → ℝ}
    (hcont : ContinuousOn L (Ici a))
    (hcoer : ∃ R, a ≤ R ∧ ∀ x, R ≤ x → L a ≤ L x) :
    ∃ x0 ∈ Ici a, ∀ x ∈ Ici a, L x0 ≤ L x := by
  obtain ⟨R, haR, hR⟩ := hcoer
  have hcpt : IsCompact (Icc a R) := isCompact_Icc
  have hne : (Icc a R).Nonempty := ⟨a, le_refl a, haR⟩
  have hc : ContinuousOn L (Icc a R) := hcont.mono Icc_subset_Ici_self
  obtain ⟨x0, hx0mem, hx0⟩ := hcpt.exists_isMinOn hne hc
  rw [isMinOn_iff] at hx0
  refine ⟨x0, hx0mem.1, fun x hx => ?_⟩
  by_cases h : x ≤ R
  · exact hx0 x ⟨hx, h⟩
  · push_neg at h
    have h1 : L a ≤ L x := hR x h.le
    have h2 : L x0 ≤ L a := hx0 a ⟨le_refl a, haR⟩
    linarith

/-- **Case (ii).**  `d ∉ R(M(‖M₂₂‖))`, so `L` blows up at the left end point as
well as at infinity: the minimum is attained in the interior. -/
theorem exists_min_Ioi {a b : ℝ} {L : ℝ → ℝ} (hb : a < b)
    (hcont : ContinuousOn L (Ioi a))
    (hleft : ∃ c, a < c ∧ c ≤ b ∧ ∀ x, a < x → x < c → L b ≤ L x)
    (hright : ∃ R, b ≤ R ∧ ∀ x, R ≤ x → L b ≤ L x) :
    ∃ x0 ∈ Ioi a, (∀ x ∈ Ioi a, L x0 ≤ L x) := by
  obtain ⟨c, hac, hcb, hL⟩ := hleft
  obtain ⟨R, hbR, hR⟩ := hright
  have hcR : c ≤ R := le_trans hcb hbR
  have hcpt : IsCompact (Icc c R) := isCompact_Icc
  have hne : (Icc c R).Nonempty := ⟨c, le_refl c, hcR⟩
  have hsub : Icc c R ⊆ Ioi a := fun y hy => lt_of_lt_of_le hac hy.1
  obtain ⟨x0, hx0mem, hx0⟩ := hcpt.exists_isMinOn hne (hcont.mono hsub)
  rw [isMinOn_iff] at hx0
  have hbmem : b ∈ Icc c R := ⟨hcb, hbR⟩
  have hx0b : L x0 ≤ L b := hx0 b hbmem
  refine ⟨x0, hsub hx0mem, fun x hx => ?_⟩
  by_cases h1 : x < c
  · exact le_trans hx0b (hL x hx h1)
  · push_neg at h1
    by_cases h2 : x ≤ R
    · exact hx0 x ⟨h1, h2⟩
    · push_neg at h2
      exact le_trans hx0b (hR x h2.le)

/-- **The endpoint test.**  The note argues that, `L` being convex on the
interval, the minimum sits at the left end point exactly when
`(d/dλ)L ≥ 0` there.  Stripped of the derivative, the content is that convexity
upgrades a statement holding just to the right of `a` into a global one. -/
theorem min_at_endpoint_of_local {a : ℝ} {L : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Ici a) L)
    (hloc : ∃ δ > 0, ∀ x, a < x → x < a + δ → L a ≤ L x) :
    ∀ x ∈ Ici a, L a ≤ L x := by
  obtain ⟨δ, hδ, hL⟩ := hloc
  intro x hx
  have hax' : a ≤ x := Set.mem_Ici.mp hx
  rcases eq_or_lt_of_le hax' with h | hax
  · rw [← h]
  · have hxa : 0 < x - a := by linarith
    set t : ℝ := min (1/2) (δ / (2 * (x - a))) with ht
    have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
    have ht1 : t ≤ 1/2 := min_le_left _ _
    have htd : t ≤ δ / (2 * (x - a)) := min_le_right _ _
    have hy : L ((1 - t) * a + t * x) ≤ (1 - t) * L a + t * L x := by
      have hamem : a ∈ Ici a := Set.mem_Ici.mpr (le_refl a)
      have hc := hconv.2 hamem hx (by linarith : (0:ℝ) ≤ 1 - t) ht0.le (by ring)
      simpa only [smul_eq_mul] using hc
    have hylt : (1 - t) * a + t * x < a + δ := by
      have : t * (x - a) ≤ δ / 2 := by
        rw [ht] at htd ⊢
        calc min (1/2) (δ / (2 * (x - a))) * (x - a)
            ≤ (δ / (2 * (x - a))) * (x - a) := by
              apply mul_le_mul_of_nonneg_right (min_le_right _ _) hxa.le
          _ = δ / 2 := by field_simp
      nlinarith
    have hygt : a < (1 - t) * a + t * x := by nlinarith
    have := hL _ hygt hylt
    nlinarith [hy, this]

end Optimization
