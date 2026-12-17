import Mathlib
import RawLeans.Matrix.Pseudoinverse
import RawLeans.Optimization.QuadraticMin
set_option linter.style.header false

namespace Optimization

/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/

/-
Propositions 1, 3 and 4 of rawlings_mannini_kuntz_2024: the background results
of the linear algebra and optimization sections.

These are elementary and the note proves them, so they are checked here.  What
the note does NOT prove it does not claim: the first-order characterization of
convexity displayed before prop:zeroderiv is asserted as standard, and
th:minimax is cited rather than proved.  Accordingly `convexOn_iff_lowerbound`
below is proved rather than assumed, so prop:zeroderiv rests on nothing outside
this development.
-/

open Matrix Set

/-! ### Proposition 1, part 1 -/

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- **Prop 1 part 1.**  `Ax = b` has a solution if and only if `b ∈ R(A)`.
The note's `R(A)` is the range of the linear map `x ↦ Ax`, so this is that
identification. -/
theorem linalg_exists_iff (A : Matrix m n ℝ) (b : m → ℝ) :
    (∃ x, A *ᵥ x = b) ↔ b ∈ LinearMap.range A.mulVecLin := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, hx⟩

/-! ### Proposition 4: convexity of a quadratic

The identity behind it: for `a + b = 1` and symmetric `D`,

    V(au + bv) = aV(u) + bV(v) - ½ab (u-v)'D(u-v)

so convexity is exactly `(u-v)'D(u-v) ≥ 0` for all `u, v`.
-/

/-- The exact defect in the convexity inequality for a quadratic. -/
lemma Vq_convex_defect {D : Matrix n n ℝ} (hD : Dᵀ = D) (d : n → ℝ) (c : ℝ)
    (u v : n → ℝ) {a b : ℝ} (hab : a + b = 1) :
    (Vq D d (a • u + b • v) + c)
      = a * (Vq D d u + c) + b * (Vq D d v + c)
        - (1/2) * (a * b * ((u - v) ⬝ᵥ D *ᵥ (u - v))) := by
  have hsym : u ⬝ᵥ D *ᵥ v = v ⬝ᵥ D *ᵥ u := (isHermitian_of_transpose hD).dotProduct_mulVec_comm u v
  simp only [Vq, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub,
    dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  have hb : b = 1 - a := by linarith
  subst hb
  nlinarith [hsym]

/-- **Proposition 4.**  A quadratic is convex exactly when its matrix is
positive semidefinite.  (`D` is symmetric throughout the note, and `M ≥ 0` is
defined there to include symmetry.) -/
theorem convexOn_quadratic_iff {D : Matrix n n ℝ} (hD : Dᵀ = D) (d : n → ℝ) (c : ℝ) :
    ConvexOn ℝ univ (fun u => Vq D d u + c) ↔ ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ D *ᵥ x := by
  constructor
  · intro hconv x
    -- take `u = x`, `v = 0`, `a = b = ½`; the defect is `-⅛ x'Dx`
    have h := hconv.2 (mem_univ x) (mem_univ (0 : n → ℝ))
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    have hid := Vq_convex_defect hD d c x 0 (a := 1/2) (b := 1/2) (by norm_num)
    simp only [sub_zero] at hid
    simp only [smul_eq_mul] at h hid
    rw [hid] at h
    nlinarith [h]
  · intro hpsd
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab => ?_⟩
    have hid := Vq_convex_defect hD d c u v hab
    have hq : 0 ≤ (u - v) ⬝ᵥ D *ᵥ (u - v) := hpsd _
    simp only [smul_eq_mul]
    rw [hid]
    nlinarith [mul_nonneg ha hb, hq]

/-! ### Proposition 3: a convex differentiable function is minimized where its
derivative vanishes

The note's proof of sufficiency appeals to the first-order characterization of
convexity, which it states without proof.  That direction is proved here
instead, by the limit the note uses for necessity, run the other way.
-/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The first-order lower bound**, the note's display before prop:zeroderiv,
in the direction prop:zeroderiv needs. -/
theorem convexOn_lowerbound {V : E → ℝ} (hconv : ConvexOn ℝ univ V)
    {u : E} {V' : E →L[ℝ] ℝ} (hV : HasFDerivAt V V' u) (v : E) :
    V u + V' (v - u) ≤ V v := by
  -- along the segment, convexity bounds the difference quotient
  have hslope : ∀ t : ℝ, 0 < t → t ≤ 1 →
      (V (u + t • (v - u)) - V u) / t ≤ V v - V u := by
    intro t ht ht1
    have hcomb : u + t • (v - u) = (1 - t) • u + t • v := by
      rw [smul_sub]
      module
    have h := hconv.2 (mem_univ u) (mem_univ v) (by linarith : (0:ℝ) ≤ 1 - t) ht.le
      (by ring)
    rw [← hcomb] at h
    simp only [smul_eq_mul] at h
    rw [div_le_iff₀ ht]
    nlinarith [h]
  -- and the quotient tends to the derivative
  have hd : HasDerivAt (fun t : ℝ => V (u + t • (v - u))) (V' (v - u)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t • (v - u)) (v - u) 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).smul_const (v - u)
    have hline : HasDerivAt (fun t : ℝ => u + t • (v - u)) (v - u) 0 := by
      simpa using h1.const_add u
    have hVat : HasFDerivAt V V' ((fun t : ℝ => u + t • (v - u)) 0) := by simpa using hV
    have hcomp := hVat.comp_hasDerivAt 0 hline
    exact hcomp
  have hts : Filter.Tendsto (slope (fun t : ℝ => V (u + t • (v - u))) 0)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (V' (v - u))) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono _ (fun x hx => ne_of_gt hx))
  have hev : ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0),
      slope (fun t : ℝ => V (u + t • (v - u))) 0 t ≤ V v - V u := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with t ht
    rw [slope_def_field]
    simp only [zero_smul, add_zero, sub_zero]
    exact hslope t ht.1 ht.2.le
  have hle := le_of_tendsto hts hev
  linarith

/-- **Proposition 3.**  A convex differentiable function attains its minimum at
`u` exactly when its derivative vanishes there. -/
theorem zeroderiv {V : E → ℝ} (hconv : ConvexOn ℝ univ V) (hdiff : Differentiable ℝ V)
    (u : E) : (∀ v, V u ≤ V v) ↔ fderiv ℝ V u = 0 := by
  constructor
  · intro hmin
    have hloc : IsLocalMin V u := Filter.Eventually.of_forall hmin
    exact hloc.fderiv_eq_zero
  · intro hzero v
    have h := convexOn_lowerbound hconv (hdiff u).hasFDerivAt v
    rw [hzero] at h
    simpa using h

end Optimization
