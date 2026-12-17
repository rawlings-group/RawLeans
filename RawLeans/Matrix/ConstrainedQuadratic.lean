/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/
import RawLeans.Matrix.QuadFormBounds
import RawLeans.Matrix.Pseudoinverse
import RawLeans.Matrix.Loewner
import Mathlib.Algebra.QuadraticDiscriminant
/-!
# Constrained PSD quadratic minimization

The objective `‖ξ - a‖²_{Σ†} + ‖ξ‖²_W` (both weights merely positive
**semi**definite) attains its minimum over the affine feasible
set `ξ ∈ a + range Σ`, by solvability of the stationarity system for
bounded-below quadratics (`Matrix.PosSemidef.exists_mulVec_eq`) and an
exact completion-of-squares gap.

## Equality-constrained quadratics: the KKT system

For a symmetric `H`, a constraint matrix `Z : Matrix ι κ ℝ` and right sides `c`,
`d`, consider `q(x) = ½ x'Hx − c'x` on the affine set `{x | Zᵀx = d}`:

* `Matrix.exists_mulVec_eq_of_forall_transpose_mulVec_eq_zero`: a vector
  orthogonal to `ker Zᵀ` lies in the range of `Z`;
* `Matrix.IsHermitian.exists_multiplier_of_isMinOn`: a constrained minimizer
  has a Lagrange multiplier, `Hx + Zμ = c`;
* `Matrix.IsHermitian.quadratic_sub_eq_of_multiplier`: at a KKT point the gap
  to any feasible `y` is exactly `½ (y − x)'H(y − x)`, so
  `Matrix.IsHermitian.isMinOn_of_multiplier` makes every KKT point a minimizer
  when `H` is nonnegative on `ker Zᵀ`; `Matrix.IsHermitian.isMinOn_iff_exists_multiplier`
  combines the two;
* `Matrix.IsHermitian.eq_of_multiplier`, `Matrix.multiplier_eq_of_injective`:
  uniqueness of the KKT solution when `H` is positive on `ker Zᵀ` (and of the
  multiplier when `Z` is injective);
* `Matrix.IsHermitian.isUnit_fromBlocks_kkt`: the saddle matrix
  `[[H, Z], [Zᵀ, 0]]` is then invertible, and
  `Matrix.IsHermitian.existsUnique_isMinOn` gives the unique minimizer.
-/

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Constrained PSD quadratic minimization**: the objective
`‖ξ-a‖²_{Σ†} + ‖ξ‖²_W` attains its minimum over `ξ ∈ a + range Σ`. -/
theorem exists_min_quadForm_over_range
    {Sm W : Matrix ι ι ℝ}
    (hS : Sm.PosSemidef) (hW : W.PosSemidef) (a : ι → ℝ) :
    ∃ ξ : ι → ℝ, (∃ z, ξ - a = Sm *ᵥ z) ∧
      ∀ ξ' : ι → ℝ, (∃ z, ξ' - a = Sm *ᵥ z) →
        quadForm (symmPinv hS.1) (ξ - a) + quadForm W ξ
          ≤ quadForm (symmPinv hS.1) (ξ' - a) + quadForm W ξ' := by
  classical
  have hSt : Smᵀ = Sm := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact hS.1
  have hWt : Wᵀ = W := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact hW.1
  set L := Sm + Smᵀ * W * Sm with hL
  set sv : ι → ℝ := Smᵀ *ᵥ (W *ᵥ a) with hsv
  have hLpsd : L.PosSemidef := by
    refine hS.add ?_
    have h := hW.mul_mul_conjTranspose_same Smᵀ
    rwa [show (Smᵀ)ᴴ = Sm from by
      rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose]] at h
  have hLt : Lᵀ = L := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact hLpsd.1
  -- the objective along the parameterization `ξ = a + Σ v`
  have hψ : ∀ v, quadForm (symmPinv hS.1) ((a + Sm *ᵥ v) - a)
        + quadForm W (a + Sm *ᵥ v)
      = quadForm L v + 2 * (sv ⬝ᵥ v) + quadForm W a := by
    intro v
    rw [add_sub_cancel_left, quadForm_symmPinv_image hS.1,
      IsHermitian.quadForm_add hW.1, quadForm_mulVec]
    have hcross : a ⬝ᵥ (W *ᵥ (Sm *ᵥ v)) = sv ⬝ᵥ v := by
      rw [Matrix.mulVec_mulVec, dotProduct_mulVec_eq, Matrix.transpose_mul,
        hsv, ← Matrix.mulVec_mulVec, hWt]
    rw [hcross, hL, quadForm_add_left]
    ring
  -- bounded below ⟹ the stationarity system is solvable
  have hbdd : ∀ v, 2 * ((-sv) ⬝ᵥ v) ≤ quadForm L v + quadForm W a := by
    intro v
    have h1 : 0 ≤ quadForm (symmPinv hS.1) ((a + Sm *ᵥ v) - a)
        + quadForm W (a + Sm *ᵥ v) :=
      add_nonneg (hS.symmPinv.quadForm_nonneg _) (hW.quadForm_nonneg _)
    rw [hψ v] at h1
    have h2 : (-sv) ⬝ᵥ v = -(sv ⬝ᵥ v) := by simp
    rw [h2]
    linarith
  obtain ⟨v, hv⟩ := hLpsd.exists_mulVec_eq hbdd
  refine ⟨a + Sm *ᵥ v, ⟨v, by rw [add_sub_cancel_left]⟩, ?_⟩
  rintro ξ' ⟨z, hz⟩
  -- the competitor is `a + Σ z`; compare through the parameterization
  have hξ' : ξ' = a + Sm *ᵥ z := by
    have h := hz
    linear_combination (norm := abel) h
  rw [hξ', hψ v, hψ z]
  -- completion of squares: the gap is exactly `quadForm L (z - v) ≥ 0`
  have hgap : quadForm L z + 2 * (sv ⬝ᵥ z)
      = quadForm L v + 2 * (sv ⬝ᵥ v) + quadForm L (z - v) := by
    have hdecomp : z = v + (z - v) := by abel
    conv_lhs => rw [hdecomp]
    rw [IsHermitian.quadForm_add hLpsd.1, dotProduct_add]
    have hcross : v ⬝ᵥ (L *ᵥ (z - v)) = -(sv ⬝ᵥ (z - v)) := by
      rw [dotProduct_mulVec_eq, hLt, hv]
      simp [dotProduct]
    rw [hcross, dotProduct_sub]
    ring
  have hnn : 0 ≤ quadForm L (z - v) := hLpsd.quadForm_nonneg _
  linarith

end Matrix

namespace Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Range as kernel annihilator** for a rectangular matrix: a vector
orthogonal to the kernel of `Zᵀ` lies in the range of `Z`. -/
theorem exists_mulVec_eq_of_forall_transpose_mulVec_eq_zero
    (Z : Matrix ι κ ℝ) {w : ι → ℝ} (hw : ∀ v, Zᵀ *ᵥ v = 0 → v ⬝ᵥ w = 0) :
    ∃ μ, w = Z *ᵥ μ := by
  classical
  have hZZt : (Z * Zᵀ).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul,
      transpose_transpose]
  -- `ker (Z Zᵀ) = ker Zᵀ`, since `u'(Z Zᵀ)u = ‖Zᵀu‖²`
  have hker : ∀ u, (Z * Zᵀ) *ᵥ u = 0 → Zᵀ *ᵥ u = 0 := by
    intro u hu
    have hsq : (Zᵀ *ᵥ u) ⬝ᵥ (Zᵀ *ᵥ u) = 0 := by
      rw [mulVec_dotProduct_eq, transpose_transpose, mulVec_mulVec, hu, dotProduct_zero]
    exact dotProduct_self_eq_zero.mp hsq
  obtain ⟨z, hz⟩ := (hZZt.mem_range_iff_forall_ker w).mpr fun u hu => hw u (hker u hu)
  exact ⟨Zᵀ *ᵥ z, by rw [hz, mulVec_mulVec]⟩

variable {H : Matrix ι ι ℝ} {Z : Matrix ι κ ℝ} {c : ι → ℝ} {d : κ → ℝ}

/-- Expansion of `q(x) = ½ x'Hx − c'x` along a direction:
`q(x + v) = q(x) + (Hx − c)'v + ½ v'Hv` for symmetric `H`. -/
lemma IsHermitian.quadratic_add (hH : H.IsHermitian) (c x v : ι → ℝ) :
    quadForm H (x + v) / 2 - c ⬝ᵥ (x + v)
      = quadForm H x / 2 - c ⬝ᵥ x + (H *ᵥ x - c) ⬝ᵥ v + quadForm H v / 2 := by
  rw [hH.quadForm_add, hH.dotProduct_mulVec_comm x v, sub_dotProduct, dotProduct_add,
    dotProduct_comm c v, dotProduct_comm (H *ᵥ x) v]
  ring

/-- **Existence of a multiplier.** A minimizer of `½ x'Hx − c'x` over
`{x | Zᵀx = d}` satisfies `Hx + Zμ = c` for some `μ`: along every direction
`v ∈ ker Zᵀ` the line `t ↦ q(x + tv)` is minimized at `t = 0`, so the
gradient `Hx − c` is orthogonal to `ker Zᵀ`, i.e. lies in the range of `Z`. -/
theorem IsHermitian.exists_multiplier_of_isMinOn (hH : H.IsHermitian)
    {x : ι → ℝ} (hx : Zᵀ *ᵥ x = d)
    (hmin : IsMinOn (fun y => quadForm H y / 2 - c ⬝ᵥ y) {y | Zᵀ *ᵥ y = d} x) :
    ∃ μ, H *ᵥ x + Z *ᵥ μ = c := by
  -- the gradient `c − Hx` annihilates `ker Zᵀ`
  have horth : ∀ v, Zᵀ *ᵥ v = 0 → v ⬝ᵥ (c - H *ᵥ x) = 0 := by
    intro v hv
    have hline : ∀ t : ℝ,
        0 ≤ quadForm H v / 2 * (t * t) + ((H *ᵥ x - c) ⬝ᵥ v) * t + 0 := by
      intro t
      have hfeas : x + t • v ∈ {y | Zᵀ *ᵥ y = d} := by
        simp [mulVec_add, mulVec_smul, hx, hv]
      have hle : quadForm H x / 2 - c ⬝ᵥ x
          ≤ quadForm H (x + t • v) / 2 - c ⬝ᵥ (x + t • v) := hmin hfeas
      rw [hH.quadratic_add, quadForm_smul_right, dotProduct_smul, smul_eq_mul] at hle
      nlinarith
    have hdisc := discrim_le_zero hline
    rw [discrim, mul_zero, sub_zero] at hdisc
    have hgrad : (H *ᵥ x - c) ⬝ᵥ v = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
      (le_antisymm hdisc (sq_nonneg _))
    rw [dotProduct_comm, ← neg_sub, neg_dotProduct, hgrad, neg_zero]
  classical
  obtain ⟨μ, hμ⟩ := exists_mulVec_eq_of_forall_transpose_mulVec_eq_zero Z horth
  exact ⟨μ, by rw [← hμ]; abel⟩

/-- **The exact gap at a KKT point.** If `Hx + Zμ = c` and `Zᵀx = d`, then
every feasible `y` satisfies `q(y) − q(x) = ½ (y − x)'H(y − x)`. -/
theorem IsHermitian.quadratic_sub_eq_of_multiplier (hH : H.IsHermitian) {x : ι → ℝ}
    {μ : κ → ℝ} (hkkt : H *ᵥ x + Z *ᵥ μ = c) (hx : Zᵀ *ᵥ x = d) {y : ι → ℝ}
    (hy : Zᵀ *ᵥ y = d) :
    (quadForm H y / 2 - c ⬝ᵥ y) - (quadForm H x / 2 - c ⬝ᵥ x) = quadForm H (y - x) / 2 := by
  have hdir : Zᵀ *ᵥ (y - x) = 0 := by rw [mulVec_sub, hy, hx, sub_self]
  -- the gradient `Hx − c = −Zμ` is orthogonal to the feasible direction
  have hgrad : (H *ᵥ x - c) ⬝ᵥ (y - x) = 0 := by
    rw [show H *ᵥ x - c = -(Z *ᵥ μ) by rw [← hkkt]; abel, neg_dotProduct,
      mulVec_dotProduct_eq, hdir, dotProduct_zero, neg_zero]
  have hexp := hH.quadratic_add c x (y - x)
  rw [add_sub_cancel, hgrad] at hexp
  linarith

/-- **KKT points are minimizers** when `H` is nonnegative on `ker Zᵀ`. -/
theorem IsHermitian.isMinOn_of_multiplier (hH : H.IsHermitian)
    (hHker : ∀ v, Zᵀ *ᵥ v = 0 → 0 ≤ quadForm H v) {x : ι → ℝ} {μ : κ → ℝ}
    (hkkt : H *ᵥ x + Z *ᵥ μ = c) (hx : Zᵀ *ᵥ x = d) :
    IsMinOn (fun y => quadForm H y / 2 - c ⬝ᵥ y) {y | Zᵀ *ᵥ y = d} x := by
  intro y hy
  have hgap := hH.quadratic_sub_eq_of_multiplier hkkt hx hy
  have hnonneg := hHker (y - x) (by rw [mulVec_sub, hy, hx, sub_self])
  change quadForm H x / 2 - c ⬝ᵥ x ≤ quadForm H y / 2 - c ⬝ᵥ y
  linarith

/-- **The KKT characterization.** For symmetric `H` nonnegative on `ker Zᵀ`,
`x` minimizes `½ x'Hx − c'x` over `{x | Zᵀx = d}` if and only if it solves
the KKT system `Hx + Zμ = c`, `Zᵀx = d` for some multiplier `μ`. -/
theorem IsHermitian.isMinOn_iff_exists_multiplier (hH : H.IsHermitian)
    (hHker : ∀ v, Zᵀ *ᵥ v = 0 → 0 ≤ quadForm H v) (x : ι → ℝ) :
    (Zᵀ *ᵥ x = d ∧ IsMinOn (fun y => quadForm H y / 2 - c ⬝ᵥ y) {y | Zᵀ *ᵥ y = d} x) ↔
      (Zᵀ *ᵥ x = d ∧ ∃ μ, H *ᵥ x + Z *ᵥ μ = c) := by
  constructor
  · rintro ⟨hx, hmin⟩
    exact ⟨hx, hH.exists_multiplier_of_isMinOn hx hmin⟩
  · rintro ⟨hx, μ, hkkt⟩
    exact ⟨hx, hH.isMinOn_of_multiplier hHker hkkt hx⟩

/-- **Uniqueness of the KKT point.** If `H` is positive on `ker Zᵀ`, two
solutions of the KKT system have the same `x`: their difference `δx` lies in
`ker Zᵀ` and `Hδx = −Zδμ`, so `δx'Hδx = −(Zᵀδx)'δμ = 0`. -/
theorem IsHermitian.eq_of_multiplier (hH : H.IsHermitian)
    (hHpos : ∀ v, Zᵀ *ᵥ v = 0 → v ≠ 0 → 0 < quadForm H v) {x x' : ι → ℝ} {μ μ' : κ → ℝ}
    (hkkt : H *ᵥ x + Z *ᵥ μ = c) (hx : Zᵀ *ᵥ x = d)
    (hkkt' : H *ᵥ x' + Z *ᵥ μ' = c) (hx' : Zᵀ *ᵥ x' = d) :
    x = x' := by
  have hgap := hH.quadratic_sub_eq_of_multiplier hkkt hx hx'
  have hgap' := hH.quadratic_sub_eq_of_multiplier hkkt' hx' hx
  have hsym : quadForm H (x' - x) = quadForm H (x - x') := by
    rw [← neg_sub, quadForm_neg]
  by_contra hne
  have hpos := hHpos (x' - x) (by rw [mulVec_sub, hx', hx, sub_self])
    (sub_ne_zero.mpr (Ne.symm hne))
  linarith

/-- **Uniqueness of the multiplier** when `Z` is injective (full column
rank): two KKT solutions with the same `x` have the same `μ`. -/
theorem multiplier_eq_of_injective (hZ : Function.Injective Z.mulVec)
    {x : ι → ℝ} {μ μ' : κ → ℝ} (hkkt : H *ᵥ x + Z *ᵥ μ = c)
    (hkkt' : H *ᵥ x + Z *ᵥ μ' = c) : μ = μ' :=
  hZ (add_left_cancel (hkkt.trans hkkt'.symm))

/-- The saddle (KKT) matrix `[[H, Z], [Zᵀ, 0]]` acts blockwise:
it sends `(x, μ)` to `(Hx + Zμ, Zᵀx)`. -/
lemma fromBlocks_kkt_mulVec_sumElim (H : Matrix ι ι ℝ) (Z : Matrix ι κ ℝ)
    (x : ι → ℝ) (μ : κ → ℝ) :
    fromBlocks H Z Zᵀ 0 *ᵥ Sum.elim x μ = Sum.elim (H *ᵥ x + Z *ᵥ μ) (Zᵀ *ᵥ x) := by
  rw [fromBlocks_mulVec]
  simp [Function.comp_def]

/-- **The saddle matrix is invertible** when `H` is positive on `ker Zᵀ` and
`Z` is injective: a solution of the homogeneous KKT system vanishes by
`IsHermitian.eq_of_multiplier` and `Matrix.multiplier_eq_of_injective`. -/
theorem IsHermitian.isUnit_fromBlocks_kkt [DecidableEq ι] [DecidableEq κ]
    (hH : H.IsHermitian) (hHpos : ∀ v, Zᵀ *ᵥ v = 0 → v ≠ 0 → 0 < quadForm H v)
    (hZ : Function.Injective Z.mulVec) :
    IsUnit (Matrix.fromBlocks H Z Zᵀ 0) := by
  refine mulVec_injective_iff_isUnit.mp fun w w' hww' => ?_
  -- split both vectors into their `(x, μ)` blocks
  rw [← Sum.elim_comp_inl_inr w, ← Sum.elim_comp_inl_inr w',
    fromBlocks_kkt_mulVec_sumElim, fromBlocks_kkt_mulVec_sumElim] at hww'
  have hstat := funext fun i => by simpa using congrFun hww' (Sum.inl i)
  have hfeas := funext fun i => by simpa using congrFun hww' (Sum.inr i)
  -- both are KKT solutions for the same right side
  have hx := hH.eq_of_multiplier hHpos rfl rfl hstat.symm hfeas.symm
  rw [hx] at hstat
  have hμ := multiplier_eq_of_injective hZ rfl hstat.symm
  rw [← Sum.elim_comp_inl_inr w, ← Sum.elim_comp_inl_inr w', hx, hμ]

/-- **The unique minimizer.** If `H` is positive on `ker Zᵀ` and `Z` is
injective, then `½ x'Hx − c'x` has exactly one minimizer over `{x | Zᵀx = d}`,
for every `c` and `d`: the invertible saddle matrix solves the KKT system,
and every KKT point is the minimizer. -/
theorem IsHermitian.existsUnique_isMinOn
    (hH : H.IsHermitian) (hHpos : ∀ v, Zᵀ *ᵥ v = 0 → v ≠ 0 → 0 < quadForm H v)
    (hZ : Function.Injective Z.mulVec) (c : ι → ℝ) (d : κ → ℝ) :
    ∃! x, Zᵀ *ᵥ x = d ∧ IsMinOn (fun y => quadForm H y / 2 - c ⬝ᵥ y) {y | Zᵀ *ᵥ y = d} x := by
  have hHker : ∀ v, Zᵀ *ᵥ v = 0 → 0 ≤ quadForm H v := fun v hv => by
    by_cases hv0 : v = 0
    · rw [hv0, quadForm_zero_right]
    · exact (hHpos v hv hv0).le
  classical
  -- the KKT system is solvable
  obtain ⟨w, hw⟩ := mulVec_surjective_iff_isUnit.mpr (hH.isUnit_fromBlocks_kkt hHpos hZ)
    (Sum.elim c d)
  rw [← Sum.elim_comp_inl_inr w, fromBlocks_kkt_mulVec_sumElim] at hw
  have hstat : H *ᵥ (w ∘ Sum.inl) + Z *ᵥ (w ∘ Sum.inr) = c :=
    funext fun i => by simpa using congrFun hw (Sum.inl i)
  have hfeas : Zᵀ *ᵥ (w ∘ Sum.inl) = d := funext fun i => by simpa using congrFun hw (Sum.inr i)
  refine ⟨w ∘ Sum.inl, ⟨hfeas, hH.isMinOn_of_multiplier hHker hstat hfeas⟩, ?_⟩
  -- any minimizer is a KKT point, hence equal to this one
  rintro x ⟨hx, hmin⟩
  obtain ⟨μ, hkkt⟩ := hH.exists_multiplier_of_isMinOn hx hmin
  exact hH.eq_of_multiplier hHpos hkkt hx hstat hfeas

/-- A non-vacuous instance: `H = 1`, `Z = 1` on `Fin 1` has a unique
constrained minimizer (the constraint pins it). -/
example : ∃! x : Fin 1 → ℝ, (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ *ᵥ x = 0 ∧
    IsMinOn (fun y => quadForm (1 : Matrix (Fin 1) (Fin 1) ℝ) y / 2 - 0 ⬝ᵥ y)
      {y | (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ *ᵥ y = 0} x :=
  isHermitian_one.existsUnique_isMinOn
    (fun v _ hv => by simpa [quadForm, dotProduct_self_eq_zero] using
      (lt_of_le_of_ne (dotProduct_self_star_nonneg v) (Ne.symm (by
        simpa [dotProduct_self_eq_zero] using hv))))
    (fun a b h => by simpa using h) 0 0

end Matrix
