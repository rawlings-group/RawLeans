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
Proposition 5 (`prop:min`, "Minimum of quadratic functions") of
rawlings_mannini_kuntz_2024.  The same statement appears as Fact 20
(`fact:quadmin`) in a companion paper of the group.

The pseudoinverse is avoided: Mathlib has no Moore-Penrose inverse, and
`u^0 \in -D^+ d + N(D)` is only a name for the solution set of `Du + d = 0`,
which is what prop:linalg and prop:zeroderiv actually supply.
-/

open Matrix

variable {n : Type*} [Fintype n]
variable {D : Matrix n n ℝ} {d : n → ℝ}

/-- `V(u) = ½ u'Du + u'd`. -/
noncomputable def Vq (D : Matrix n n ℝ) (d u : n → ℝ) : ℝ :=
  (1/2) * (u ⬝ᵥ D *ᵥ u) + u ⬝ᵥ d

/-- Real symmetric matrices are Hermitian. -/
lemma isHermitian_of_transpose (hD : Dᵀ = D) : D.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr hD

/-- The exact second-order expansion about `u`.  This is the whole content of the
proof: no calculus is needed, and `D *ᵥ u + d` plays the role of `dV/du`. -/
lemma Vq_expand (hD : Dᵀ = D) (u v : n → ℝ) :
    Vq D d v = Vq D d u + (v - u) ⬝ᵥ (D *ᵥ u + d)
                + (1/2) * ((v - u) ⬝ᵥ D *ᵥ (v - u)) := by
  simp only [Vq, mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_add]
  linear_combination (1/2) * (isHermitian_of_transpose hD).dotProduct_mulVec_comm u v


/-- The objective restricted to the ray `u₀ - α • g`. -/
lemma Vq_ray (hD : Dᵀ = D) (u₀ g : n → ℝ) (α : ℝ) :
    Vq D d (u₀ - α • g) = Vq D d u₀ - α * (g ⬝ᵥ (D *ᵥ u₀ + d))
      + (1/2) * (α ^ 2 * (g ⬝ᵥ D *ᵥ g)) := by
  rw [Vq_expand (d := d) hD u₀ (u₀ - α • g)]
  have h1 : u₀ - α • g - u₀ = -(α • g) := by abel
  rw [h1]
  simp only [neg_dotProduct, dotProduct_neg, smul_dotProduct, dotProduct_smul,
    mulVec_neg, mulVec_smul, smul_eq_mul, neg_neg]
  ring

/-- At a minimizer the "derivative" `Du + d` vanishes: `prop:zeroderiv` specialized
to the quadratic, proved by choosing an explicit step rather than taking a limit. -/
lemma grad_zero_of_min (hD : Dᵀ = D) {u₀ : n → ℝ} (hmin : ∀ v, Vq D d u₀ ≤ Vq D d v) :
    D *ᵥ u₀ + d = 0 := by
  have hN0 : (0:ℝ) ≤ (D *ᵥ u₀ + d) ⬝ᵥ (D *ᵥ u₀ + d) := by
    rw [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have key : ∀ α : ℝ, 0 ≤ -(α * ((D *ᵥ u₀ + d) ⬝ᵥ (D *ᵥ u₀ + d)))
      + (1/2) * (α ^ 2 * ((D *ᵥ u₀ + d) ⬝ᵥ D *ᵥ (D *ᵥ u₀ + d))) := by
    intro α
    have h := hmin (u₀ - α • (D *ᵥ u₀ + d))
    rw [Vq_ray (d := d) hD u₀ (D *ᵥ u₀ + d) α] at h
    linarith
  rw [← dotProduct_self_eq_zero]
  by_cases hq0 : (D *ᵥ u₀ + d) ⬝ᵥ D *ᵥ (D *ᵥ u₀ + d) ≤ 0
  · nlinarith [key 1]
  · push_neg at hq0
    set N := (D *ᵥ u₀ + d) ⬝ᵥ (D *ᵥ u₀ + d) with hNdef
    set q := (D *ᵥ u₀ + d) ⬝ᵥ D *ᵥ (D *ᵥ u₀ + d) with hqdef
    have hqne : q ≠ 0 := ne_of_gt hq0
    have h := key (N / q)
    field_simp at h
    nlinarith [h, hN0, hq0]

/-- A minimizer forces `D ≥ 0`. -/
lemma posSemidef_of_min (hD : Dᵀ = D) {u₀ : n → ℝ} (hmin : ∀ v, Vq D d u₀ ≤ Vq D d v) :
    D.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_of_transpose hD) fun x => ?_
  have hg := grad_zero_of_min hD hmin
  have h := hmin (u₀ + x)
  rw [Vq_expand (d := d) hD u₀ (u₀ + x), add_sub_cancel_left, hg, dotProduct_zero] at h
  simp only [star_trivial]
  linarith

/-- **Proposition 5, part 1.**  A solution to `min_u V` exists iff `D ≥ 0` and
`d ∈ R(D)`. -/
theorem quadmin_iff (hD : Dᵀ = D) :
    (∃ u₀, ∀ v, Vq D d u₀ ≤ Vq D d v) ↔ (D.PosSemidef ∧ ∃ z, D *ᵥ z = d) := by
  constructor
  · rintro ⟨u₀, hmin⟩
    refine ⟨posSemidef_of_min hD hmin, -u₀, ?_⟩
    rw [mulVec_neg, add_eq_zero_iff_eq_neg.mp (grad_zero_of_min hD hmin), neg_neg]
  · rintro ⟨hpsd, z, hz⟩
    refine ⟨-z, fun v => ?_⟩
    have hg : D *ᵥ (-z) + d = 0 := by rw [mulVec_neg, hz]; abel
    rw [Vq_expand (d := d) hD (-z) v, hg, dotProduct_zero]
    have h := hpsd.dotProduct_mulVec_nonneg (v - -z)
    simp only [star_trivial] at h
    linarith

/-- **Proposition 5, part 2 (optimizer).**  The minimizers are exactly the
solutions of `Du + d = 0`, which is the paper's `u⁰ ∈ -D⁺d + N(D)`. -/
theorem quadmin_argmin (hD : Dᵀ = D) (hpsd : D.PosSemidef) (u : n → ℝ) :
    (∀ v, Vq D d u ≤ Vq D d v) ↔ D *ᵥ u + d = 0 := by
  refine ⟨grad_zero_of_min hD, fun hg v => ?_⟩
  rw [Vq_expand (d := d) hD u v, hg, dotProduct_zero]
  have h := hpsd.dotProduct_mulVec_nonneg (v - u)
  simp only [star_trivial] at h
  linarith

/-- **Proposition 5, part 2 (optimal value).**  `V⁰ = ½ u⁰'d`, which is the
paper's `-½ d'D⁺d` since `u⁰ = -D⁺d` modulo `N(D)`. -/
theorem quadmin_value (hg : D *ᵥ u₀ + d = 0) : Vq D d u₀ = (1/2) * (u₀ ⬝ᵥ d) := by
  simp only [Vq, add_eq_zero_iff_eq_neg.mp hg, dotProduct_neg]
  ring

/-! ### The symmetry hypothesis is not removable

`prop:min` states only `D ∈ ℝ^{n×n}`.  Symmetry reaches the *forward* direction
through the paper's definition of `≥ 0` ("if `M` is symmetric
and ..."), but the *reverse* direction needs `D` symmetric as a standing
hypothesis: its proof says "Since `D` is symmetric, it has an eigenvalue
decomposition", which is unavailable when `D ≥ 0` merely fails.

Below, `D` is skew, so `V ≡ 0` and every point minimizes, yet `D` is not
positive semidefinite -- refuting "a minimum exists ⟹ `D ≥ 0`" as literally
stated.  `fact:quadmin` in tvkf already says "Let `D` be symmetric". -/

/-- A skew matrix: `V(u) = ½u'Du` vanishes identically. -/
def Dskew : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

lemma Vq_skew (u : Fin 2 → ℝ) : Vq Dskew 0 u = 0 := by
  simp [Vq, Dskew, dotProduct, mulVec, Fin.sum_univ_two]
  ring

theorem symmetry_is_needed :
    (∃ u₀, ∀ v, Vq Dskew 0 u₀ ≤ Vq Dskew 0 v) ∧ ¬ Dskew.PosSemidef := by
  refine ⟨⟨0, fun v => by rw [Vq_skew, Vq_skew]⟩, fun h => ?_⟩
  have h01 := congrFun (congrFun h.1 0) 1
  norm_num [Dskew, Matrix.conjTranspose, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons] at h01

/-! ### The footnote fix: replace `D` by its symmetric part

Rather than assume `D` symmetric, note `u'Du` is a scalar, so `u'Du = u'D'u` and
`V` depends on `D` only through `Ds = (D+D')/2`.  Proposition 5 then holds for
arbitrary `D` with every occurrence of `D` read as `Ds`. -/

/-- The symmetric part `(D + D')/2`. -/
noncomputable def symPart (D : Matrix n n ℝ) : Matrix n n ℝ := (1/2 : ℝ) • (D + Dᵀ)

lemma symPart_transpose (D : Matrix n n ℝ) : (symPart D)ᵀ = symPart D := by
  simp [symPart, transpose_add, add_comm]

/-- The general transpose swap, with no symmetry hypothesis. -/
lemma dot_transpose (D : Matrix n n ℝ) (u v : n → ℝ) : u ⬝ᵥ Dᵀ *ᵥ v = v ⬝ᵥ D *ᵥ u := by
  rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

/-- Replacing `D` by its symmetric part does not change `V`. -/
lemma Vq_symPart (D : Matrix n n ℝ) (d u : n → ℝ) : Vq (symPart D) d u = Vq D d u := by
  simp only [Vq, symPart, smul_mulVec, add_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul]
  rw [dot_transpose D u u]
  ring

/-- **Proposition 5, part 1, footnote form.**  No symmetry hypothesis on `D`:
the conditions are read off the symmetric part. -/
theorem quadmin_iff' (D : Matrix n n ℝ) (d : n → ℝ) :
    (∃ u₀, ∀ v, Vq D d u₀ ≤ Vq D d v)
      ↔ ((symPart D).PosSemidef ∧ ∃ z, (symPart D) *ᵥ z = d) := by
  have h : ∀ u, Vq (symPart D) d u = Vq D d u := Vq_symPart D d
  simpa only [h] using quadmin_iff (D := symPart D) (d := d) (symPart_transpose D)

/-- The skew counterexample dissolves: its symmetric part is `0`, which is
positive semidefinite, and `d = 0` lies in its range. -/
example : (∃ u₀, ∀ v, Vq Dskew 0 u₀ ≤ Vq Dskew 0 v) := by
  rw [quadmin_iff']
  refine ⟨?_, 0, ?_⟩
  · have : symPart Dskew = 0 := by
      simp [symPart, Dskew, ← Matrix.ext_iff, Fin.forall_fin_two]
    rw [this]; exact Matrix.PosSemidef.zero
  · simp

/-! ### The footnote must replace `D` everywhere, including in `R(D)`

`R(D)` and `R(Ds)` differ in general, so the substitution cannot be applied to
`D ≥ 0` alone while `d ∈ R(D)` is still read off the original `D`.  Here `D` is
invertible, so `d ∈ R(D)` holds for every `d`, and `Ds ≥ 0`; yet no minimizer
exists, because `d ∉ R(Ds)`. -/

def Dtri : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 0, 1]
def dtri : Fin 2 → ℝ := ![1, 0]

lemma symPart_Dtri : symPart Dtri = !![1, 1; 1, 1] := by
  simp [symPart, Dtri, ← Matrix.ext_iff, Fin.forall_fin_two]
  norm_num

theorem range_must_use_symPart :
    (∃ z, Dtri *ᵥ z = dtri) ∧ (symPart Dtri).PosSemidef
      ∧ ¬ ∃ u₀, ∀ v, Vq Dtri dtri u₀ ≤ Vq Dtri dtri v := by
  refine ⟨⟨![1, 0], ?_⟩, ?_, ?_⟩
  · funext i
    fin_cases i <;> simp [Dtri, dtri, mulVec, dotProduct, Fin.sum_univ_two]
  · rw [symPart_Dtri]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · simp [Matrix.IsHermitian, Matrix.conjTranspose, ← Matrix.ext_iff, Fin.forall_fin_two]
    · simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, of_apply,
        cons_val_zero, cons_val_one, head_cons]
      nlinarith [sq_nonneg (x 0 + x 1)]
  · rw [quadmin_iff', symPart_Dtri]
    rintro ⟨-, z, hz⟩
    have h0 := congrFun hz 0
    have h1 := congrFun hz 1
    simp [dtri, mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    linarith

end Optimization
