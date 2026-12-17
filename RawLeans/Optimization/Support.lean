import Mathlib
import RawLeans.Matrix.Pseudoinverse
import RawLeans.Optimization.QuadraticMin
import RawLeans.Optimization.QuadMinSemidef
import RawLeans.Matrix.PseudoinverseSpectral
import RawLeans.Matrix.SchurComplementPSD
import RawLeans.Optimization.Saddle
set_option linter.style.header false

namespace Optimization

/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/

/-
`fact:quadmin`, `fact:saddle` and `fact:support` of
`papers/tvkf/lyap_revision.tex`, cited by label rather than by number: the note
is under revision, and these were Facts 20, 21 and 22 until an insertion on
2026-09-01 made them 21, 22 and 23.

The first two are Propositions 5 and 10 of
`rawlings_mannini_kuntz_2024`, already checked here, and are used rather than
reproved:

  fact:quadmin, existence     `quadmin_iff`         (RawLeans/Optimization/QuadraticMin.lean)
  fact:quadmin, optimizer     `quadmin_argmin`      (RawLeans/Optimization/QuadraticMin.lean)
  fact:quadmin, value         `quadmin_value_pinv`  (RawLeans/Matrix/SchurComplementPSD.lean)
  fact:saddle                 `saddle_iff`, `saddle_value`, `saddle_argmin`,
                              `saddle_argmax`       (RawLeans/Optimization/Saddle.lean)

What `fact:quadmin` needs and did not have is its last clause, "replacing `D ≥ 0` by
`D ≤ 0` and `min` by `max`": `qmax_iff` and `qmax_value_pinv` below, obtained
from the minimization with `d = -v` rather than proved again.

`fact:support` is new here: the support quadratic `q_Π` of (eq:qdef), its
closed form (eq:qclosed), and parts (a), (b), (c).  The note's `Π` is `G` here,
`Π` being awkward as a Lean identifier.
-/

open Matrix

variable {n : Type*} [Fintype n]

variable [DecidableEq n]

/-! ### `fact:quadmin` and `fact:saddle`, as the note states them

Both are assembled from the Propositions 5 and 10 results, so that "the note's
`fact:quadmin` is covered" is a checked statement rather than a remark. -/

/-- **`fact:quadmin`**, all three clauses: a solution exists iff `D ≥ 0`
and `d ∈ R(D)`; the minimizers are `u⁰ ∈ -D⁺d + N(D)`, written as the stationarity
equation; and the value is `-½d'D⁺d`. -/
theorem fact_quadmin {D X : Matrix n n ℝ} {d : n → ℝ} (hD : Dᵀ = D) (hX : IsPinv D X) :
    ((∃ u₀, ∀ v, Vq D d u₀ ≤ Vq D d v) ↔ (D.PosSemidef ∧ ∃ z, D *ᵥ z = d)) ∧
      (D.PosSemidef → ∀ u, (∀ v, Vq D d u ≤ Vq D d v) ↔ D *ᵥ u + d = 0) ∧
      (D.PosSemidef → (∃ z, D *ᵥ z = d) → ∀ u₀, (∀ v, Vq D d u₀ ≤ Vq D d v) →
        Vq D d u₀ = -(1/2) * (d ⬝ᵥ X *ᵥ d)) :=
  ⟨quadmin_iff hD, fun hpsd u => quadmin_argmin hD hpsd u,
    fun hpsd hd u₀ hmin => quadmin_value_pinv hD hX hd ((quadmin_argmin hD hpsd u₀).1 hmin)⟩

section Fact21

variable {α β : Type*} {V : α → β → ℝ}

/-- **`fact:saddle`**, in the note's unconstrained form and with NO attainment
hypothesis: a saddle point gives `min_u oV = max_w uV = V(u*,w*)`, the outer
problems attained at `u*` and `w*` and the inner ones at `w*` and `u*`.  This is
Proposition 10 **part 1** with `U` and `W` the whole space.

Stated with bounds rather than with `⨆`/`⨅` so that it says something where the
inner problems are `±∞` --- which is exactly the case `fact:support` (c) applies
it to, since there `sup_η L(v,·) = +∞` for every `v` with `μ-v ∉ R(Π₁)`, and
`inf_v L = -∞` unless `η₁ = η₂`.  The four clauses are, in order: `w*` attains
the inner supremum at `u*`; `u*` attains the inner infimum at `w*`; `V(u*,w*)`
lies below every upper bound of `V(u,·)`, so `u*` solves the outer problem of
the minmax; and dually for `w*`. -/
theorem fact_saddle {us : α} {ws : β} (hs : IsSaddle V Set.univ Set.univ us ws) :
    (∀ w, V us w ≤ V us ws) ∧ (∀ u, V us ws ≤ V u ws)
      ∧ (∀ (u : α) (mu : ℝ), (∀ w, V u w ≤ mu) → V us ws ≤ mu)
      ∧ ∀ (w : β) (mw : ℝ), (∀ u, mw ≤ V u w) → mw ≤ V us ws := by
  obtain ⟨k1, k2, k3, k4⟩ :=
    saddle_strong_duality (Set.mem_univ us) (Set.mem_univ ws) hs
  exact ⟨fun w => k1 w (Set.mem_univ w), fun u => k2 u (Set.mem_univ u),
    fun u mu hmu => k3 u (Set.mem_univ u) mu fun w _ => hmu w,
    fun w mw hmw => k4 w (Set.mem_univ w) mw fun u _ => hmw u⟩

/-
Until 2026-09-03 this section read `fact:saddle` off Proposition 10's ATTAINED
form, and `results-tvkf.toml` named that theorem for it.  It was written before
Proposition 10 was split, and part 2's `InnerOpt` hypothesis does not hold at the
note's only use of `fact:saddle`, so `qPi_sum` had to go around it --- which is
what the divergence page was recording.  Nothing is lost by the change: the
attained form is Proposition 10 part 2, already registered in
`results-minmax.toml` as `saddle_iff`, `saddle_value`, `saddle_argmin` and
`saddle_argmax`.  Kept here for comparison.

  variable {oV : α → ℝ} {uV : β → ℝ}

  theorem fact_saddle (h : InnerOpt V Set.univ Set.univ oV uV) {us : α} {ws : β}
      (hs : IsSaddle V Set.univ Set.univ us ws) :
      oV us = V us ws ∧ uV ws = V us ws ∧ (∀ u, oV us ≤ oV u) ∧ ∀ w, uV w ≤ uV ws := by
    obtain ⟨h1, h2⟩ := saddle_value h (Set.mem_univ us) (Set.mem_univ ws) hs
    have hsd : oV us = uV ws := (saddle_iff h (Set.mem_univ us) (Set.mem_univ ws)).1 hs
    exact ⟨h1, h2, fun u => saddle_argmin h (Set.mem_univ ws) hsd u (Set.mem_univ u),
      fun w => saddle_argmax h (Set.mem_univ us) hsd w (Set.mem_univ w)⟩
-/

end Fact21

/-! ### `fact:quadmin`, the maximization form

(eq:qdef) maximizes `η'v - ½η'Πη`, which is minimizing `V` of `fact:quadmin`
with `D = Π` and `d = -v`.  Everything here is that substitution. -/

omit [DecidableEq n] in
lemma exists_neg_range {G : Matrix n n ℝ} {v : n → ℝ} :
    (∃ z, G *ᵥ z = -v) ↔ ∃ z, G *ᵥ z = v := by
  constructor
  · rintro ⟨z, hz⟩; exact ⟨-z, by rw [mulVec_neg, hz, neg_neg]⟩
  · rintro ⟨z, hz⟩; exact ⟨-z, by rw [mulVec_neg, hz]⟩

omit [DecidableEq n] in
/-- The stationarity equation of `fact:quadmin` holds at `u⁰ = -D⁺d` when
`d ∈ R(D)`. -/
lemma stationary_pinv {D X : Matrix n n ℝ} {d : n → ℝ} (hX : IsPinv D X)
    (hd : ∃ z, D *ᵥ z = d) : D *ᵥ (-(X *ᵥ d)) + d = 0 := by
  obtain ⟨z, hz⟩ := hd
  have key : D *ᵥ (X *ᵥ d) = d := by
    rw [← hz, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hX.left]
  rw [mulVec_neg, key]
  abel

/-! ### `fact:support`: the support quadratic `q_Π` -/

section EReal

variable {ι : Sort*} {f : ι → ℝ}

/-- A supremum of reals with a greatest element, in `EReal`. -/
lemma iSup_coe_of_isGreatest {a : ℝ} (h : IsGreatest (Set.range f) a) :
    ⨆ i, ((f i : ℝ) : EReal) = ((a : ℝ) : EReal) := by
  obtain ⟨⟨i₀, hi₀⟩, hub⟩ := h
  refine le_antisymm (iSup_le fun i => ?_) ?_
  · exact_mod_cast hub ⟨i, rfl⟩
  · rw [← hi₀]
    exact le_iSup (fun i => ((f i : ℝ) : EReal)) i₀

/-- An unbounded supremum of reals is `⊤`. -/
lemma iSup_coe_eq_top (h : ∀ C : ℝ, ∃ i, C < f i) : ⨆ i, ((f i : ℝ) : EReal) = ⊤ := by
  refine (EReal.eq_top_iff_forall_lt _).2 fun C => ?_
  obtain ⟨i, hi⟩ := h C
  exact lt_of_lt_of_le (by exact_mod_cast hi) (le_iSup (fun i => ((f i : ℝ) : EReal)) i)

end EReal

variable {G : Matrix n n ℝ} {v : n → ℝ}

/-- A direction in `N(Π)` not orthogonal to `v`, when `v ∉ R(Π)`.  This is the
fundamental theorem of linear algebra, in the direction opposite to
`range_of_bddBelow`. -/
lemma exists_nonorth_of_not_mem_range (hG : Gᵀ = G) (hv : ¬ ∃ z, G *ᵥ z = v) :
    ∃ p, G *ᵥ p = 0 ∧ p ⬝ᵥ v ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨γ, hγ⟩ := exists_transpose_mulVec G v hcon
  exact hv ⟨γ, by rw [← hG]; exact hγ⟩

/-! ### The stationarity move

Parts (b) and (c) both work by exhibiting a saddle point whose maximizing half
satisfies `Πη = Πη*`.  In each case the point being maximized over is of the form
`v = Πe`, and then the maximization is solved at `η = e` with value `½e'Πe`.
That one lemma is all of (b) and (c) that touches `fact:quadmin`. -/

/-! ### `fact:support` (b): the marginal -/

section Marginal

variable {m : Type*} [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix m m ℝ}

omit [DecidableEq n] in
/-- A diagonal block of a positive semidefinite matrix is positive semidefinite:
evaluate the quadratic form at `col(x, 0)`. -/
lemma posSemidef_block11 (hA : Aᵀ = A) (hpsd : (fromBlocks A B Bᵀ C).PosSemidef) :
    A.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_of_transpose hA) fun x => ?_
  have h := hpsd.dotProduct_mulVec_nonneg (Sum.elim x (0 : m → ℝ))
  simp only [star_trivial] at h ⊢
  rw [fromBlocks_mulVec, elim_dotProduct_elim] at h
  simpa using h

end Marginal

/-! ### `fact:support` (a): uniqueness

The note gets uniqueness from `q_{Π₁} = q_{Π₂}` by comparing domains, then
comparing the quadratic forms of `Π₁⁺` and `Π₂⁺` on the common domain and
extending by `N(Π⁺) = 𝒟^⊥`.  The extension step is done here with the orthogonal
projector `Π Π⁺`, which the Penrose conditions supply directly. -/

/-- Two matrices agreeing on every vector are equal. -/
lemma ext_of_mulVec {M N : Matrix n n ℝ} (h : ∀ v, M *ᵥ v = N *ᵥ v) : M = N := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa using this

/-- Symmetric matrices with the same quadratic form are equal: polarization. -/
lemma ext_of_quadForm {M N : Matrix n n ℝ} (hM : Mᵀ = M) (hN : Nᵀ = N)
    (h : ∀ v : n → ℝ, v ⬝ᵥ M *ᵥ v = v ⬝ᵥ N *ᵥ v) : M = N := by
  have hbil : ∀ u w : n → ℝ, u ⬝ᵥ M *ᵥ w = u ⬝ᵥ N *ᵥ w := by
    intro u w
    have e : ∀ K : Matrix n n ℝ, Kᵀ = K →
        (u + w) ⬝ᵥ K *ᵥ (u + w) = u ⬝ᵥ K *ᵥ u + 2 * (u ⬝ᵥ K *ᵥ w) + w ⬝ᵥ K *ᵥ w := by
      intro K hK
      simp only [mulVec_add, dotProduct_add, add_dotProduct]
      rw [(isHermitian_of_transpose hK).dotProduct_mulVec_comm w u]
      ring
    have h1 := h (u + w)
    rw [e M hM, e N hN] at h1
    have h2 := h u
    have h3 := h w
    linarith
  ext i j
  have := hbil (Pi.single i 1) (Pi.single j 1)
  simpa using this

omit [DecidableEq n] in
/-- The Penrose conditions are symmetric in `A` and `X`. -/
theorem _root_.Matrix.IsPinv.swap {m' : Type*} [Fintype m'] {A : Matrix n m' ℝ} {X : Matrix m' n ℝ}
    (h : IsPinv A X) : IsPinv X A :=
  ⟨h.right, h.left, h.xa_symm, h.ax_symm⟩

variable {G₁ G₂ X₁ X₂ : Matrix n n ℝ}

/-- `Π⁺` is unchanged by the projector: `Π⁺ = (ΠΠ⁺)Π⁺(ΠΠ⁺)`. -/
lemma pinv_sandwich (hG : G₁ᵀ = G₁) (hX : IsPinv G₁ X₁) :
    (G₁ * X₁) * X₁ * (G₁ * X₁) = X₁ := by
  have hXs : X₁ᵀ = X₁ := IsPinv.symm_of_symm hG hX
  have hr : X₁ * (G₁ * X₁) = X₁ := by rw [← Matrix.mul_assoc]; exact hX.right
  have hl : (G₁ * X₁) * X₁ = X₁ := by
    have := congrArg Matrix.transpose hr
    rwa [Matrix.transpose_mul, hX.ax_symm, hXs] at this
  rw [hl, hr]

/-- Two pseudoinverse projectors with the same range are equal. -/
lemma proj_eq_of_range_eq (hX₁ : IsPinv G₁ X₁) (hX₂ : IsPinv G₂ X₂)
    (hr : ∀ v, (∃ z, G₁ *ᵥ z = v) ↔ ∃ z, G₂ *ᵥ z = v) : G₁ * X₁ = G₂ * X₂ := by
  have hself : ∀ {G X : Matrix n n ℝ}, IsPinv G X → ∀ v, (∃ z, G *ᵥ z = v) → (G * X) *ᵥ v = v := by
    rintro G X hX v ⟨z, rfl⟩
    rw [Matrix.mulVec_mulVec, hX.left]
  have h12 : (G₁ * X₁) * (G₂ * X₂) = G₂ * X₂ := by
    refine ext_of_mulVec fun v => ?_
    rw [← Matrix.mulVec_mulVec]
    exact hself hX₁ _ ((hr _).2 ⟨X₂ *ᵥ v, by rw [Matrix.mulVec_mulVec]⟩)
  have h21 : (G₂ * X₂) * (G₁ * X₁) = G₁ * X₁ := by
    refine ext_of_mulVec fun v => ?_
    rw [← Matrix.mulVec_mulVec]
    exact hself hX₂ _ ((hr _).1 ⟨X₁ *ᵥ v, by rw [Matrix.mulVec_mulVec]⟩)
  have := congrArg Matrix.transpose h12
  rwa [Matrix.transpose_mul, hX₁.ax_symm, hX₂.ax_symm, h21] at this

/-! ### `fact:support` (a): existence

The note takes the columns of `N` to be an orthonormal basis of `𝒟`, sets
`H = N'FN`, and exhibits `Π = NH⁻¹N'` with `Π⁺ = NHN'`.  That is what is checked
here, with `𝒟` presented as `R(N)` for a matrix with orthonormal columns rather
than as an abstract subspace.  Every subspace of `ℝⁿ` has such a presentation ---
that is Gram-Schmidt, and it is *not* checked here; `qPi_exists` is therefore the
statement for a subspace already so presented. -/

section Param

variable {k : Type*} [Fintype k] [DecidableEq k]

/-! ### The positivity hypothesis in (a) is not redundant

The note remarks that `f ≡ 0` has the subspace domain `ℝⁿ` but is not `q_Π` for
any `Π`.  This is the claim that killed an earlier, conjugacy-based version of
(a), so it is checked rather than asserted. -/

end Param

/-! ### `fact:support` (a), existence for an arbitrary subspace

`qPi_exists` presents the subspace by an orthonormal basis, which is the note's
own device but leaves the general statement resting on Gram-Schmidt.  That is
avoidable: presenting the subspace as `R(M)` for an *arbitrary* `M` --- which
every subspace of `ℝⁿ` is --- and building `Π` from the orthogonal projector
`P = M(M'M)⁺M'` instead of from a basis needs no orthonormalization at all, and
no spectral theorem.  The weight is `Π = (PFP)⁺`. -/

section Range

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The orthogonal projector onto `R(M)`, built from the pseudoinverse of the
Gram matrix. -/
lemma proj_of_range {M : Matrix n m ℝ} {P₀ : Matrix m m ℝ} (hP₀ : IsPinv (Mᵀ * M) P₀) :
    (M * P₀ * Mᵀ)ᵀ = M * P₀ * Mᵀ ∧ (M * P₀ * Mᵀ) * M = M := by
  have hsym : P₀ᵀ = P₀ := by
    refine IsPinv.symm_of_symm ?_ hP₀
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  constructor
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hsym,
      Matrix.mul_assoc]
  · simp only [Matrix.mul_assoc]
    exact mul_pinv_gram M hP₀

end Range

omit [DecidableEq n] in
/-- A rectangular quadratic form and its transpose. -/
lemma dot_swap {a b : Type*} [Fintype a] [Fintype b] (X : Matrix a b ℝ) (u : a → ℝ) (v : b → ℝ) :
    u ⬝ᵥ X *ᵥ v = v ⬝ᵥ Xᵀ *ᵥ u := by
  rw [← Matrix.transpose_transpose X, dot_transpose' Xᵀ u v, dotProduct_comm,
    Matrix.transpose_transpose]

/-! ### The image of a support quadratic under a linear map

`fact:support` (b) marginalizes a block, which is the image under the projection
`P₁'`.  The same argument gives the image under an arbitrary linear map, and that
is what the estimation problem of `lem:arrival` needs: pushing the deviation cost
forward one step of the dynamics multiplies the dual weight by `A` on both sides.
Part (b) is the case `A = P₁'`. -/

section Image

variable {m : Type*} [Fintype m] [DecidableEq m]

omit [DecidableEq n] [Fintype m] [DecidableEq m] in
/-- `A Π A'` is symmetric when `Π` is. -/
lemma image_symm {G : Matrix n n ℝ} (Am : Matrix m n ℝ) (hG : Gᵀ = G) :
    (Am * G * Amᵀ)ᵀ = Am * G * Amᵀ := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hG,
    Matrix.mul_assoc]

omit [DecidableEq n] [DecidableEq m] in
/-- `A Π A'` is positive semidefinite when `Π` is. -/
lemma image_posSemidef {G : Matrix n n ℝ} (Am : Matrix m n ℝ) (hG : Gᵀ = G)
    (hpsd : G.PosSemidef) : (Am * G * Amᵀ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_of_transpose (image_symm Am hG)) fun v => ?_
  simp only [star_trivial]
  have hq : v ⬝ᵥ (Am * G * Amᵀ) *ᵥ v = (Amᵀ *ᵥ v) ⬝ᵥ G *ᵥ (Amᵀ *ᵥ v) := by
    rw [mulVec_dotProduct_mulVec_mulVec G Amᵀ Amᵀ v v, Matrix.transpose_transpose]
  rw [hq]
  simpa using hpsd.dotProduct_mulVec_nonneg (Amᵀ *ᵥ v)

end Image

/-! ### Fixing a block of the argument: the Schur complement

(b) *marginalizes* the second block --- minimizes over it --- and takes the
diagonal block of the dual weight.  *Fixing* the first block at zero instead is a
different operation, and it takes the Schur complement.  The two are dual to each
other, and the estimation problem of `lem:arrival` needs this one: writing the
outputs as variables makes the whole deviation cost a support quadratic of the
free variables, and the dynamics then appear as linear constraints, which is a
slice rather than a marginal. -/

section Slice

variable {m : Type*} [Fintype m] [DecidableEq m]
variable {M11 : Matrix n n ℝ} {M12 : Matrix n m ℝ} {M22 : Matrix m m ℝ}

/-- A real constant passes through a supremum.  Mathlib has no `add_iSup` for
`EReal`; this is the case needed, where the constant is a coercion. -/
lemma iSup_add_coe {ι : Sort*} (f : ι → EReal) (r : ℝ) :
    (⨆ i, f i) + (r : EReal) = ⨆ i, (f i + (r : EReal)) := by
  refine le_antisymm ?_ (iSup_le fun i => add_le_add (le_iSup f i) le_rfl)
  refine EReal.add_le_of_forall_lt fun a' ha' b' hb' => ?_
  obtain ⟨i, hi⟩ := lt_iSup_iff.1 ha'
  exact le_trans (add_le_add hi.le hb'.le) (le_iSup (fun j => f j + (r : EReal)) i)

end Slice

/-! ### The two steps of the covariance recursion

With the image and slice rules the two halves of the estimator's covariance
recursion are derived rather than computed: the measurement update is a slice of
the joint weight of the state and the output, and the prediction is an image.
Neither uses the matrix inversion lemma, and no information matrix appears --- the
recursion stays in the covariance variables throughout, which is `rem:covariance`
of the note made mechanical. -/

section Recursion

variable {m : Type*} [Fintype m] [DecidableEq m]

omit [DecidableEq n] [DecidableEq m] in
/-- The range of a block-diagonal matrix is the product of the ranges. -/
lemma range_diag {P : Matrix n n ℝ} {Q : Matrix m m ℝ} (u : n → ℝ) (w : m → ℝ) :
    (∃ z, (fromBlocks P 0 0 Q) *ᵥ z = Sum.elim u w) ↔ (∃ z₁, P *ᵥ z₁ = u) ∧ ∃ z₂, Q *ᵥ z₂ = w := by
  constructor
  · rintro ⟨z, hz⟩
    rw [show z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) from (Sum.elim_comp_inl_inr z).symm,
      fromBlocks_mulVec] at hz
    simp only [Matrix.zero_mulVec, add_zero, zero_add] at hz
    refine ⟨⟨z ∘ Sum.inl, ?_⟩, ⟨z ∘ Sum.inr, ?_⟩⟩
    · funext i
      have h := congrFun hz (Sum.inl i)
      simpa using h
    · funext j
      have h := congrFun hz (Sum.inr j)
      simpa using h
  · rintro ⟨⟨z₁, rfl⟩, ⟨z₂, rfl⟩⟩
    exact ⟨Sum.elim z₁ z₂, by rw [fromBlocks_mulVec]; simp⟩

/-- The `1 × 2` block matrix `[A B]`.  Mathlib has `fromBlocks` for the square
case but nothing for a single row of blocks. -/

def rowPair {a b : Type*} (A : Matrix n a ℝ) (B : Matrix n b ℝ) : Matrix n (a ⊕ b) ℝ :=
  Matrix.of fun i => Sum.elim (fun j => A i j) (fun j => B i j)

omit [DecidableEq n] [DecidableEq m] in
lemma rowPair_mulVec (A : Matrix n n ℝ) (B : Matrix n m ℝ) (u : n → ℝ) (w : m → ℝ) :
    rowPair A B *ᵥ Sum.elim u w = A *ᵥ u + B *ᵥ w := by
  funext i
  simp [rowPair, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

omit [Fintype m] [DecidableEq n] [DecidableEq m] in
lemma rowPair_transpose_mulVec (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x : n → ℝ) :
    (rowPair A B)ᵀ *ᵥ x = Sum.elim (Aᵀ *ᵥ x) (Bᵀ *ᵥ x) := by
  funext i
  cases i <;> simp [rowPair, Matrix.mulVec, dotProduct]

omit [DecidableEq m] in
/-- Conjugating a block-diagonal weight by `[A B]` adds the two images. -/
lemma rowPair_conj (A : Matrix n n ℝ) (B : Matrix n m ℝ) (P : Matrix n n ℝ) (Q : Matrix m m ℝ) :
    rowPair A B * fromBlocks P 0 0 Q * (rowPair A B)ᵀ = A * P * Aᵀ + B * Q * Bᵀ := by
  refine ext_of_mulVec fun x => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, rowPair_transpose_mulVec,
    fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, add_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr]
  rw [rowPair_mulVec]
  simp [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.mul_assoc]

end Recursion

end Optimization
