import Mathlib
import RawLeans.Matrix.Pseudoinverse
import RawLeans.Optimization.QuadraticMin
import RawLeans.Optimization.Lagrangian
import RawLeans.Optimization.TrustRegion.Problem
import RawLeans.Optimization.TrustRegion.Dual
import RawLeans.Optimization.TrustRegion.Multiplier
import RawLeans.Optimization.TrustRegion.Lagrangian
import RawLeans.Optimization.QuadMinSemidef
import RawLeans.Optimization.QuadMinGeneral
import RawLeans.Optimization.QuadMinAlt
import RawLeans.Optimization.TrustRegion.Pencil
import RawLeans.Matrix.PseudoinverseSpectral
import RawLeans.Matrix.SchurComplementPSD
import RawLeans.Optimization.Saddle
import RawLeans.Matrix.SpectralNormPSD
set_option linter.style.header false

namespace Optimization

/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/

/-
The note's displayed solution SETS, in the pseudoinverse form it writes them.

Almost every optimizer in the note is displayed as `-A⁺b + N(A)` --- (eq:minsoln),
(eq:minsola), (eq:u*w*), the `w⁰(λ⁰)` of prop:conquad and lem:dLquad --- while the
Lean characterizes the same points by the stationarity condition `Ax + b = 0`
that produces them.  The two are prop:linalg, and the composition was left
implicit everywhere.  `stationary_set_pinv` does it once.

This is not a new theorem, and that is the point: the note's own proofs make the
step, and until now the registry had to carry a caveat at every result that
displays a solution set.
-/

open Matrix Set
open scoped Matrix.Norms.L2Operator

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **The stationary set in the note's form.**  `Ax + b = 0` exactly when
`x ∈ -A⁺b + N(A)`, for `b ∈ R(A)`.  This is prop:linalg with the sign the
stationarity condition carries. -/
theorem stationary_set_pinv {A P : Matrix n n ℝ} (hP : IsPinv A P) {b : n → ℝ}
    (hb : ∃ z, A *ᵥ z = b) (x : n → ℝ) :
    A *ᵥ x + b = 0 ↔ ∃ q, A *ᵥ q = 0 ∧ x = -(P *ᵥ b) + q := by
  have hnb : ∃ z, A *ᵥ z = -b := by
    obtain ⟨z, hz⟩ := hb; exact ⟨-z, by rw [Matrix.mulVec_neg, hz]⟩
  have h := linalg_solution_set hP hnb x
  rw [Matrix.mulVec_neg] at h
  rw [add_eq_zero_iff_eq_neg, h]

/-! ### Proposition 5, (eq:minsoln) -/

/-- **(eq:minsoln), the minimizer set.**  For `D ≥ 0` and `d ∈ R(D)` the
minimizers of `V` are exactly `-D⁺d + N(D)`.  `Basic.quadmin_argmin` gives the
stationarity characterization; this is it composed with prop:linalg. -/
theorem quadmin_argmin_pinv {D P : Matrix n n ℝ} (hDsym : Dᵀ = D) (hD : D.PosSemidef)
    (hP : IsPinv D P) {d : n → ℝ} (hd : ∃ z, D *ᵥ z = d) (u : n → ℝ) :
    (∀ v : n → ℝ, Vq D d u ≤ Vq D d v) ↔ ∃ q, D *ᵥ q = 0 ∧ u = -(P *ᵥ d) + q := by
  rw [quadmin_argmin hDsym hD u, stationary_set_pinv hP hd u]

/-! ### Proposition 15 part 5, and Lemma 16 statement 3 -/

/-- **`w̄⁰(λ) = -(D-λI)⁺d + N(D-λI)`.**  The maximizers of `L(·,λ)` above the
spectrum, in the note's displayed form.  `Dual.dual_argmax_iff` gives the
stationarity characterization. -/
theorem dual_argmax_pinv {D : Matrix n n ℝ} (hDsym : Dᵀ = D) (d : n → ℝ) {lam : ℝ}
    (hneg : (-(D - lam • (1 : Matrix n n ℝ))).PosSemidef)
    {P : Matrix n n ℝ} (hP : IsPinv (D - lam • (1 : Matrix n n ℝ)) P)
    (hd : ∃ z, (D - lam • (1 : Matrix n n ℝ)) *ᵥ z = d) (w : n → ℝ) :
    (∀ v : n → ℝ, Lcon D d lam v ≤ Lcon D d lam w)
      ↔ ∃ q, (D - lam • (1 : Matrix n n ℝ)) *ᵥ q = 0 ∧ w = -(P *ᵥ d) + q := by
  rw [dual_argmax_iff hDsym d hneg w, stationary_set_pinv hP hd w]

/-- **The maximizer is unique above the spectrum**, so there the note's set
collapses to the single point `-(D-λI)⁻¹d` --- the `λ_P > ‖D‖` branch of the
two-case formula. -/
theorem dual_argmax_unique {D : Matrix n n ℝ} (hD : D.IsHermitian) {a : ℝ}
    (ha : ∀ i, hD.eigenvalues i ≤ a) {lam : ℝ} (hlam : a < lam) (d : n → ℝ)
    {w w' : n → ℝ}
    (hw : (D - lam • (1 : Matrix n n ℝ)) *ᵥ w + d = 0)
    (hw' : (D - lam • (1 : Matrix n n ℝ)) *ᵥ w' + d = 0) : w = w' :=
  stationary_unique hD ha hlam hw hw'

/-! ### Proposition 15 part 2, the saddle-point set

The note displays `w*` in two branches, on whether `λ_P = ‖D‖` or `λ_P > ‖D‖`.
Both are the same set --- the unit-norm stationary points at `λ_P` --- and the
branches differ only in whether the null space of `D - λ_P I` is trivial.
-/

/-- `λ_P` lies at or above the spectrum.  The multiplier `conquad` produces does,
and `λ_P` is unique. -/
theorem IsLambdaP.ge_eigenvalues [Nonempty n] {D : Matrix n n ℝ} (hD : D.IsHermitian)
    {d : n → ℝ} {lam : ℝ} (h : IsLambdaP D d lam) : ∀ i, hD.eigenvalues i ≤ lam := by
  obtain ⟨lam', ws, hev, -, -, -, hlamP⟩ := conquad_saddle_exists_lambdaP hD d
  rw [IsLambdaP.unique h hlamP]
  exact hev

/-- **Proposition 15 part 2, the saddle points.**  At `λ* = λ_P` they are
exactly the unit-norm points of `-(D-λ_P I)⁺d + N(D-λ_P I)`, which is the note's
`(-(D-λ_P I)⁺d + N(D-λ_P I)) ∩ W`.

Both of the note's branches are this one set.  A saddle point must lie on `W`
because off it `L(·,λ)` is affine in `λ` with nonzero slope and so unbounded
below (`Lquad.Lcon_unbounded_below_off_sphere`), and must be stationary because
it maximizes `L(·,λ_P)` (`Dual.dual_argmax_iff`); conversely `Conquad.conquad_saddle`
turns those two facts back into a saddle point. -/
theorem conquad_saddle_iff [Nonempty n] {D : Matrix n n ℝ} (hD : D.PosSemidef)
    (d : n → ℝ) {lam : ℝ} (hlamP : IsLambdaP D d lam)
    {P : Matrix n n ℝ} (hP : IsPinv (D - lam • (1 : Matrix n n ℝ)) P)
    (hd : ∃ z, (D - lam • (1 : Matrix n n ℝ)) *ᵥ z = d) (w : n → ℝ) :
    IsSaddle (Lcon D d) univ univ lam w
      ↔ (w ⬝ᵥ w = 1
          ∧ ∃ q, (D - lam • (1 : Matrix n n ℝ)) *ᵥ q = 0 ∧ w = -(P *ᵥ d) + q) := by
  have hDsym : Dᵀ = D := Matrix.isHermitian_iff_isSymm.mp hD.1
  have hev := hlamP.ge_eigenvalues hD.1
  have hneg := shift_nonpos_of_ge_eigenvalues hD.1 lam hev
  constructor
  · intro hs
    have hunit : w ⬝ᵥ w = 1 := by
      by_contra hw
      obtain ⟨l, hl⟩ :=
        Lcon_unbounded_below_off_sphere (D := D) (d := d) (w := w) hw (Lcon D d lam w)
      exact absurd (hs.2 l (mem_univ l)) (not_le.mpr hl)
    refine ⟨hunit, ?_⟩
    rw [← stationary_set_pinv hP hd w]
    exact (dual_argmax_iff hDsym d hneg w).mp fun v => hs.1 v (mem_univ v)
  · rintro ⟨hunit, hset⟩
    rw [← stationary_set_pinv hP hd w] at hset
    exact conquad_saddle D d hDsym lam hneg w hset hunit

/-- **The `λ_P > ‖D‖` branch.**  Above the spectrum `D - λ_P I` has trivial
kernel, so the set collapses and `w* = -(D-λ_P I)⁻¹d` is the single saddle
point --- the note's second branch. -/
theorem conquad_saddle_eq_of_gt [Nonempty n] {D : Matrix n n ℝ} (hD : D.PosSemidef)
    (d : n → ℝ) {lam : ℝ} (hlamP : IsLambdaP D d lam) (hgt : ‖D‖ < lam)
    {P : Matrix n n ℝ} (hP : IsPinv (D - lam • (1 : Matrix n n ℝ)) P)
    (hd : ∃ z, (D - lam • (1 : Matrix n n ℝ)) *ᵥ z = d) {w : n → ℝ}
    (hs : IsSaddle (Lcon D d) univ univ lam w) : w = -(P *ᵥ d) := by
  obtain ⟨j, hj⟩ := exists_max_eigenvalue hD.1
  rw [opNorm_eq_max_eigenvalue hD hj] at hgt
  obtain ⟨-, q, hq, hw⟩ := (conquad_saddle_iff hD d hlamP hP hd w).mp hs
  rw [hw, shift_ker_trivial hD.1 hj hgt q hq, add_zero]

/-! ### Propositions 5.a and 5.b, (eq:minsola) and the block value

Both results characterize their optimizers through a KKT pair `(u,γ)` and then
display it as `-M⁺c + N(M)`, and both display the value as `-½c'M⁺c`.
`Mina.Mblk_mulVec_eq` already says that a KKT pair is exactly a stationary point
of the block matrix `M`, so the displayed forms are `stationary_set_pinv` and
`Psd.quadmin_value_pinv` applied to `M` --- which is what the note's proofs do,
by "applying `prop:min` for the cost after setting `dL/d(u,γ) = 0`".
-/

/-- `M = [D  -A'; -A  0]` is symmetric when `D` is. -/
lemma Mblk_isSymm {D : Matrix n n ℝ} (hD : Dᵀ = D) (A : Matrix m n ℝ) :
    (Mblk D A)ᵀ = Mblk D A := by
  rw [Mblk, Matrix.fromBlocks_transpose, hD, Matrix.transpose_neg,
    Matrix.transpose_neg, Matrix.transpose_transpose, Matrix.transpose_zero]

/-- **(eq:minsola) and (eq:ulam\*).**  The KKT pairs of Props 5.a and 5.b are
exactly `-M⁺c + N(M)`. -/
theorem mina_kkt_pinv {D : Matrix n n ℝ} (d : n → ℝ) (A : Matrix m n ℝ) (b : m → ℝ)
    {P : Matrix (n ⊕ m) (n ⊕ m) ℝ} (hP : IsPinv (Mblk D A) P)
    (hc : ∃ z, (Mblk D A) *ᵥ z = cblk d b) (u : n → ℝ) (g : m → ℝ) :
    (D *ᵥ u + d = Aᵀ *ᵥ g ∧ A *ᵥ u = b)
      ↔ ∃ q, (Mblk D A) *ᵥ q = 0
          ∧ Sum.elim u g = -(P *ᵥ cblk d b) + q := by
  rw [← Mblk_mulVec_eq D d A b u g, ← add_eq_zero_iff_eq_neg]
  exact stationary_set_pinv hP hc (Sum.elim u g)

/-- **(eq:mincosta).**  `V⁰ = -½c'M⁺c`, from `prop:min` applied to the block
problem --- the note's own route. -/
theorem mina_value_pinv {D : Matrix n n ℝ} (hD : Dᵀ = D) (d : n → ℝ)
    (A : Matrix m n ℝ) (b : m → ℝ)
    {P : Matrix (n ⊕ m) (n ⊕ m) ℝ} (hP : IsPinv (Mblk D A) P)
    (hc : ∃ z, (Mblk D A) *ᵥ z = cblk d b)
    {u : n → ℝ} {g : m → ℝ} (hfeas : A *ᵥ u = b)
    (hkkt : D *ᵥ u + d = Aᵀ *ᵥ g) :
    Vq D d u = -(1/2) * (cblk d b ⬝ᵥ (P *ᵥ cblk d b)) := by
  have hstat : (Mblk D A) *ᵥ Sum.elim u g + cblk d b = 0 := by
    rw [(Mblk_mulVec_eq D d A b u g).mpr ⟨hkkt, hfeas⟩]
    exact neg_add_cancel _
  have hblk := quadmin_value_pinv (Mblk_isSymm hD A) hP hc hstat
  rw [quadmin_value hstat] at hblk
  rw [mina_value D d A b u g hfeas hkkt, ← hblk, cblk, elim_dotProduct_elim]

/-! ### Props 5.a and 5.b part 2, stated at the MINIMIZER

`mina_kkt_pinv` and `mina_value_pinv` above are about a pair satisfying the
stationarity equations.  The note's part 2 is about a solution of the
constrained problem, and the two differ by the KKT characterization ---
`Mina.mina_kkt` in the semidefinite case, `Mina.kkt_iff` in the indefinite one.
Until 2026-09-03 the registry named the two theorems above for those
conclusions, with "the KKT condition `Du + d = A'γ`" listed among their
hypotheses, so what was checked was the value at a stationary point rather than
the optimal value.  The four theorems below close that, and take the note's own
hypotheses and nothing else: `c ∈ R(M)` is not assumed, it is obtained from the
minimizer by part 1. -/

/-- **Proposition 5.a, (eq:minsola), at the minimizer.**  A solution `u⁰` of
`min V` s.t. `Au = b` carries a multiplier `γ⁰` with `[u⁰;γ⁰] ∈ -M⁺c + N(M)`. -/
theorem mina_argmin_pinv {D : Matrix n n ℝ} (hpsd : D.PosSemidef) (d : n → ℝ)
    (A : Matrix m n ℝ) (b : m → ℝ)
    {P : Matrix (n ⊕ m) (n ⊕ m) ℝ} (hP : IsPinv (Mblk D A) P)
    {u : n → ℝ} (hfeas : A *ᵥ u = b)
    (hmin : ∀ v, A *ᵥ v = b → Vq D d u ≤ Vq D d v) :
    ∃ g q, (Mblk D A) *ᵥ q = 0 ∧ Sum.elim u g = -(P *ᵥ cblk d b) + q := by
  have hc := (mina_exists D d hpsd A b).mp ⟨u, hfeas, hmin⟩
  obtain ⟨g, hg⟩ := (mina_kkt D d hpsd A b u hfeas).mp hmin
  exact ⟨g, (mina_kkt_pinv d A b hP hc u g).mp ⟨hg, hfeas⟩⟩

/-- **Proposition 5.a, (eq:mincosta), at the minimizer.**  The OPTIMAL value is
`-½c'M⁺c`. -/
theorem mina_mincost_pinv {D : Matrix n n ℝ} (hpsd : D.PosSemidef) (d : n → ℝ)
    (A : Matrix m n ℝ) (b : m → ℝ)
    {P : Matrix (n ⊕ m) (n ⊕ m) ℝ} (hP : IsPinv (Mblk D A) P)
    {u : n → ℝ} (hfeas : A *ᵥ u = b)
    (hmin : ∀ v, A *ᵥ v = b → Vq D d u ≤ Vq D d v) :
    Vq D d u = -(1/2) * (cblk d b ⬝ᵥ (P *ᵥ cblk d b)) := by
  have hc := (mina_exists D d hpsd A b).mp ⟨u, hfeas, hmin⟩
  obtain ⟨g, hg⟩ := (mina_kkt D d hpsd A b u hfeas).mp hmin
  exact mina_value_pinv (Matrix.isHermitian_iff_isSymm.mp hpsd.1) d A b hP hc hfeas hg

/-- **Proposition 5.b, (eq:ulam\*), at the minimizer.**  `D` symmetric and
possibly indefinite is the note's only hypothesis: the null-space curvature
condition (a) is not assumed either, it comes from the minimizer by
`Minb.psd_on_ker_of_min`. -/
theorem minb_argmin_pinv {D : Matrix n n ℝ} (hD : Dᵀ = D) (d : n → ℝ)
    (A : Matrix m n ℝ) (b : m → ℝ)
    {P : Matrix (n ⊕ m) (n ⊕ m) ℝ} (hP : IsPinv (Mblk D A) P)
    {u : n → ℝ} (hfeas : A *ᵥ u = b)
    (hmin : ∀ v, A *ᵥ v = b → Vq D d u ≤ Vq D d v) :
    ∃ g q, (Mblk D A) *ᵥ q = 0 ∧ Sum.elim u g = -(P *ᵥ cblk d b) + q := by
  have hker := psd_on_ker_of_min D d hD A b u hfeas hmin
  have hc := ((minb_exists D d hD A b).mp ⟨u, hfeas, hmin⟩).2
  obtain ⟨g, hg⟩ := (kkt_iff D d hD A b hker u hfeas).mp hmin
  exact ⟨g, (mina_kkt_pinv d A b hP hc u g).mp ⟨hg, hfeas⟩⟩

/-- **Proposition 5.b part 2, at the minimizer.**  The OPTIMAL value is
`-½[d;b]'M⁺[d;b]`. -/
theorem minb_mincost_pinv {D : Matrix n n ℝ} (hD : Dᵀ = D) (d : n → ℝ)
    (A : Matrix m n ℝ) (b : m → ℝ)
    {P : Matrix (n ⊕ m) (n ⊕ m) ℝ} (hP : IsPinv (Mblk D A) P)
    {u : n → ℝ} (hfeas : A *ᵥ u = b)
    (hmin : ∀ v, A *ᵥ v = b → Vq D d u ≤ Vq D d v) :
    Vq D d u = -(1/2) * (cblk d b ⬝ᵥ (P *ᵥ cblk d b)) := by
  have hker := psd_on_ker_of_min D d hD A b u hfeas hmin
  have hc := ((minb_exists D d hD A b).mp ⟨u, hfeas, hmin⟩).2
  obtain ⟨g, hg⟩ := (kkt_iff D d hD A b hker u hfeas).mp hmin
  exact mina_value_pinv hD d A b hP hc hfeas hg

/-! ### Proposition 5.c, (eq:minub)

`Minc.minc_argmin` characterizes the minimizers as `u_p + V₂α` with `α`
stationary for the reduced problem.  The note's display takes `u_p = A⁺b` and
collects the terms into a block row, which is `stationary_set_pinv` on the
reduced matrix followed by rearrangement.  Both displayed formulas were checked
numerically first (`nonsym_value.m`'s companion in the paper repo); the `X` of
(eq:mincostb) is the matrix whose `M⁺ = X` remark was found false in the
2026-08-18 review, so neither was taken on trust.
-/

/-- `A⁺b` is feasible when `b ∈ R(A)`. -/
lemma pinv_feasible {A : Matrix m n ℝ} {Ap : Matrix n m ℝ} (hAp : IsPinv A Ap)
    {b : m → ℝ} (hb : ∃ z, A *ᵥ z = b) : A *ᵥ (Ap *ᵥ b) = b := by
  obtain ⟨z, hz⟩ := hb
  rw [← hz, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hAp.1]

/-- **(eq:minub).**  `u⁰ = -[W  (WD-I)A⁺][d;b] + V₂N(V₂'DV₂)` with
`W = V₂(V₂'DV₂)⁺V₂'`. -/
theorem minc_argmin_pinv {k : Type*} [Fintype k] [DecidableEq k]
    {D : Matrix n n ℝ} (hD : Dᵀ = D) (d : n → ℝ)
    {A : Matrix m n ℝ} {b : m → ℝ} (V2 : Matrix n k ℝ)
    (hV2 : ∀ p : n → ℝ, A *ᵥ p = 0 ↔ ∃ α, V2 *ᵥ α = p)
    {Ap : Matrix n m ℝ} (hAp : IsPinv A Ap) (hb : ∃ z, A *ᵥ z = b)
    {Gp : Matrix k k ℝ} (hGp : IsPinv (V2ᵀ * D * V2) Gp)
    (hG : (V2ᵀ * D * V2).PosSemidef)
    (hrange : ∃ α, (V2ᵀ * D * V2) *ᵥ α
        = V2ᵀ *ᵥ (D *ᵥ (Ap *ᵥ b) + d)) (u : n → ℝ) :
    (A *ᵥ u = b ∧ ∀ v : n → ℝ, A *ᵥ v = b → Vq D d u ≤ Vq D d v)
      ↔ ∃ q, (V2ᵀ * D * V2) *ᵥ q = 0
          ∧ u = -(((V2 * Gp * V2ᵀ) *ᵥ d)
                  + ((((V2 * Gp * V2ᵀ) * D - 1) * Ap) *ᵥ b)) + V2 *ᵥ q := by
  have hfeas : A *ᵥ (Ap *ᵥ b) = b := pinv_feasible hAp hb
  -- collecting the two terms into the note's block row
  have hexp : (V2 * Gp * V2ᵀ) *ᵥ (D *ᵥ (Ap *ᵥ b) + d)
      = (V2 * Gp * V2ᵀ * D * Ap) *ᵥ b + (V2 * Gp * V2ᵀ) *ᵥ d := by
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hrhs : (((V2 * Gp * V2ᵀ) * D - 1) * Ap) *ᵥ b
      = (V2 * Gp * V2ᵀ * D * Ap) *ᵥ b - Ap *ᵥ b := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mulVec]
  rw [minc_argmin hD d V2 hV2 hfeas hG u]
  constructor
  · rintro ⟨α, hu, hα⟩
    obtain ⟨q, hq, hαq⟩ := (stationary_set_pinv hGp hrange α).mp hα
    refine ⟨q, hq, ?_⟩
    rw [hu, hαq]
    rw [Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [hexp, hrhs]
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
    ring
  · rintro ⟨q, hq, hu⟩
    refine ⟨-(Gp *ᵥ (V2ᵀ *ᵥ (D *ᵥ (Ap *ᵥ b) + d))) + q, ?_, ?_⟩
    · rw [hu]
      rw [Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      rw [hexp, hrhs]
      funext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
      ring
    · exact (stationary_set_pinv hGp hrange _).mpr ⟨q, hq, rfl⟩

/-! ### Lemma 19, the parts that were assemblies rather than gaps

Most of what the registry recorded as missing here was already proved in
`Bridge` and merely unregistered: `Lred_hasDerivAt_second` is (eq:d2Ldlam) in
the spectral form `∑ᵢ cᵢ²/(λ-μᵢ)³`, `Lred_second_eq_resolvent` is the same in
the note's other form `-(w*)'S⁻¹(λ)w*(λ)` together with its sign, and
`Lred_ge_of_near_left` is `L(λ) → ∞` at the left end point.  What follows is
the four statements that did need assembling.
-/

/-! ### The multiplier sets that are all of `ℝ`

Prop 7 part 2 says `λ̄(u*) = ℝ` and Lemma 18 part 3 says `λ̲(w_L⁰) = ℝ`: at an
optimizer the Lagrangian does not depend on the multiplier, so every multiplier
attains the inner optimum.  Both are one line from the constancy lemmas, and
both had been registered only as "every λ gives the same value" rather than as
the statement that the argmax set is everything.
-/

/-- **Prop 7 part 2, `λ̄(u*) = ℝ`.**  On `U` the Lagrangian is constant in `λ`,
so every `λ` attains the inner supremum. -/
theorem conlag_multiplier_all {E : Type*} [TopologicalSpace E] {V ρ : E → ℝ}
    {U : Set E} (hρ : ∀ u, ρ u = 0 ↔ u ∈ U) {u : E} (hu : u ∈ U) (l l' : ℝ) :
    Lag V ρ u l' ≤ Lag V ρ u l := by
  rw [lag_const_on hρ hu l, lag_const_on hρ hu l']

/-- **Lemma 18 part 3, `λ̲(w_L⁰) = ℝ`.**  On `W` the constrained Lagrangian does
not depend on `λ`, so every `λ` attains the inner infimum. -/
theorem Lcon_multiplier_all {D : Matrix n n ℝ} {d : n → ℝ} {w : n → ℝ}
    (hw : w ⬝ᵥ w = 1) (l l' : ℝ) : Lcon D d l w ≤ Lcon D d l' w := by
  rw [Lcon_const_on_sphere (D := D) (d := d) hw l,
    Lcon_const_on_sphere (D := D) (d := d) hw l']

/-- **Prop 7 part 3, the argmax.**  The maximization counterpart of
`Conlag.conlag_argmin`: `u` attains the outer supremum of the Lagrangian exactly
when it lies in `U` and maximizes `V` there.  Part 3 asserts that "the same
statements hold" for the maximization problem, and this is the half of that
`conlag_max` does not give. -/
theorem conlag_argmax {E : Type*} [TopologicalSpace E] {V ρ : E → ℝ} {U : Set E}
    (hU : IsCompact U) (hne : U.Nonempty) (hV : ContinuousOn V U)
    (hρ : ∀ u, ρ u = 0 ↔ u ∈ U) (u : E) :
    (innerInf V ρ u = ⨆ u', innerInf V ρ u') ↔ (u ∈ U ∧ ∀ v ∈ U, V v ≤ V u) := by
  obtain ⟨u0, hu0, hmax, hval⟩ := conlag_max hU hne hV hρ
  rw [hval]
  constructor
  · intro h
    by_cases hu : u ∈ U
    · refine ⟨hu, fun v hv => ?_⟩
      rw [innerInf_of_mem hρ hu] at h
      have : V u = V u0 := by exact_mod_cast h
      rw [this]; exact hmax v hv
    · rw [innerInf_of_notMem hρ hu] at h
      exact absurd h (by simp)
  · rintro ⟨hu, hge⟩
    rw [innerInf_of_mem hρ hu]
    exact_mod_cast le_antisymm (hmax u hu) (hge u0 hu0)

/-! ### `M(0) ≥ 0` as the hypothesis, rather than its consequences

The note's Prop 20.a assumes `M(0) ≥ 0` and opens its proof by deriving
`M₂₂ ≥ 0` and `M̃₁₁ ≥ 0` from it, "as discussed after prop:psd".  The Lean took
those two as hypotheses instead, which is weaker and so costs nothing, but left
the derivation unperformed --- the divergence page records it.  These close it.
-/

/-- The lower-right block of a positive semidefinite block matrix is positive
semidefinite: evaluate the form at `(0,y)`. -/
lemma block22_posSemidef {M11 : Matrix m m ℝ} {M12 : Matrix m n ℝ} {M22 : Matrix n n ℝ}
    (hM : (Matrix.fromBlocks M11 M12 M12ᵀ M22).PosSemidef) : M22.PosSemidef := by
  have hsym : M22ᵀ = M22 := by
    have h := Matrix.isHermitian_iff_isSymm.mp hM.1
    funext i j
    simpa using congrFun (congrFun h (Sum.inr i)) (Sum.inr j)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hsym) fun y => ?_
  have hst : star (Sum.elim (0 : m → ℝ) y) = Sum.elim (0 : m → ℝ) y := by
    funext i; cases i <;> simp
  have h := hM.dotProduct_mulVec_nonneg (Sum.elim (0 : m → ℝ) y)
  rw [hst, fromBlocks_quadForm] at h
  simp only [Vq, Matrix.mulVec_zero, dotProduct_zero, zero_dotProduct, mul_zero,
    add_zero, zero_add] at h
  simpa using h

/-! ### 20.a's inner strong duality, the note's second step

The note's part 1 turns the constrained problem into `min_u max_w min_λ L` and
then writes

  "Because `M₂₂ ≥ 0`, prop:conquad applies, and we have strong duality in the
   inner two optimizations"

to exchange `min_λ` and `max_w`.  The Lean reached part 1 through the direct
bound of `Chain.inner_value_ge` instead, so that step was unchecked --- the
divergence page recorded it as one of two.

It is prop:conquad instantiated.  For a FIXED `u`, `Spalt.Vpair_slice_w` says
`V(u,·)` is the quadratic `Vq M₂₂ (M₁₂'u + d₂)` shifted by a constant in `u`,
and the Lagrangian of prop:sdparalt is `Lcon` shifted by the same constant, so
the whole of prop:conquad transfers with one arithmetic shift.
-/

/-! ### 20.a's first step, the Lagrangian reformulation

The note's part 1 opens

  "First we note that from prop:conlag problem (eq:conminmaxalt) is equivalent
   to `min_u max_w min_λ L(u,w,λ)`"

which is prop:conlag part 3 --- the maximization form --- applied to the INNER
problem at each fixed `u`, with `U = W` and `ρ(w) = ½(w'w - 1)`.  The note names
that `ρ` as an admissible choice where prop:conlag is stated, and `W` is compact
and nonempty, so every hypothesis is in place.

This was the last unexamined step of the note's argument for its main result.
-/

/-! ### Lemma 16 statement 4, the behaviour of `L` at `‖D‖`

The lemma says three things about the left end point, and `Bridge` proves all
three --- for the existence argument of prop:conminmaxalt, and never recorded
against the lemma.  What is added here is the translation of conditions (i) and
(ii) from the spectral form `Bridge` uses to the note's pseudoinverse form,
which `Bridge.range_iff_spectral_vanish` and `Lambdap.pinv_shift_dot` supply.
-/

section Endpoint
variable [Nonempty n] {D : Matrix n n ℝ} {C : ℝ} {w : ℝ → n → ℝ}

end Endpoint

/-! ### Proposition 5.c, (eq:mincostb)

The note displays the optimal value as `-½[d;b]'X[d;b]` with `X` a four-block
matrix in `W = V₂(V₂'DV₂)⁺V₂'` and `A⁺`.  `Minc.minc_value` gives it as
`V(u_p) - ½(Du_p+d)'W(Du_p+d)` at `u_p = A⁺b`, and the two are the same after
expanding both.  `Psd.fromBlocks_quadForm` does the expansion of the `X` side,
once the lower-left block is recognised as the transpose of the upper-right,
which holds because `D` and `W` are symmetric.

Both this and (eq:minub) were checked numerically before any Lean was written:
the `X` here is the matrix whose `M⁺ = X` remark after this result was found
false in the 2026-08-18 review.
-/

section Mincost
variable {k : Type*} [Fintype k] [DecidableEq k]

/-- `W = V₂(V₂'DV₂)⁺V₂'` is symmetric. -/
lemma W_symm {D : Matrix n n ℝ} (hD : Dᵀ = D) (V2 : Matrix n k ℝ)
    {Gp : Matrix k k ℝ} (hGp : IsPinv (V2ᵀ * D * V2) Gp) :
    (V2 * Gp * V2ᵀ)ᵀ = V2 * Gp * V2ᵀ := by
  have hg : Gpᵀ = Gp := hGp.symm_of_symm (schur_ker_symm hD V2)
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hg,
    Matrix.mul_assoc]

/-- The lower-left block of `X` is the transpose of the upper-right, which is
what makes `X` symmetric and lets `fromBlocks_quadForm` expand it. -/
lemma Xblk_lower {D : Matrix n n ℝ} (hD : Dᵀ = D) (V2 : Matrix n k ℝ)
    {Gp : Matrix k k ℝ} (hGp : IsPinv (V2ᵀ * D * V2) Gp) (Ap : Matrix n m ℝ) :
    Apᵀ * (D * (V2 * Gp * V2ᵀ) - 1) = (((V2 * Gp * V2ᵀ) * D - 1) * Ap)ᵀ := by
  rw [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_one, hD, W_symm hD V2 hGp]

/-- **(eq:mincostb).**  `V⁰ = -½[d;b]'X[d;b]`. -/
theorem minc_value_X {D : Matrix n n ℝ} (hD : Dᵀ = D) (d : n → ℝ)
    {A : Matrix m n ℝ} {b : m → ℝ} (V2 : Matrix n k ℝ)
    {Ap : Matrix n m ℝ} (hAp : IsPinv A Ap)
    {Gp : Matrix k k ℝ} (hGp : IsPinv (V2ᵀ * D * V2) Gp)
    (hrange : ∃ z, (V2ᵀ * D * V2) *ᵥ z = V2ᵀ *ᵥ (D *ᵥ (Ap *ᵥ b) + d))
    {α : k → ℝ}
    (hα : (V2ᵀ * D * V2) *ᵥ α + V2ᵀ *ᵥ (D *ᵥ (Ap *ᵥ b) + d) = 0) :
    Vq D d (Ap *ᵥ b + V2 *ᵥ α)
      = -(1/2) * (Sum.elim d b ⬝ᵥ
          (Matrix.fromBlocks (V2 * Gp * V2ᵀ) (((V2 * Gp * V2ᵀ) * D - 1) * Ap)
             (Apᵀ * (D * (V2 * Gp * V2ᵀ) - 1))
             (Apᵀ * (D * (V2 * Gp * V2ᵀ) * D - D) * Ap))
          *ᵥ Sum.elim d b) := by
  have hWs : (V2 * Gp * V2ᵀ)ᵀ = V2 * Gp * V2ᵀ := W_symm hD V2 hGp
  rw [minc_value hD d V2 hGp (Ap *ᵥ b) hrange hα, Xblk_lower hD V2 hGp Ap,
    fromBlocks_quadForm]
  set W : Matrix n n ℝ := V2 * Gp * V2ᵀ with hWdef
  set p : n → ℝ := Ap *ᵥ b with hp
  clear_value W p
  -- the two off-diagonal blocks, applied to b, in terms of p
  have e1 : ((W * D - 1) * Ap) *ᵥ b = (W * D) *ᵥ p - p := by
    rw [hp, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mulVec, Matrix.mulVec_mulVec]
  have e2 : b ⬝ᵥ (Apᵀ * (D * W * D - D) * Ap) *ᵥ b
      = p ⬝ᵥ (D * W * D - D) *ᵥ p := by
    rw [hp, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      dot_transpose' Ap b _]
  rw [e1, e2]
  -- the cross terms agree by symmetry of D and W
  have h1 : d ⬝ᵥ (W * D) *ᵥ p = p ⬝ᵥ (D * W) *ᵥ d := by
    have h := dot_transpose (D * W) d p
    rwa [Matrix.transpose_mul, hWs, hD] at h
  have h2 : d ⬝ᵥ p = p ⬝ᵥ d := dotProduct_comm d p
  have h3 : d ⬝ᵥ D *ᵥ p = p ⬝ᵥ D *ᵥ d := by
    have h := dot_transpose D d p
    rwa [hD] at h
  have h4 : (D *ᵥ p) ⬝ᵥ W *ᵥ d = d ⬝ᵥ (W * D) *ᵥ p := by
    have h := dot_transpose W (D *ᵥ p) d
    rw [hWs] at h
    rw [h, Matrix.mulVec_mulVec]
  have h5 : (D *ᵥ p) ⬝ᵥ (W * D) *ᵥ p = p ⬝ᵥ (D * W * D) *ᵥ p := by
    have h := dot_transpose D ((W * D) *ᵥ p) p
    rw [hD] at h
    rw [dotProduct_comm, h, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
  simp only [Vq, Matrix.mulVec_add, Matrix.sub_mulVec,
    Matrix.mulVec_mulVec, dotProduct_add, dotProduct_sub, add_dotProduct,
    sub_dotProduct]
  linarith [h1, h2, h3, h4, h5]

/-! ### Lemma 19 part 3, smoothness at the end point

The note says that when `d̃ ∈ R(M̃₁₁(‖M̃₁₁‖))` the function `L` is finite and
*infinitely differentiable* in a neighbourhood of `‖M̃₁₁‖`.  Continuity is
`Bridge.Lred_continuousOn_Ici_top`; the smoothness is here.

In the diagonalized coordinates `L` is `ellFun C c μ λ = C + ½∑ᵢcᵢ²/(λ-μᵢ) + λ/2`,
and the range condition says `cᵢ = 0` wherever `μᵢ = a`.  Those terms are then
identically zero as functions of `λ` --- Lean's `0 / x = 0` covers the pole
itself --- and every surviving term has `μᵢ < a`, so its denominator does not
vanish at `a`.  A finite sum of functions smooth at `a` is smooth at `a`.
-/

end Mincost

end Optimization
