import Mathlib
import RawLeans.Matrix.Pseudoinverse
import RawLeans.Optimization.QuadraticMin
import RawLeans.Optimization.Lagrangian
import RawLeans.Optimization.QuadMinSemidef
import RawLeans.Optimization.Saddle
import RawLeans.Optimization.TrustRegion.Sdparalt
import RawLeans.Optimization.TrustRegion.Spalt
set_option linter.style.header false

namespace Optimization

/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/

/-
Proposition 15 (`prop:conquad`, "Constrained quadratic optimization").

Scope, corrected 2026-08-30 (the previous note here understated what is
covered).  Done: the existence half; the identification of the note's Lagrangian
`L(w,λ) = V(w) - ½λ(w'w-1)` with the general Lagrangian of prop:conlag; strong
duality both outside the hard case (`conquad_strong_duality_of_nonhard`) and in
it (`conquad_strong_duality_hard`); and one direction of the pencil
characterization of `λ_P`, that a root of the secular equation above the
spectrum is a real eigenvalue of `P = [D I; dd' D]`
(`pencil_eigenvalue_of_secular`).

NOT done: the converse pencil direction, that `λ_P` is the LARGEST real
eigenvalue of `P` (lem:dLquad statement 2), and (eq:dLsol) (statement 3); and
the dual problem (eq:minmaxcon).  None of these is load bearing for prop 20.a,
which cites prop:conquad only for strong duality, and
`conquad_strong_duality_of_nonhard` reaches that with no eigenvalue of `P`
anywhere.
-/

open Matrix Set

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The constraint set `W = {w | w'w = 1}`. -/
def Wsph (n : Type*) [Fintype n] : Set (n → ℝ) := {w | w ⬝ᵥ w = 1}

lemma continuous_dot_self : Continuous fun w : n → ℝ => w ⬝ᵥ w := by
  simp only [dotProduct]
  exact continuous_finset_sum _ fun i _ => (continuous_apply i).mul (continuous_apply i)

lemma continuous_dotProduct_mulVec (M : Matrix n n ℝ) :
    Continuous fun u : n → ℝ => u ⬝ᵥ M *ᵥ u := by
  simp only [dotProduct, mulVec]
  exact continuous_finset_sum _ fun i _ =>
    (continuous_apply i).mul (continuous_finset_sum _ fun j _ =>
      continuous_const.mul (continuous_apply j))

lemma continuous_Vq (D : Matrix n n ℝ) (d : n → ℝ) : Continuous (Vq D d) := by
  have hV : Vq D d = fun u : n → ℝ => (1/2) * (u ⬝ᵥ D *ᵥ u) + u ⬝ᵥ d := rfl
  rw [hV]
  exact (continuous_const.mul (continuous_dotProduct_mulVec D)).add
    (continuous_finset_sum _ fun i _ => (continuous_apply i).mul continuous_const)

lemma isCompact_Wsph : IsCompact (Wsph n) := by
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : n → ℝ) 1) ?_ ?_
  · exact isClosed_eq continuous_dot_self continuous_const
  · intro w hw
    simp only [Wsph, mem_setOf_eq] at hw
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hle : w i * w i ≤ 1 := by
      rw [← hw, dotProduct]
      exact Finset.single_le_sum (f := fun j => w j * w j) (fun j _ => mul_self_nonneg (w j))
        (Finset.mem_univ i)
    have h1 : |w i| ^ 2 ≤ 1 := by rw [sq_abs, pow_two]; exact hle
    rw [Real.norm_eq_abs]
    nlinarith [abs_nonneg (w i), h1]

lemma nonempty_Wsph [Nonempty n] : (Wsph n).Nonempty := by
  classical
  obtain ⟨i⟩ := ‹Nonempty n›
  refine ⟨Pi.single i 1, ?_⟩
  simp [Wsph, dotProduct, Pi.single_apply, Finset.sum_ite_eq']

/-- `ρ(w) = ½(w'w - 1)` vanishes exactly on `W`. -/
lemma rho_eq_zero_iff (w : n → ℝ) :
    (1/2 : ℝ) * (w ⬝ᵥ w - 1) = 0 ↔ w ∈ Wsph n := by
  simp only [Wsph, mem_setOf_eq]
  constructor
  · intro h; linarith [h]
  · intro h; rw [h]; ring

/-- The note's Lagrangian is the general Lagrangian of prop:conlag with
`ρ(w) = ½(w'w-1)`. -/
lemma Lag_eq (D : Matrix n n ℝ) (d : n → ℝ) (w : n → ℝ) (lam : ℝ) :
    Lag (Vq D d) (fun x => (1/2) * (x ⬝ᵥ x - 1)) w lam
      = (1/2) * (w ⬝ᵥ D *ᵥ w) + w ⬝ᵥ d - (1/2) * lam * (w ⬝ᵥ w - 1) := by
  simp only [Lag, Vq]; ring

/-- **Proposition 15, existence and the Lagrangian reformulation.**  The
constrained maximum over `W` exists, and equals the value of the unconstrained
`max_w min_λ L` problem.  This is prop:conlag applied with the sphere as the
constraint set. -/
theorem conquad_exists [Nonempty n] (D : Matrix n n ℝ) (d : n → ℝ) :
    ∃ w0 ∈ Wsph n, (∀ w ∈ Wsph n, Vq D d w ≤ Vq D d w0)
      ∧ (⨆ w, innerInf (Vq D d) (fun x => (1/2) * (x ⬝ᵥ x - 1)) w) = (Vq D d w0 : EReal) :=
  conlag_max isCompact_Wsph nonempty_Wsph (continuous_Vq D d).continuousOn
    (fun w => rho_eq_zero_iff w)

/-! ### Strong duality without the pencil

What prop:conminmaxalt cites prop:conquad for is part 2, strong duality between
`max_w min_λ L` and `min_λ max_w L`.  That does not need the characterization of
`λ_P` as an eigenvalue of `P = [D I; dd' D]`: it is enough that SOME `(λ*, w*)`
satisfies

    D - λ*I ≤ 0        (D - λ*I)w* + d = 0        w*'w* = 1

for then `(λ*, w*)` is a saddle point of `L` and prop:saddle applies.  The
eigenvalue is only a way of computing `λ*`.
-/

/-- `(λ • 1) *ᵥ w = λ • w`, so the shifted quadratic form is `w'Dw - λw'w`. -/
lemma dot_shift (D : Matrix n n ℝ) (lam : ℝ) (w : n → ℝ) :
    w ⬝ᵥ (D - lam • (1 : Matrix n n ℝ)) *ᵥ w = w ⬝ᵥ D *ᵥ w - lam * (w ⬝ᵥ w) := by
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul]

/-- The Lagrangian, as a function of `λ` first so that it matches `IsSaddle`,
whose first argument is the minimizing one. -/
noncomputable def Lcon (D : Matrix n n ℝ) (d : n → ℝ) (lam : ℝ) (w : n → ℝ) : ℝ :=
  Lag (Vq D d) (fun x => (1/2) * (x ⬝ᵥ x - 1)) w lam

lemma Lcon_eq (D : Matrix n n ℝ) (d : n → ℝ) (lam : ℝ) (w : n → ℝ) :
    Lcon D d lam w = Vq (D - lam • (1 : Matrix n n ℝ)) d w + lam / 2 := by
  simp only [Lcon, Lag, Vq, dot_shift]
  ring

/-- **Prop 15 part 2, the saddle point.**  Any `(λ*, w*)` meeting the three
conditions is a saddle point of `L`, hence gives strong duality by prop:saddle.
No eigenvalue of the pencil is needed. -/
theorem conquad_saddle (D : Matrix n n ℝ) (d : n → ℝ) (hD : Dᵀ = D) (lam : ℝ)
    (hneg : (-(D - lam • (1 : Matrix n n ℝ))).PosSemidef)
    (ws : n → ℝ) (hstat : (D - lam • (1 : Matrix n n ℝ)) *ᵥ ws + d = 0)
    (hnorm : ws ⬝ᵥ ws = 1) :
    IsSaddle (Lcon D d) univ univ lam ws := by
  have hSsym : (D - lam • (1 : Matrix n n ℝ))ᵀ = D - lam • (1 : Matrix n n ℝ) := by
    rw [Matrix.transpose_sub, hD, Matrix.transpose_smul, Matrix.transpose_one]
  constructor
  · -- `w*` maximizes `L(λ*, ·)`
    intro w _
    rw [Lcon_eq, Lcon_eq]
    have := (quadmax_argmax hSsym hneg ws).mpr hstat
    linarith [this w]
  · -- `L(·, w*)` is constant in `λ`, since `w*'w* = 1`
    intro l _
    have hconst : ∀ x : ℝ, Lcon D d x ws = Vq D d ws := by
      intro x
      simp only [Lcon, Lag, hnorm]
      ring
    rw [hconst, hconst]

/-! ### Existence of `λ*`: the secular equation

Diagonalizing `D = QΛQ'` and writing `c = Q'd`, the stationarity condition
`(D - λI)w + d = 0` gives `w(λ) = Q diag(1/(λ-μᵢ)) c` for `λ` above every
eigenvalue, so `w(λ)'w(λ) = ∑ᵢ cᵢ²/(λ-μᵢ)²`, and the remaining condition
`w'w = 1` is the secular equation

    ∑ᵢ cᵢ²/(λ - μᵢ)² = 1

Below is the scalar existence result for that equation, in the case where `c`
does not vanish at the largest eigenvalue.  (When it does, the equation may have
no root above `‖D‖` and the optimum sits at `λ = ‖D‖` with `w*` chosen in the
null space -- the *hard case*, part 6 of prop:conquad, not treated here.) -/

theorem secular_root {ι : Type*} [Fintype ι] (c μ : ι → ℝ) (a : ℝ)
    (hμ : ∀ i, μ i ≤ a) {j : ι} (hj : μ j = a) (hcj : c j ≠ 0) :
    ∃ lam, a < lam ∧ (∑ i, (c i) ^ 2 / (lam - μ i) ^ 2) = 1 := by
  set K : ℝ := ∑ i, (c i) ^ 2 with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun i _ => sq_nonneg (c i)
  set lam1 : ℝ := a + |c j| / 2 with hlam1
  set lam2 : ℝ := a + Real.sqrt K + 1 with hlam2
  have hcj0 : 0 < |c j| := abs_pos.mpr hcj
  have h1a : a < lam1 := by rw [hlam1]; linarith
  have hsq : |c j| ≤ Real.sqrt K := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by
      rw [hK]
      exact Finset.single_le_sum (f := fun i => (c i) ^ 2) (fun i _ => sq_nonneg (c i))
        (Finset.mem_univ j))
  have h12 : lam1 ≤ lam2 := by rw [hlam1, hlam2]; linarith
  -- continuity on the interval
  have hpos : ∀ lam ∈ Icc lam1 lam2, ∀ i, 0 < lam - μ i := by
    intro lam hlam i
    have : a < lam := lt_of_lt_of_le h1a hlam.1
    linarith [hμ i]
  have hcont : ContinuousOn (fun lam => ∑ i, (c i) ^ 2 / (lam - μ i) ^ 2) (Icc lam1 lam2) := by
    refine continuousOn_finset_sum _ fun i _ => ?_
    refine ContinuousOn.div continuousOn_const
      ((continuousOn_id.sub continuousOn_const).pow 2) fun lam hlam => ?_
    exact pow_ne_zero 2 (ne_of_gt (hpos lam hlam i))
  -- the value at the left end point is at least 1
  have hleft : 1 ≤ ∑ i, (c i) ^ 2 / (lam1 - μ i) ^ 2 := by
    have hterm : (4 : ℝ) ≤ (c j) ^ 2 / (lam1 - μ j) ^ 2 := by
      rw [hj, hlam1]
      have hd : a + |c j| / 2 - a = |c j| / 2 := by ring
      rw [hd, div_pow, sq_abs]
      have hne : (c j) ^ 2 ≠ 0 := pow_ne_zero 2 hcj
      have hval : (c j) ^ 2 / ((c j) ^ 2 / 2 ^ 2) = 4 := by field_simp; norm_num
      rw [hval]
    have hrest : (c j) ^ 2 / (lam1 - μ j) ^ 2 ≤ ∑ i, (c i) ^ 2 / (lam1 - μ i) ^ 2 :=
      Finset.single_le_sum (f := fun i => (c i) ^ 2 / (lam1 - μ i) ^ 2)
        (fun i _ => by positivity) (Finset.mem_univ j)
    linarith
  -- the value at the right end point is at most 1
  have hright : (∑ i, (c i) ^ 2 / (lam2 - μ i) ^ 2) ≤ 1 := by
    have hbd : ∀ i, (c i) ^ 2 / (lam2 - μ i) ^ 2 ≤ (c i) ^ 2 / (Real.sqrt K + 1) ^ 2 := by
      intro i
      have h1 : (0:ℝ) < Real.sqrt K + 1 := by positivity
      have h2 : Real.sqrt K + 1 ≤ lam2 - μ i := by
        rw [hlam2]; linarith [hμ i]
      gcongr
    calc ∑ i, (c i) ^ 2 / (lam2 - μ i) ^ 2
        ≤ ∑ i, (c i) ^ 2 / (Real.sqrt K + 1) ^ 2 := Finset.sum_le_sum fun i _ => hbd i
      _ = K / (Real.sqrt K + 1) ^ 2 := by rw [← Finset.sum_div, ← hK]
      _ ≤ 1 := by
          rw [div_le_one (by positivity)]
          nlinarith [Real.sq_sqrt hK0, Real.sqrt_nonneg K]
  -- intermediate value
  obtain ⟨lam, hlammem, hlameq⟩ := intermediate_value_Icc' h12 hcont ⟨hright, hleft⟩
  exact ⟨lam, lt_of_lt_of_le h1a hlammem.1, hlameq⟩

/-! ### The diagonalization bridge

Joining `secular_root` to `conquad_saddle`: for `λ` above every eigenvalue of
`D`, the stationarity equation has a solution whose squared norm is exactly the
sum appearing in the secular equation. -/

theorem exists_stationary_of_gt_eigenvalues {D : Matrix n n ℝ} (hD : D.IsHermitian)
    (d : n → ℝ) (lam : ℝ) (hlam : ∀ i, hD.eigenvalues i < lam) :
    ∃ w : n → ℝ, (D - lam • (1 : Matrix n n ℝ)) *ᵥ w + d = 0
      ∧ w ⬝ᵥ w = ∑ i, (((hD.eigenvectorUnitary : Matrix n n ℝ)ᵀ *ᵥ d) i) ^ 2
                        / (lam - hD.eigenvalues i) ^ 2
      ∧ d ⬝ᵥ w = ∑ i, (((hD.eigenvectorUnitary : Matrix n n ℝ)ᵀ *ᵥ d) i) ^ 2
                        / (lam - hD.eigenvalues i) := by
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
  set z : n → ℝ := fun i => c i / (lam - μ i) with hz
  have hne : ∀ i, lam - μ i ≠ 0 := fun i => ne_of_gt (by linarith [hlam i])
  refine ⟨U *ᵥ z, ?_, ?_, ?_⟩
  · -- stationarity
    have hDw : D *ᵥ (U *ᵥ z) = U *ᵥ (fun i => μ i * z i) := by
      rw [hspec, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hsu,
        Matrix.mul_one, ← Matrix.mulVec_mulVec]
      congr 1
      funext i
      exact Matrix.mulVec_diagonal μ z i
    have hlw : (lam • (1 : Matrix n n ℝ)) *ᵥ (U *ᵥ z) = U *ᵥ (fun i => lam * z i) := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_smul]
      congr 1
    have hUc : U *ᵥ c = d := by
      rw [hc, Matrix.mulVec_mulVec, ← hUt, hus, Matrix.one_mulVec]
    rw [Matrix.sub_mulVec, hDw, hlw, ← Matrix.mulVec_sub, ← hUc, ← Matrix.mulVec_add]
    have hzero : (fun i => μ i * z i) - (fun i => lam * z i) + c = 0 := by
      funext i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply, hz]
      have hi : lam - μ i ≠ 0 := hne i
      have key : (lam - μ i) * (c i / (lam - μ i)) = c i := by field_simp
      rw [show μ i * (c i / (lam - μ i)) - lam * (c i / (lam - μ i))
        = -((lam - μ i) * (c i / (lam - μ i))) from by ring, key]
      ring
    rw [hzero, Matrix.mulVec_zero]
  · -- the squared norm
    have horth : (U *ᵥ z) ⬝ᵥ (U *ᵥ z) = z ⬝ᵥ z := by
      rw [← dot_transpose' U z (U *ᵥ z), Matrix.mulVec_mulVec, ← hUt, hsu, Matrix.one_mulVec]
    rw [horth, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hz]
    rw [div_mul_div_comm, ← pow_two, ← pow_two]
  · -- the linear form `⟨d, w⟩`, which (eq:Lreduced) needs
    have hlin : d ⬝ᵥ (U *ᵥ z) = c ⬝ᵥ z := by
      rw [dotProduct_comm, ← dot_transpose' U z d, ← hc, dotProduct_comm]
    rw [hlin, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hz]
    field_simp

/-- Above the spectrum the shifted matrix is negative semidefinite. -/
theorem shift_nonpos_of_ge_eigenvalues {D : Matrix n n ℝ} (hD : D.IsHermitian)
    (lam : ℝ) (hlam : ∀ i, hD.eigenvalues i ≤ lam) :
    (-(D - lam • (1 : Matrix n n ℝ))).PosSemidef := by
  set U : Matrix n n ℝ := (hD.eigenvectorUnitary : Matrix n n ℝ) with hU
  set μ : n → ℝ := hD.eigenvalues with hmu
  have hUt : star U = Uᵀ := by
    simp [hU, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hus : U * star U = 1 := Unitary.coe_mul_star_self _
  have hspec : D = U * diagonal μ * star U := by
    conv_lhs => rw [hD.spectral_theorem]
    simp [hU, hmu, Unitary.conjStarAlgAut_apply]
  have hDsym : Dᵀ = D := Matrix.isHermitian_iff_isSymm.mp hD
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (show (-(D - lam • (1 : Matrix n n ℝ)))ᵀ = _ by
      rw [Matrix.transpose_neg, Matrix.transpose_sub, hDsym, Matrix.transpose_smul,
        Matrix.transpose_one])) fun x => ?_
  simp only [star_trivial, neg_mulVec, dotProduct_neg, dot_shift]
  set y : n → ℝ := Uᵀ *ᵥ x with hy
  have husT : U * Uᵀ = 1 := by rw [← hUt]; exact hus
  have hq : x ⬝ᵥ D *ᵥ x = ∑ i, μ i * (y i) ^ 2 := by
    have h1 : x ⬝ᵥ D *ᵥ x = (Uᵀ *ᵥ x) ⬝ᵥ (diagonal μ *ᵥ (Uᵀ *ᵥ x)) := by
      rw [hspec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUt]
      exact dot_transpose' Uᵀ x _
    rw [h1, ← hy, dotProduct]
    exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mulVec_diagonal]; ring
  have hn : x ⬝ᵥ x = ∑ i, (y i) ^ 2 := by
    have hyy : (Uᵀ *ᵥ x) ⬝ᵥ (Uᵀ *ᵥ x) = x ⬝ᵥ x := by
      rw [← dot_transpose' Uᵀ x (Uᵀ *ᵥ x), Matrix.mulVec_mulVec,
        Matrix.transpose_transpose, husT, Matrix.one_mulVec]
    rw [← hyy, ← hy, dotProduct]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hle : ∑ i, μ i * (y i) ^ 2 ≤ lam * ∑ i, (y i) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hlam i) (sq_nonneg (y i))
  rw [hq, hn]
  linarith

/-- **Prop 15 part 2, strong duality, outside the hard case.**  If the
transformed data `c = Q'd` does not vanish at a largest eigenvalue of `D`, then
a saddle point of `L` exists, so prop:saddle gives strong duality between
`max_w min_λ L` and `min_λ max_w L`.

Chain: the secular equation has a root above the spectrum (`secular_root`); at
that root the stationarity equation has a solution of unit norm
(`exists_stationary_of_gt_eigenvalues`); the shifted matrix is negative
semidefinite there (`shift_nonpos_of_ge_eigenvalues`); so the three conditions
of `conquad_saddle` hold.  No eigenvalue of the pencil `P` appears anywhere. -/
theorem conquad_strong_duality_of_nonhard {D : Matrix n n ℝ}
    (hD : D.IsHermitian) (d : n → ℝ)
    (hnh : ∃ j, (∀ i, hD.eigenvalues i ≤ hD.eigenvalues j)
              ∧ (((hD.eigenvectorUnitary : Matrix n n ℝ)ᵀ *ᵥ d) j ≠ 0)) :
    ∃ lam ws, IsSaddle (Lcon D d) univ univ lam ws := by
  obtain ⟨j, hjmax, hcj⟩ := hnh
  obtain ⟨lam, hlam, hsec⟩ :=
    secular_root ((hD.eigenvectorUnitary : Matrix n n ℝ)ᵀ *ᵥ d) hD.eigenvalues
      (hD.eigenvalues j) hjmax rfl hcj
  have hlt : ∀ i, hD.eigenvalues i < lam := fun i => lt_of_le_of_lt (hjmax i) hlam
  obtain ⟨w, hstat, hnorm, -⟩ := exists_stationary_of_gt_eigenvalues hD d lam hlt
  refine ⟨lam, w, conquad_saddle D d (Matrix.isHermitian_iff_isSymm.mp hD) lam
    (shift_nonpos_of_ge_eigenvalues hD lam fun i => (hlt i).le) w hstat ?_⟩
  rw [hnorm]; exact hsec

/-! ### Lemma 17 (`lem:SPlag`), step 1

Steps 2 and 3 of the note's proof of lem:SPlag -- that `L(w*,·)` is constant and
that `w*` maximizes `L(·,λ*)` -- are `conquad_saddle` above.  What remains is
step 1: that the displayed `w*` is nonempty and has unit norm.  The `λ_P = ‖D‖`
branch is the interesting one, and is done here; the identification of `λ_P` and
the bound `‖(D-‖D‖I)⁺d‖ ≤ 1` come from lem:dLquad, which is not formalized, so
they are taken as hypotheses. -/

/-- The pseudoinverse solution is orthogonal to `N(S)`, using Penrose 4. -/
lemma pinv_dot_null {S P : Matrix n n ℝ} (hP : IsPinv S P) {d q : n → ℝ}
    (hd : ∃ z, S *ᵥ z = d) (hq : S *ᵥ q = 0) : (P *ᵥ d) ⬝ᵥ q = 0 := by
  obtain ⟨z, rfl⟩ := hd
  rw [Matrix.mulVec_mulVec, ← dot_transpose' (P * S) z q, hP.xa_symm,
    ← Matrix.mulVec_mulVec, hq, Matrix.mulVec_zero, dotProduct_zero]

/-- **Lemma 17, step 1, the `λ_P = ‖D‖` branch.**  When `d ∈ R(S)` and the
pseudoinverse solution has norm at most one, the affine set
`-S⁺d + N(S)` meets the unit sphere, and every such point is stationary. -/
theorem exists_unit_stationary {S P : Matrix n n ℝ} (hS : Sᵀ = S) (hP : IsPinv S P)
    (d : n → ℝ) (hd : ∃ z, S *ᵥ z = d)
    {nv : n → ℝ} (hnv : S *ᵥ nv = 0) (hnv1 : nv ⬝ᵥ nv = 1)
    (hle : (P *ᵥ d) ⬝ᵥ (P *ᵥ d) ≤ 1) :
    ∃ w, S *ᵥ w + d = 0 ∧ w ⬝ᵥ w = 1 := by
  set t : ℝ := Real.sqrt (1 - (P *ᵥ d) ⬝ᵥ (P *ᵥ d)) with ht
  have ht2 : t ^ 2 = 1 - (P *ᵥ d) ⬝ᵥ (P *ᵥ d) := Real.sq_sqrt (by linarith)
  refine ⟨-(P *ᵥ d) + t • nv, ?_, ?_⟩
  · -- stationarity: `S P d = d` because `d ∈ R(S)`
    obtain ⟨z, hz⟩ := hd
    have hSP : S *ᵥ (P *ᵥ d) = d := by
      have hl : S * P * S = S := hP.left
      rw [← hz, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hl]
    rw [mulVec_add, mulVec_neg, hSP, Matrix.mulVec_smul, hnv, smul_zero]
    abel
  · -- unit norm, by orthogonality
    have horth : (P *ᵥ d) ⬝ᵥ nv = 0 := pinv_dot_null hP hd hnv
    rw [add_dotProduct, dotProduct_add, dotProduct_add, neg_dotProduct, neg_dotProduct,
      dotProduct_neg, dotProduct_neg, smul_dotProduct, dotProduct_smul, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul, horth,
      dotProduct_comm nv (P *ᵥ d), horth, hnv1]
    have htt : t * t = t ^ 2 := by ring
    simp only [smul_eq_mul, mul_one, mul_zero, neg_zero, add_zero, zero_add, neg_neg]
    linarith [ht2, htt]

/-- **Lemma 17 (`lem:SPlag`), the `λ_P = ‖D‖` branch.**  Every point of
`(-(D-λI)⁺d + N(D-λI)) ∩ W` is a saddle point of `L`, and the set is nonempty.
Steps 2 and 3 of the note's proof are `conquad_saddle`; step 1 is
`exists_unit_stationary`. -/
theorem SPlag_saddle (D : Matrix n n ℝ) (d : n → ℝ) (hD : Dᵀ = D) (lam : ℝ)
    (hneg : (-(D - lam • (1 : Matrix n n ℝ))).PosSemidef)
    {P : Matrix n n ℝ} (hP : IsPinv (D - lam • (1 : Matrix n n ℝ)) P)
    (hd : ∃ z, (D - lam • (1 : Matrix n n ℝ)) *ᵥ z = d)
    {nv : n → ℝ} (hnv : (D - lam • (1 : Matrix n n ℝ)) *ᵥ nv = 0) (hnv1 : nv ⬝ᵥ nv = 1)
    (hle : (P *ᵥ d) ⬝ᵥ (P *ᵥ d) ≤ 1) :
    ∃ ws, IsSaddle (Lcon D d) univ univ lam ws := by
  have hSsym : (D - lam • (1 : Matrix n n ℝ))ᵀ = D - lam • (1 : Matrix n n ℝ) := by
    rw [Matrix.transpose_sub, hD, Matrix.transpose_smul, Matrix.transpose_one]
  obtain ⟨w, hstat, hnorm⟩ := exists_unit_stationary hSsym hP d hd hnv hnv1 hle
  exact ⟨w, conquad_saddle D d hD lam hneg w hstat hnorm⟩

/-! ### Lemma 16 (`lem:dLquad`), statement 1

Below the largest eigenvalue the inner maximum fails, so the outer minimization
may be restricted to `λ ≥ ‖D‖` without changing it.  This is also the converse
of `shift_nonpos_of_ge_eigenvalues` and supplies the norm threshold used
throughout prop:sdparalt. -/

/-- The `j`-th eigenvector, as a unit vector. -/
lemma spectral_eigenvector {D : Matrix n n ℝ} (hD : D.IsHermitian) (j : n) :
    D *ᵥ ((hD.eigenvectorUnitary : Matrix n n ℝ) *ᵥ Pi.single j 1)
        = hD.eigenvalues j • ((hD.eigenvectorUnitary : Matrix n n ℝ) *ᵥ Pi.single j 1)
      ∧ ((hD.eigenvectorUnitary : Matrix n n ℝ) *ᵥ Pi.single j 1)
          ⬝ᵥ ((hD.eigenvectorUnitary : Matrix n n ℝ) *ᵥ Pi.single j 1) = 1 := by
  set U : Matrix n n ℝ := (hD.eigenvectorUnitary : Matrix n n ℝ) with hU
  set μ : n → ℝ := hD.eigenvalues with hmu
  have hUt : star U = Uᵀ := by
    simp [hU, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hsu : star U * U = 1 := Unitary.coe_star_mul_self _
  have hspec : D = U * diagonal μ * star U := by
    conv_lhs => rw [hD.spectral_theorem]
    simp [hU, hmu, Unitary.conjStarAlgAut_apply]
  constructor
  · rw [hspec, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hsu,
      Matrix.mul_one, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul]
    congr 1
    funext i
    rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases h : i = j <;> simp [Pi.single_apply, h]
  · rw [← dot_transpose' U (Pi.single j 1) (U *ᵥ Pi.single j 1), Matrix.mulVec_mulVec,
      ← hUt, hsu, Matrix.one_mulVec]
    simp [dotProduct, Pi.single_apply]

/-- **Lemma 16, statement 1.**  For `λ` below the largest eigenvalue,
`max_w L(w,λ)` does not exist. -/
theorem no_max_of_lt_eigenvalue {D : Matrix n n ℝ} (hD : D.IsHermitian) (d : n → ℝ)
    {lam : ℝ} {j : n} (hlt : lam < hD.eigenvalues j) :
    ¬ ∃ w0 : n → ℝ, ∀ v, Vq (D - lam • (1 : Matrix n n ℝ)) d v
        ≤ Vq (D - lam • (1 : Matrix n n ℝ)) d w0 := by
  rintro ⟨w0, hmax⟩
  have hSsym : (D - lam • (1 : Matrix n n ℝ))ᵀ = D - lam • (1 : Matrix n n ℝ) := by
    rw [Matrix.transpose_sub, Matrix.isHermitian_iff_isSymm.mp hD, Matrix.transpose_smul,
      Matrix.transpose_one]
  have hneg := negSemidef_of_max hSsym hmax
  obtain ⟨hev, hnorm⟩ := spectral_eigenvector hD j
  set x : n → ℝ := (hD.eigenvectorUnitary : Matrix n n ℝ) *ᵥ Pi.single j 1 with hx
  have hval : x ⬝ᵥ (D - lam • (1 : Matrix n n ℝ)) *ᵥ x = hD.eigenvalues j - lam := by
    rw [dot_shift, hev, dotProduct_smul, smul_eq_mul, hnorm]
    ring
  have := hneg.dotProduct_mulVec_nonneg x
  simp only [star_trivial, neg_mulVec, dotProduct_neg, hval] at this
  linarith

/-! ### Lemma 16: where `λ_P` comes from

The pencil `P = [D I; dd' D]` and the secular equation are the same statement.
If `λ` is above the spectrum and solves `∑ᵢcᵢ²/(λ-μᵢ)² = 1`, then

    u = Q diag(1/(λ-μᵢ)²) c        v = λu - Du

is an eigenvector of `P` for `λ`.  The second block row works out *because* the
secular equation holds, since it forces `d'u = 1`.  So `λ_P` is the largest root
of the secular equation, and the eigenvalue formulation is a way of computing
it -- which is the Gander--Golub--von Matt observation. -/

/-- The spectral action of `D` in eigencoordinates. -/
lemma spectral_mulVec {D : Matrix n n ℝ} (hD : D.IsHermitian) (g : n → ℝ) :
    D *ᵥ ((hD.eigenvectorUnitary : Matrix n n ℝ) *ᵥ g)
      = (hD.eigenvectorUnitary : Matrix n n ℝ) *ᵥ (fun i => hD.eigenvalues i * g i) := by
  set U : Matrix n n ℝ := (hD.eigenvectorUnitary : Matrix n n ℝ) with hU
  set μ : n → ℝ := hD.eigenvalues with hmu
  have hsu : star U * U = 1 := Unitary.coe_star_mul_self _
  have hspec : D = U * diagonal μ * star U := by
    conv_lhs => rw [hD.spectral_theorem]
    simp [hU, hmu, Unitary.conjStarAlgAut_apply]
  rw [hspec, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hsu,
    Matrix.mul_one, ← Matrix.mulVec_mulVec]
  congr 1
  funext i
  exact Matrix.mulVec_diagonal μ g i

lemma outer_mulVec (d u : n → ℝ) :
    (Matrix.vecMulVec d d) *ᵥ u = (d ⬝ᵥ u) • d := by
  funext i
  simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **Lemma 16, the pencil.**  A root of the secular equation above the spectrum
is a real eigenvalue of `P`. -/
theorem pencil_eigenvalue_of_secular {D : Matrix n n ℝ} (hD : D.IsHermitian) (d : n → ℝ)
    {lam : ℝ} (hlam : ∀ i, hD.eigenvalues i < lam)
    (hsec : ∑ i, (((hD.eigenvectorUnitary : Matrix n n ℝ)ᵀ *ᵥ d) i) ^ 2
              / (lam - hD.eigenvalues i) ^ 2 = 1) :
    ∃ z : n ⊕ n → ℝ, z ≠ 0 ∧
      Matrix.fromBlocks D 1 (Matrix.vecMulVec d d) D *ᵥ z = lam • z := by
  set U : Matrix n n ℝ := (hD.eigenvectorUnitary : Matrix n n ℝ) with hU
  set μ : n → ℝ := hD.eigenvalues with hmu
  have hUt : star U = Uᵀ := by
    simp [hU, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hus : U * star U = 1 := Unitary.coe_mul_star_self _
  set c : n → ℝ := Uᵀ *ᵥ d with hc
  have hne : ∀ i, lam - μ i ≠ 0 := fun i => ne_of_gt (by linarith [hlam i])
  set g : n → ℝ := fun i => c i / (lam - μ i) ^ 2 with hg
  set u : n → ℝ := U *ᵥ g with hu
  set v : n → ℝ := lam • u - D *ᵥ u with hv
  have hUc : U *ᵥ c = d := by rw [hc, Matrix.mulVec_mulVec, ← hUt, hus, Matrix.one_mulVec]
  -- `d'u = 1`, which is the secular equation
  have horth : (U *ᵥ c) ⬝ᵥ (U *ᵥ g) = c ⬝ᵥ g := by
    rw [← dot_transpose' U c (U *ᵥ g), Matrix.mulVec_mulVec, ← hUt,
      Unitary.coe_star_mul_self, Matrix.one_mulVec]
  have hdu : d ⬝ᵥ u = 1 := by
    rw [hu, ← hUc, horth, ← hsec, dotProduct]
    exact Finset.sum_congr rfl fun i _ => by rw [hg]; ring
  -- one application of `(λ - D)` in eigencoordinates
  have hstep : ∀ h : n → ℝ, lam • (U *ᵥ h) - D *ᵥ (U *ᵥ h)
      = U *ᵥ (fun i => (lam - μ i) * h i) := by
    intro h
    rw [spectral_mulVec, ← Matrix.mulVec_smul, ← Matrix.mulVec_sub]
    congr 1
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  -- `(λ - D)² u = d`
  have hsq : lam • (lam • u - D *ᵥ u) - D *ᵥ (lam • u - D *ᵥ u) = d := by
    rw [hu, hstep g, hstep, ← hUc]
    congr 1
    funext i
    have hi : lam - μ i ≠ 0 := hne i
    rw [hg]
    field_simp
  refine ⟨Sum.elim u v, ?_, ?_⟩
  · intro h
    have hu0 : u = 0 := by
      funext i; have := congrFun h (Sum.inl i); simpa using this
    rw [hu0, dotProduct_zero] at hdu
    exact one_ne_zero hdu.symm
  · rw [Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
    funext i
    cases i with
    | inl i =>
        have : D *ᵥ u + 1 *ᵥ v = lam • u := by
          rw [Matrix.one_mulVec, hv]; abel
        simpa using congrFun this i
    | inr i =>
        have : (Matrix.vecMulVec d d) *ᵥ u + D *ᵥ v = lam • v := by
          rw [outer_mulVec, hdu, one_smul, hv, ← hsq]
          abel
        simpa using congrFun this i

/-- **Prop 15, the hard case.**  When `λ_P = ‖D‖`, the null space of
`D - ‖D‖I` is nontrivial -- it contains the top eigenvector -- so
`exists_unit_stationary` builds `w*` there and `conquad_saddle` applies.  This
is part 6 of prop:conquad. -/
theorem conquad_strong_duality_hard {D : Matrix n n ℝ} (hD : D.IsHermitian) (d : n → ℝ)
    {j : n} (hjmax : ∀ i, hD.eigenvalues i ≤ hD.eigenvalues j)
    {P : Matrix n n ℝ} (hP : IsPinv (D - hD.eigenvalues j • (1 : Matrix n n ℝ)) P)
    (hd : ∃ z, (D - hD.eigenvalues j • (1 : Matrix n n ℝ)) *ᵥ z = d)
    (hle : (P *ᵥ d) ⬝ᵥ (P *ᵥ d) ≤ 1) :
    ∃ ws, IsSaddle (Lcon D d) univ univ (hD.eigenvalues j) ws := by
  obtain ⟨hev, hnorm⟩ := spectral_eigenvector hD j
  set x : n → ℝ := (hD.eigenvectorUnitary : Matrix n n ℝ) *ᵥ Pi.single j 1 with hx
  -- the top eigenvector lies in the null space of the shift
  have hnull : (D - hD.eigenvalues j • (1 : Matrix n n ℝ)) *ᵥ x = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hev, sub_self]
  exact SPlag_saddle D d (Matrix.isHermitian_iff_isSymm.mp hD) (hD.eigenvalues j)
    (shift_nonpos_of_ge_eigenvalues hD _ hjmax) hP hd hnull hnorm hle

/-! ### The threshold, in the note's language

The note writes the case boundaries as `λ ≥ ‖M₂₂‖`, having recorded that every
matrix whose norm appears is symmetric positive semidefinite, so that the
spectral norm is the largest eigenvalue.  Taking that as the reading of `‖·‖`,
the threshold is an iff. -/

theorem exists_max_eigenvalue [Nonempty n] {D : Matrix n n ℝ} (hD : D.IsHermitian) :
    ∃ j, ∀ i, hD.eigenvalues i ≤ hD.eigenvalues j := by
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ hD.eigenvalues
    ⟨Classical.arbitrary n, Finset.mem_univ _⟩
  exact ⟨j, fun i => hj i (Finset.mem_univ i)⟩

/-- **The threshold.**  `D - λI ≤ 0` exactly when `λ` is at least the largest
eigenvalue, which for symmetric positive semidefinite `D` is `‖D‖`.  Both
directions, so the case boundaries of prop:sdparalt are characterized rather
than merely bounded. -/
theorem shift_nonpos_iff {D : Matrix n n ℝ} (hD : D.IsHermitian)
    {j : n} (hjmax : ∀ i, hD.eigenvalues i ≤ hD.eigenvalues j) (lam : ℝ) :
    (-(D - lam • (1 : Matrix n n ℝ))).PosSemidef ↔ hD.eigenvalues j ≤ lam := by
  constructor
  · intro hneg
    obtain ⟨hev, hnorm⟩ := spectral_eigenvector hD j
    set x : n → ℝ := (hD.eigenvectorUnitary : Matrix n n ℝ) *ᵥ Pi.single j 1 with hx
    have hval : x ⬝ᵥ (D - lam • (1 : Matrix n n ℝ)) *ᵥ x = hD.eigenvalues j - lam := by
      rw [dot_shift, hev, dotProduct_smul, smul_eq_mul, hnorm]
      ring
    have h := hneg.dotProduct_mulVec_nonneg x
    simp only [star_trivial, neg_mulVec, dotProduct_neg, hval] at h
    linarith
  · intro hle
    exact shift_nonpos_of_ge_eigenvalues hD lam fun i => le_trans (hjmax i) hle

/-! ### Proposition 20.a

The conclusion follows from the saddle point directly, without running the chain
of reductions.  If `(u*,w*)` is stationary for `M(λ)` with `w*'w* = 1`, and
`M₁₁ ≥ 0`, `M₂₂ - λI ≤ 0`, then `(u*,w*)` is a saddle point of `V` over
`ℝᵐ × W` -- which is exactly the assertion of prop:conminmaxalt, for both
problems at once.  The multiplier term vanishes on `W`, which is what lets the
unconstrained saddle point of `L` restrict to a constrained one for `V`. -/

variable {m : Type*} [Fintype m] [DecidableEq m]

end Optimization
