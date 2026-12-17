import Mathlib
import RawLeans.Matrix.Pseudoinverse
import RawLeans.Optimization.QuadraticMin
import RawLeans.Optimization.TrustRegion.Bridge
import RawLeans.Optimization.TrustRegion.Problem
import RawLeans.Optimization.TrustRegion.HardCase
import RawLeans.Optimization.TrustRegion.Pencil
import RawLeans.Optimization.Saddle
set_option linter.style.header false

namespace Optimization

/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/

/-
`λ_P` of (eq:Pdef), and the fact that the multiplier of prop:conquad IS it.

The note defines `λ_P` as the LARGEST real eigenvalue of the `2n × 2n` pencil

    P = [ D    I ]
        [ dd'  D ]

and states Proposition 15 and Lemma 16 in terms of it.  Until now nothing here
mentioned `λ_P`: `conquad_saddle_exists` produced a multiplier above the
spectrum with all the right properties, but never identified it, so the value
formula `-½d'(D-λ_P I)⁺d + λ_P/2` was proved only of "the multiplier this
theorem happens to produce".  That is the difference between the note's result,
which is computational --- one eigenvalue solve rather than an iteration on the
secular equation, the observation of Gander, Golub and von Matt --- and a bare
existence statement.

The ingredients were already here.  `Conquad.pencil_eigenvalue_of_secular` and
`Pencil.secular_of_pencil_eigenvalue` are the two directions of the
correspondence above the spectrum, `Pencil.secular_root_unique` says at most one
`λ` above the spectrum is a root, and `Hardcase.conquad_saddle_exists` splits
into exactly the three cases the identification needs.  What is added here is
the definition, the boundary case of the correspondence --- at `λ = ‖D‖` the
correspondence above the spectrum says nothing, and the eigenvector is a null
vector of `D - ‖D‖I` rather than a secular root --- and the assembly.

SCOPE.  Part 6 of prop:conquad, and statement 4 of lem:dLquad, are
`lambdaP_eq_top_iff` --- `λ_P = ‖D‖` exactly when `d ∈ R(D-‖D‖I)` and
`‖(D-‖D‖I)⁺d‖ ≤ 1`, both in the note's pseudoinverse form --- with the "otherwise"
half in `exists_lambdaP_gt_top`.  NOT done: the two-case closed form for `w*`
that parts 2, 3, 4 and 5 display, split on which side of `‖D‖` the multiplier
falls; those parts are proved through the stationarity condition instead.
-/

open Matrix Set

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The pencil, and what `λ_P` is -/

/-- The pencil `P = [D I; dd' D]` of (eq:Pdef). -/
def Pmat (D : Matrix n n ℝ) (d : n → ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  Matrix.fromBlocks D 1 (Matrix.vecMulVec d d) D

/-- `lam` is a real eigenvalue of the pencil. -/
def IsPencilEigen (D : Matrix n n ℝ) (d : n → ℝ) (lam : ℝ) : Prop :=
  ∃ z : n ⊕ n → ℝ, z ≠ 0 ∧ Pmat D d *ᵥ z = lam • z

/-- **`λ_P` of (eq:Pdef).**  The largest real eigenvalue of `P`.

Stated as a predicate rather than as a chosen value, for the reason given in
`Pinv.lean` for the pseudoinverse: it is stronger than naming one, and it needs
no existence result to be usable in a hypothesis. -/
def IsLambdaP (D : Matrix n n ℝ) (d : n → ℝ) (lam : ℝ) : Prop :=
  IsPencilEigen D d lam ∧ ∀ mu, IsPencilEigen D d mu → mu ≤ lam

/-- `λ_P` is unique when it exists, which is what "the largest" presupposes. -/
theorem IsLambdaP.unique {D : Matrix n n ℝ} {d : n → ℝ} {l1 l2 : ℝ}
    (h1 : IsLambdaP D d l1) (h2 : IsLambdaP D d l2) : l1 = l2 :=
  le_antisymm (h2.2 l1 h1.1) (h1.2 l2 h2.1)

/-! ### The boundary case of the correspondence

Above the spectrum a real eigenvalue of `P` is a root of the secular equation
and conversely (`Pencil.pencil_eigenvalue_iff`).  AT the top of the spectrum
that says nothing, and the eigenvector has a different shape: `z = (u,0)` with
`u` a null vector of `D - λI` orthogonal to `d`.  Writing `z = (u,v)`, the top
block row of `Pz = λz` is `Du + v = λu` and the bottom is `d(d'u) + Dv = λv`,
so `v = 0` forces `d(d'u) = 0`, and `d'u = 0` is exactly what makes it an
eigenvector. -/

omit [DecidableEq n] in
/-- `dd'` acting on a vector is `d` scaled by `d'u`.  Mathlib's
`Matrix.vecMulVec_mulVec` says this with a `MulOpposite` scalar, which is noise
over `ℝ`; this is the commutative form. -/
lemma dyad_mulVec (d u : n → ℝ) :
    Matrix.vecMulVec d d *ᵥ u = (d ⬝ᵥ u) • d := by
  funext i
  simp [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Finset.mul_sum, mul_comm,
    mul_left_comm]

/-- **The eigenvector at the top of the spectrum.**  A null vector of
`D - λI` orthogonal to `d` makes `λ` a real eigenvalue of `P`. -/
theorem pencil_eigen_of_null {D : Matrix n n ℝ} {d : n → ℝ} {lam : ℝ} {u : n → ℝ}
    (hu : u ≠ 0) (hnull : (D - lam • (1 : Matrix n n ℝ)) *ᵥ u = 0)
    (hperp : d ⬝ᵥ u = 0) : IsPencilEigen D d lam := by
  refine ⟨Sum.elim u 0, ?_, ?_⟩
  · intro h
    exact hu (funext fun i => congrFun h (Sum.inl i))
  · have hDu : D *ᵥ u = lam • u := by
      have := hnull
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at this
      exact this
    rw [Pmat, Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_zero, add_zero]
    rw [hDu, dyad_mulVec, hperp, zero_smul]
    funext i
    cases i <;> simp

/-! ### No root above the top when the spectral test passes -/

/-- The secular sum decreases from the top of the spectrum, given that the
transformed data vanishes there.  Every term with `c i ≠ 0` has `μ i < a`
strictly, so its denominator grows; the terms with `μ i = a` are identically
zero at both ends. -/
theorem secular_sum_le_top {ι : Type*} [Fintype ι] (c μ : ι → ℝ) {a : ℝ}
    (hμ : ∀ i, μ i ≤ a) (hc : ∀ i, μ i = a → c i = 0) {l : ℝ} (hl : a < l) :
    ∑ i, (c i) ^ 2 / (l - μ i) ^ 2 ≤ ∑ i, (c i) ^ 2 / (a - μ i) ^ 2 := by
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h0 : c i = 0
  · simp [h0]
  · have hlt : μ i < a := lt_of_le_of_ne (hμ i) (fun h => h0 (hc i h))
    have hp1 : (0:ℝ) < a - μ i := by linarith
    have hp2 : (0:ℝ) < l - μ i := by linarith
    have hsq : (a - μ i) ^ 2 ≤ (l - μ i) ^ 2 := by nlinarith
    gcongr

/-- Strictly, when the data does not vanish altogether. -/
theorem secular_sum_lt_top {ι : Type*} [Fintype ι] (c μ : ι → ℝ) {a : ℝ}
    (hμ : ∀ i, μ i ≤ a) (hc : ∀ i, μ i = a → c i = 0) {l : ℝ} (hl : a < l)
    {j : ι} (hj : c j ≠ 0) :
    ∑ i, (c i) ^ 2 / (l - μ i) ^ 2 < ∑ i, (c i) ^ 2 / (a - μ i) ^ 2 := by
  refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
  · by_cases h0 : c i = 0
    · simp [h0]
    · have hlt : μ i < a := lt_of_le_of_ne (hμ i) (fun h => h0 (hc i h))
      have hp1 : (0:ℝ) < a - μ i := by linarith
      have hp2 : (0:ℝ) < l - μ i := by linarith
      have hsq : (a - μ i) ^ 2 ≤ (l - μ i) ^ 2 := by nlinarith
      gcongr
  · have hlt : μ j < a := lt_of_le_of_ne (hμ j) (fun h => hj (hc j h))
    have hp1 : (0:ℝ) < a - μ j := by linarith
    have hp2 : (0:ℝ) < l - μ j := by linarith
    have hsq : (a - μ j) ^ 2 < (l - μ j) ^ 2 := by nlinarith
    have hcj : (0:ℝ) < (c j) ^ 2 := by positivity
    gcongr

/-! ### The identification -/

/-- **The interior case.**  A multiplier strictly above the spectrum whose
stationary point has unit norm is `λ_P`.

Existence is `Pencil.pencil_eigenvalue_iff`; maximality is
`Pencil.secular_root_unique`, since any larger real eigenvalue would be a second
root above the spectrum, and anything not above the spectrum is below `lam`. -/
theorem isLambdaP_of_unit_stationary {D : Matrix n n ℝ} (hD : D.IsHermitian) (d : n → ℝ)
    {a : ℝ} (ha : ∀ i, hD.eigenvalues i ≤ a) {lam : ℝ} (hlam : a < lam)
    {w : n → ℝ} (hw : (D - lam • (1 : Matrix n n ℝ)) *ᵥ w + d = 0)
    (hn : w ⬝ᵥ w = 1) : IsLambdaP D d lam := by
  refine ⟨(pencil_eigenvalue_iff hD d ha hlam hw).mpr hn, ?_⟩
  rintro mu ⟨z, hznz, hz⟩
  by_cases hmu : a < mu
  · have hlt : ∀ i, hD.eigenvalues i < mu := fun i => lt_of_le_of_lt (ha i) hmu
    obtain ⟨w', hstat', -, -⟩ := exists_stationary_of_gt_eigenvalues hD d mu hlt
    have hn' : w' ⬝ᵥ w' = 1 := secular_of_pencil_eigenvalue hD d ha hmu hstat' hznz hz
    exact le_of_eq (secular_root_unique hD d ha hmu hlam hstat' hw hn' hn)
  · exact le_of_lt (lt_of_le_of_lt (not_lt.mp hmu) hlam)

/-- **The boundary case.**  When the transformed data vanishes at the top of the
spectrum and the spectral sum there is at most one --- the two conditions of
part 6, in spectral form --- the top of the spectrum is `λ_P`.

Existence uses the null vector of `D - aI` supplied by the eigenvector at `j`,
which is orthogonal to `d` precisely because the data vanishes there.
Maximality is `secular_sum_lt_top`: a larger real eigenvalue would be a secular
root, but the sum has already dropped below one. -/
theorem isLambdaP_at_top {D : Matrix n n ℝ} (hD : D.IsHermitian) (d : n → ℝ)
    {a : ℝ} (ha : ∀ i, hD.eigenvalues i ≤ a) {j : n} (hj : hD.eigenvalues j = a)
    (hz0 : ∀ i, hD.eigenvalues i = a →
      ((hD.eigenvectorUnitary : Matrix n n ℝ)ᵀ *ᵥ d) i = 0)
    (hle : ∑ i, (((hD.eigenvectorUnitary : Matrix n n ℝ)ᵀ *ᵥ d) i) ^ 2
              / (a - hD.eigenvalues i) ^ 2 ≤ 1) :
    IsLambdaP D d a := by
  classical
  set U : Matrix n n ℝ := (hD.eigenvectorUnitary : Matrix n n ℝ) with hU
  obtain ⟨hDu, hnu⟩ := spectral_eigenvector hD j
  constructor
  · -- the `j`-th eigenvector is a null vector of `D - aI`, orthogonal to `d`
    refine pencil_eigen_of_null (u := U *ᵥ Pi.single j 1) ?_ ?_ ?_
    · intro h
      rw [h, dotProduct_zero] at hnu
      exact zero_ne_one hnu
    · rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hDu, hj, sub_self]
    · -- `d ⬝ᵥ (U e_j) = (Uᵀ d) ⬝ᵥ e_j = c j = 0`
      have h1 := dot_transpose Uᵀ d (Pi.single j 1)
      rw [Matrix.transpose_transpose] at h1
      rw [h1, single_dotProduct, one_mul]
      exact hz0 j hj
  · rintro mu ⟨z, hznz, hz⟩
    by_contra hgt
    push Not at hgt
    have hlt : ∀ i, hD.eigenvalues i < mu := fun i => lt_of_le_of_lt (ha i) hgt
    obtain ⟨w', hstat', hnorm', -⟩ := exists_stationary_of_gt_eigenvalues hD d mu hlt
    have hn' : w' ⬝ᵥ w' = 1 := secular_of_pencil_eigenvalue hD d ha hgt hstat' hznz hz
    rw [hnorm'] at hn'
    by_cases hall : ∀ i, ((U : Matrix n n ℝ)ᵀ *ᵥ d) i = 0
    · have hzero : ∑ i, (((U : Matrix n n ℝ)ᵀ *ᵥ d) i) ^ 2
            / (mu - hD.eigenvalues i) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hall i]; ring
      rw [hzero] at hn'
      exact zero_ne_one hn'
    · push Not at hall
      obtain ⟨k, hk⟩ := hall
      have := secular_sum_lt_top ((U : Matrix n n ℝ)ᵀ *ᵥ d) hD.eigenvalues ha hz0 hgt hk
      rw [hn'] at this
      linarith

/-- **The multiplier of prop:conquad is `λ_P`.**  `conquad_saddle_exists` with
its multiplier identified, by the same three-way split.

This is what lets Proposition 15 and Lemma 16 be stated as the note states them,
in terms of `λ_P`, rather than in terms of whatever multiplier the existence
argument returns. -/
theorem conquad_saddle_exists_lambdaP [Nonempty n] {D : Matrix n n ℝ}
    (hD : D.IsHermitian) (d : n → ℝ) :
    ∃ lam ws, (∀ i, hD.eigenvalues i ≤ lam)
      ∧ (D - lam • (1 : Matrix n n ℝ)) *ᵥ ws + d = 0
      ∧ ws ⬝ᵥ ws = 1
      ∧ IsSaddle (Lcon D d) univ univ lam ws
      ∧ IsLambdaP D d lam := by
  classical
  obtain ⟨j, hjmax⟩ := exists_max_eigenvalue hD
  have hDsym : Dᵀ = D := Matrix.isHermitian_iff_isSymm.mp hD
  set U : Matrix n n ℝ := (hD.eigenvectorUnitary : Matrix n n ℝ) with hU
  set μ : n → ℝ := hD.eigenvalues with hmu
  set c : n → ℝ := Uᵀ *ᵥ d with hc
  set a : ℝ := μ j with ha
  have hμa : ∀ i, μ i ≤ a := hjmax
  by_cases hnh : ∃ k, μ k = a ∧ c k ≠ 0
  · obtain ⟨k, hk, hck⟩ := hnh
    obtain ⟨lam, hlam, hsec⟩ := secular_root c μ a hμa hk hck
    have hlt : ∀ i, μ i < lam := fun i => lt_of_le_of_lt (hμa i) hlam
    obtain ⟨w, hstat, hnorm, -⟩ := exists_stationary_of_gt_eigenvalues hD d lam hlt
    have hn1 : w ⬝ᵥ w = 1 := by rw [hnorm]; exact hsec
    exact ⟨lam, w, fun i => (hlt i).le, hstat, hn1,
      conquad_saddle D d hDsym lam
        (shift_nonpos_of_ge_eigenvalues hD lam fun i => (hlt i).le) w hstat hn1,
      isLambdaP_of_unit_stationary hD d hμa hlam hstat hn1⟩
  · push Not at hnh
    by_cases hgt : 1 < ∑ i, (c i) ^ 2 / (a - μ i) ^ 2
    · obtain ⟨lam, hlam, hsec⟩ := secular_root_of_gt_one c μ hμa hnh hgt
      have hlt : ∀ i, μ i < lam := fun i => lt_of_le_of_lt (hμa i) hlam
      obtain ⟨w, hstat, hnorm, -⟩ := exists_stationary_of_gt_eigenvalues hD d lam hlt
      have hn1 : w ⬝ᵥ w = 1 := by rw [hnorm]; exact hsec
      exact ⟨lam, w, fun i => (hlt i).le, hstat, hn1,
        conquad_saddle D d hDsym lam
          (shift_nonpos_of_ge_eigenvalues hD lam fun i => (hlt i).le) w hstat hn1,
        isLambdaP_of_unit_stationary hD d hμa hlam hstat hn1⟩
    · push Not at hgt
      obtain ⟨w, hstat, hn1⟩ := exists_unit_stationary_at_top hD d hμa rfl hnh hgt
      exact ⟨a, w, hμa, hstat, hn1,
        conquad_saddle D d hDsym a (shift_nonpos_of_ge_eigenvalues hD a hμa) w hstat hn1,
        isLambdaP_at_top hD d hμa rfl hnh hgt⟩

/-! ### The pseudoinverse of the shift, in eigencoordinates

Part 6 of prop:conquad and statement 4 of lem:dLquad state their two conditions
with a pseudoinverse: `d ∈ R(D-‖D‖I)` and `‖(D-‖D‖I)⁺d‖ ≤ 1`.  Everything above,
and all of `Hardcase`, works with the spectral forms instead --- the transformed
data vanishing at the top of the spectrum, and the spectral sum being at most
one --- and the bridge between the two was never built.  `Bridge.range_iff_spectral_vanish`
is that bridge for the first condition; this section builds it for the second.

The obstacle is that Mathlib's eigendecomposition of `D - aI` is not the shift
of its decomposition of `D`: the spectral theorem produces some unitary, not a
chosen one.  So the shift is decomposed by hand in `D`'s own eigenbasis, its
pseudoinverse is written there, and uniqueness of the pseudoinverse transfers
the result to whatever `⁺` the statement was given.
-/

/-- The Penrose conditions survive conjugation by a unitary.  This is the
argument of `Pinv.symPinv_spec` with the diagonal data abstracted, so that it
applies to a matrix decomposed in a basis that is not its own. -/
theorem isPinv_of_conj {U L L' : Matrix n n ℝ} (hstar : star U * U = 1)
    (hUt : star U = Uᵀ) (hLLL : L * L' * L = L) (hL'L'L : L' * L * L' = L')
    (hsym1 : (L * L')ᵀ = L * L') (hsym2 : (L' * L)ᵀ = L' * L) :
    IsPinv (U * L * star U) (U * L' * star U) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc U * L * star U * (U * L' * star U) * (U * L * star U)
        = U * L * (star U * U) * L' * (star U * U) * L * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * (L * L' * L) * star U := by
          rw [hstar]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = U * L * star U := by rw [hLLL]
  · calc U * L' * star U * (U * L * star U) * (U * L' * star U)
        = U * L' * (star U * U) * L * (star U * U) * L' * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * (L' * L * L') * star U := by
          rw [hstar]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = U * L' * star U := by rw [hL'L'L]
  · have he : U * L * star U * (U * L' * star U) = U * (L * L') * star U := by
      calc U * L * star U * (U * L' * star U)
          = U * L * (star U * U) * L' * star U := by simp only [Matrix.mul_assoc]
        _ = U * (L * L') * star U := by
            rw [hstar]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    rw [he, Matrix.transpose_mul, Matrix.transpose_mul, hsym1, hUt,
      Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
  · have he : U * L' * star U * (U * L * star U) = U * (L' * L) * star U := by
      calc U * L' * star U * (U * L * star U)
          = U * L' * (star U * U) * L * star U := by simp only [Matrix.mul_assoc]
        _ = U * (L' * L) * star U := by
            rw [hstar]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    rw [he, Matrix.transpose_mul, Matrix.transpose_mul, hsym2, hUt,
      Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]

/-- `D - aI` decomposed in `D`'s eigenbasis. -/
lemma shift_spectral {D : Matrix n n ℝ} (hD : D.IsHermitian) (a : ℝ) :
    D - a • (1 : Matrix n n ℝ)
      = (hD.eigenvectorUnitary : Matrix n n ℝ)
          * Matrix.diagonal (fun i => hD.eigenvalues i - a)
          * star (hD.eigenvectorUnitary : Matrix n n ℝ) := by
  set U : Matrix n n ℝ := (hD.eigenvectorUnitary : Matrix n n ℝ) with hU
  have hmul : U * star U = 1 := Unitary.coe_mul_star_self _
  have hspec : D = U * Matrix.diagonal hD.eigenvalues * star U := by
    conv_lhs => rw [hD.spectral_theorem]
    simp [hU, Unitary.conjStarAlgAut_apply]
  have hsub : Matrix.diagonal (fun i => hD.eigenvalues i - a)
      = Matrix.diagonal hD.eigenvalues - a • (1 : Matrix n n ℝ) := by
    rw [Matrix.smul_one_eq_diagonal, ← Matrix.diagonal_sub]
  rw [hsub, Matrix.mul_sub, Matrix.sub_mul, ← hspec, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, hmul]

/-- `(D - aI)⁺` written in `D`'s eigenbasis.  Lean's `(0:ℝ)⁻¹ = 0` makes the
pointwise inverse already correct on the kernel. -/
noncomputable def shiftPinv {D : Matrix n n ℝ} (hD : D.IsHermitian) (a : ℝ) :
    Matrix n n ℝ :=
  (hD.eigenvectorUnitary : Matrix n n ℝ)
    * Matrix.diagonal (fun i => (hD.eigenvalues i - a)⁻¹)
    * star (hD.eigenvectorUnitary : Matrix n n ℝ)

theorem shiftPinv_spec {D : Matrix n n ℝ} (hD : D.IsHermitian) (a : ℝ) :
    IsPinv (D - a • (1 : Matrix n n ℝ)) (shiftPinv hD a) := by
  set U : Matrix n n ℝ := (hD.eigenvectorUnitary : Matrix n n ℝ) with hU
  set L : Matrix n n ℝ := Matrix.diagonal (fun i => hD.eigenvalues i - a) with hL
  set L' : Matrix n n ℝ := Matrix.diagonal (fun i => (hD.eigenvalues i - a)⁻¹) with hL'
  have hstar : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUt : star U = Uᵀ := by
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hLLL : L * L' * L = L := by
    simp only [hL, hL', Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    rcases eq_or_ne (hD.eigenvalues i - a) 0 with h | h <;> field_simp [h]
  have hL'L'L : L' * L * L' = L' := by
    simp only [hL, hL', Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    rcases eq_or_ne (hD.eigenvalues i - a) 0 with h | h <;> field_simp [h]
  have hsym1 : (L * L')ᵀ = L * L' := by simp [hL, hL', Matrix.diagonal_mul_diagonal]
  have hsym2 : (L' * L)ᵀ = L' * L := by simp [hL, hL', Matrix.diagonal_mul_diagonal]
  rw [shift_spectral hD a]
  exact isPinv_of_conj hstar hUt hLLL hL'L'L hsym1 hsym2

/-- **The second condition of part 6, translated.**  For any pseudoinverse of
the shift, `‖(D-aI)⁺d‖²` is the spectral sum that `Hardcase` uses. -/
theorem pinv_shift_dot {D : Matrix n n ℝ} (hD : D.IsHermitian) (a : ℝ) (d : n → ℝ)
    {P : Matrix n n ℝ} (hP : IsPinv (D - a • (1 : Matrix n n ℝ)) P) :
    (P *ᵥ d) ⬝ᵥ (P *ᵥ d)
      = ∑ i, (((hD.eigenvectorUnitary : Matrix n n ℝ)ᵀ *ᵥ d) i) ^ 2
              / (a - hD.eigenvalues i) ^ 2 := by
  set U : Matrix n n ℝ := (hD.eigenvectorUnitary : Matrix n n ℝ) with hU
  have hPeq : P = shiftPinv hD a := IsPinv.unique hP (shiftPinv_spec hD a)
  have hUt : star U = Uᵀ := by
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hstar : Uᵀ * U = 1 := by rw [← hUt]; exact Unitary.coe_star_mul_self _
  -- the unitary preserves the dot product; `Specnorm.dot_self_spectral` says
  -- this, but Specnorm is not on this file's import path
  have hpres : ∀ y : n → ℝ, (U *ᵥ y) ⬝ᵥ (U *ᵥ y) = ∑ i, (y i) ^ 2 := by
    intro y
    have h1 := dot_transpose Uᵀ (U *ᵥ y) y
    rw [Matrix.transpose_transpose] at h1
    rw [h1, Matrix.mulVec_mulVec, hstar, Matrix.one_mulVec, dotProduct]
    exact Finset.sum_congr rfl fun i _ => (sq (y i)).symm
  -- `P d` is `U` applied to the scaled coordinates
  have hdiag : Matrix.diagonal (fun i => (hD.eigenvalues i - a)⁻¹) *ᵥ (Uᵀ *ᵥ d)
      = fun i => (hD.eigenvalues i - a)⁻¹ * (Uᵀ *ᵥ d) i := by
    funext i; exact Matrix.mulVec_diagonal _ _ i
  have hPd : P *ᵥ d = U *ᵥ (fun i => (hD.eigenvalues i - a)⁻¹ * (Uᵀ *ᵥ d) i) := by
    rw [hPeq, shiftPinv, hUt, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hdiag]
  rw [hPd, hpres]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases eq_or_ne (hD.eigenvalues i - a) 0 with h | h
  · have ha : a - hD.eigenvalues i = 0 := by linarith [sub_eq_zero.mp h]
    simp [h, ha]
  · have h2 : a - hD.eigenvalues i ≠ 0 := fun hz => h (by linarith)
    field_simp
    ring

/-! ### Part 6 of prop:conquad, and statement 4 of lem:dLquad -/

/-- When either condition of part 6 fails there is a root strictly above the
spectrum, and it is `λ_P`.  This is the note's "otherwise `λ_P > ‖D‖` and
`‖(D-λ_P I)⁻¹d‖ = 1`": the stationary point at that `λ` is unique and has unit
norm. -/
theorem exists_lambdaP_gt_top [Nonempty n] {D : Matrix n n ℝ} (hD : D.IsHermitian)
    (d : n → ℝ) {j : n} (hjmax : ∀ i, hD.eigenvalues i ≤ hD.eigenvalues j)
    {P : Matrix n n ℝ} (hP : IsPinv (D - hD.eigenvalues j • (1 : Matrix n n ℝ)) P)
    (hnot : ¬((∃ z, (D - hD.eigenvalues j • (1 : Matrix n n ℝ)) *ᵥ z = d)
                ∧ (P *ᵥ d) ⬝ᵥ (P *ᵥ d) ≤ 1)) :
    ∃ lam, hD.eigenvalues j < lam ∧ IsLambdaP D d lam
      ∧ ∀ w : n → ℝ, (D - lam • (1 : Matrix n n ℝ)) *ᵥ w + d = 0 → w ⬝ᵥ w = 1 := by
  classical
  set U : Matrix n n ℝ := (hD.eigenvectorUnitary : Matrix n n ℝ) with hU
  set c : n → ℝ := Uᵀ *ᵥ d with hc
  set a : ℝ := hD.eigenvalues j with ha
  -- either the range condition fails, or the spectral sum exceeds one
  have hroot : ∃ lam, a < lam ∧ ∑ i, (c i) ^ 2 / (lam - hD.eigenvalues i) ^ 2 = 1 := by
    by_cases hrange : ∀ i, hD.eigenvalues i = a → c i = 0
    · have hii : ¬ ((P *ᵥ d) ⬝ᵥ (P *ᵥ d) ≤ 1) := fun h =>
        hnot ⟨(range_iff_spectral_vanish hD d a).mpr hrange, h⟩
      rw [pinv_shift_dot hD a d hP] at hii
      push Not at hii
      exact secular_root_of_gt_one c hD.eigenvalues hjmax hrange hii
    · push Not at hrange
      obtain ⟨k, hk, hck⟩ := hrange
      exact secular_root c hD.eigenvalues a hjmax hk hck
  obtain ⟨lam, hlam, hsec⟩ := hroot
  have hlt : ∀ i, hD.eigenvalues i < lam := fun i => lt_of_le_of_lt (hjmax i) hlam
  obtain ⟨w0, hstat0, hnorm0, -⟩ := exists_stationary_of_gt_eigenvalues hD d lam hlt
  have hn0 : w0 ⬝ᵥ w0 = 1 := by rw [hnorm0]; exact hsec
  refine ⟨lam, hlam, isLambdaP_of_unit_stationary hD d hjmax hlam hstat0 hn0, ?_⟩
  intro w hw
  rw [stationary_unique hD hjmax hlam hw hstat0]
  exact hn0

/-- **Part 6 of prop:conquad, and statement 4 of lem:dLquad.**  `λ_P = ‖D‖`
exactly when (i) `d ∈ R(D-‖D‖I)` and (ii) `‖(D-‖D‖I)⁺d‖ ≤ 1`.

Both conditions are the note's, in the note's pseudoinverse form; the spectral
forms `Hardcase` works with are `Bridge.range_iff_spectral_vanish` and
`pinv_shift_dot` away. -/
theorem lambdaP_eq_top_iff [Nonempty n] {D : Matrix n n ℝ} (hD : D.IsHermitian)
    (d : n → ℝ) {j : n} (hjmax : ∀ i, hD.eigenvalues i ≤ hD.eigenvalues j)
    {P : Matrix n n ℝ} (hP : IsPinv (D - hD.eigenvalues j • (1 : Matrix n n ℝ)) P) :
    IsLambdaP D d (hD.eigenvalues j)
      ↔ ((∃ z, (D - hD.eigenvalues j • (1 : Matrix n n ℝ)) *ᵥ z = d)
            ∧ (P *ᵥ d) ⬝ᵥ (P *ᵥ d) ≤ 1) := by
  constructor
  · intro htop
    by_contra hnot
    obtain ⟨lam, hlam, hlamP, -⟩ := exists_lambdaP_gt_top hD d hjmax hP hnot
    exact absurd (IsLambdaP.unique htop hlamP) (ne_of_lt hlam)
  · rintro ⟨hd, hle⟩
    refine isLambdaP_at_top hD d hjmax rfl
      ((range_iff_spectral_vanish hD d (hD.eigenvalues j)).mp hd) ?_
    rw [← pinv_shift_dot hD (hD.eigenvalues j) d hP]
    exact hle

end Optimization
