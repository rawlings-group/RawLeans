/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/
import RawLeans.Estimation.Riccati.Update
import RawLeans.Matrix.Complexify
import RawLeans.LinearSystems.Detectability
import RawLeans.Matrix.Block
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Strong solutions of the filter Riccati equation

A *strong* solution of the algebraic Riccati equation `Σ = R(Σ)` is a PSD
fixed point whose error map `F(Σ) = A(I − K(Σ)C)` has spectral radius at most
one (`IsStrongRiccatiSolution`). A stabilizing solution (Schur `F(Σ)`) is
strong (`IsStrongRiccatiSolution.of_isSchurStable`); a strong solution also
exists when `A` has eigenvalues on the unit circle that the noise does not
excite, where no stabilizing solution does.

This file also proves the compression facts behind the positivity of a strong
solution on an antistable block. Let `E` be a rectangular matrix intertwining
the dynamics, `AᵀE = EAaᵀ`:

* positivity of the compression `EᵀΣE` is preserved by the update
  (`measUpdate_corner_posDef`) and, when no noise reaches the compression and
  `Aa` is nonsingular, by the step (`riccatiStep_corner_posDef`);
* **the corner-kernel spectrum theorem**
  (`exists_common_spectrum_of_corner_kernel`): at a PSD fixed point with
  `Q_w = GQGᵀ`, `Q ≻ 0`, if `EᵀΣ∞E` has a nonzero kernel vector and `E` is
  injective, then `Aa` and `F(Σ∞)` share an eigenvalue. The kernel of the
  compression is `Aaᵀ`-invariant, and on it the filter acts as the raw
  dynamics, so an eigenvector of `Aaᵀ` there is carried by `E` to an
  eigenvector of `F(Σ∞)ᵀ`. Against `|spec(Aa)| > 1` and the spectral bound
  of a strong solution, this forces the compression to be positive definite.
-/

namespace Estimation

open Matrix LinearSystems

/-! ### Strong and stabilizing solutions -/

section Definition

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A **strong solution** of the filter algebraic Riccati equation: a PSD
fixed point of the Riccati step whose error map has spectral radius at
most one. -/
structure IsStrongRiccatiSolution (C : Matrix κ ι ℝ) (R : Matrix κ κ ℝ)
    (A Qw Sg : Matrix ι ι ℝ) : Prop where
  /-- The solution is positive semidefinite. -/
  posSemidef : Sg.PosSemidef
  /-- The solution is a fixed point of the Riccati step. -/
  fixed : riccatiStep C R A Qw Sg = Sg
  /-- The error map has spectral radius at most one. -/
  norm_le_one_of_mem_spectrum :
    ∀ μ ∈ spectrum ℂ (complexify (errMap C R A Sg)), ‖μ‖ ≤ 1

variable {C : Matrix κ ι ℝ} {R : Matrix κ κ ℝ} {A Qw Sg : Matrix ι ι ℝ}

/-- A stabilizing solution (a PSD fixed point with Schur error map) is
strong. -/
lemma IsStrongRiccatiSolution.of_isSchurStable (hSg : Sg.PosSemidef)
    (hfix : riccatiStep C R A Qw Sg = Sg) (hF : IsSchurStable (errMap C R A Sg)) :
    IsStrongRiccatiSolution C R A Qw Sg :=
  ⟨hSg, hfix, fun μ hμ => (hF μ hμ).le⟩

/-- The hypotheses of `IsStrongRiccatiSolution` are satisfiable: with no
dynamics and no noise, zero is a strong solution. -/
example : IsStrongRiccatiSolution (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 0 0 := by
  refine ⟨PosSemidef.zero, by simp [riccatiStep], fun μ hμ => ?_⟩
  have h0 : errMap (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 0 = 0 := by simp [errMap]
  rw [h0, show complexify (0 : Matrix (Fin 1) (Fin 1) ℝ) = 0 from complexify_zero,
    spectrum.zero_eq, Set.mem_singleton_iff] at hμ
  simp [hμ]

end Definition

/-! ### Corner positivity along the recursion -/

section Corner

variable {ι κ ιa : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype ιa] [DecidableEq ιa]

variable {C : Matrix κ ι ℝ} {R : Matrix κ κ ℝ} {Sg : Matrix ι ι ℝ}
variable {E : Matrix ι ιa ℝ}

omit [DecidableEq ι] [DecidableEq ιa] [Fintype ιa] in
/-- The update preserves positivity of a compression:
`EᵀΣE ≻ 0 ⇒ EᵀU(Σ)E ≻ 0`, for any rectangular `E`. A kernel vector `v` of
`EᵀU(Σ)E` gives `Ev ∈ ker U(Σ) = ker Σ` (the square-root factorization,
`measUpdate_mulVec_eq_zero_iff`), so `vᵀ(EᵀΣE)v = 0`. -/
lemma measUpdate_corner_posDef [Finite ιa] (hR : R.PosDef) (hSg : Sg.PosSemidef)
    (hc : (Eᵀ * Sg * E).PosDef) :
    (Eᵀ * measUpdate C R Sg * E).PosDef := by
  have := Fintype.ofFinite ιa
  have hU := measUpdate_posSemidef (C := C) hR hSg
  have hpsd : (Eᵀ * measUpdate C R Sg * E).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hU.conjTranspose_mul_mul_same E
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd.1 fun v hv => ?_
  rcases lt_or_eq_of_le (hpsd.quadForm_nonneg v) with hpos | hzero
  · exact hpos
  · exfalso
    have hker : (Eᵀ * measUpdate C R Sg * E) *ᵥ v = 0 :=
      (hpsd.dotProduct_mulVec_zero_iff _).mp hzero.symm
    have hSker : Sg *ᵥ (E *ᵥ v) = 0 :=
      (measUpdate_mulVec_eq_zero_iff hR hSg).mp (hU.mulVec_eq_zero_of_conj hker)
    have hq : quadForm (Eᵀ * Sg * E) v = 0 := by
      rw [← quadForm_mulVec, quadForm, hSker, dotProduct_zero]
    exact absurd hq (hc.quadForm_pos hv).ne'

variable {A Qw : Matrix ι ι ℝ} {Aa : Matrix ιa ιa ℝ}

omit [DecidableEq ι] [DecidableEq ιa] in
/-- The corner step identity: with the intertwining `AᵀE = EAaᵀ` and
no noise reaching the corner (`EᵀQ_wE = 0`),
`Eᵀ·R(Σ)·E = Aa·(EᵀU(Σ)E)·Aaᵀ`. -/
lemma riccatiStep_corner_eq (hint : Aᵀ * E = E * Aaᵀ)
    (hQE : Eᵀ * Qw * E = 0) :
    Eᵀ * riccatiStep C R A Qw Sg * E
      = Aa * (Eᵀ * measUpdate C R Sg * E) * Aaᵀ := by
  have hEA : Eᵀ * A = Aa * Eᵀ := by
    have h := congrArg Matrix.transpose hint
    rw [Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_transpose] at h
    exact h
  unfold riccatiStep
  rw [Matrix.mul_add, Matrix.add_mul, hQE, add_zero]
  calc Eᵀ * (A * measUpdate C R Sg * Aᵀ) * E
      = (Eᵀ * A) * measUpdate C R Sg * (Aᵀ * E) := by
        simp only [Matrix.mul_assoc]
  _ = (Aa * Eᵀ) * measUpdate C R Sg * (E * Aaᵀ) := by rw [hEA, hint]
  _ = Aa * (Eᵀ * measUpdate C R Sg * E) * Aaᵀ := by
        simp only [Matrix.mul_assoc]

omit [DecidableEq ι] in
/-- Positivity of an intertwined, noise-free compression propagates through
one step: `EᵀΣE ≻ 0` and `Aa` nonsingular give `Eᵀ·R(Σ)·E ≻ 0`, since
`Eᵀ·R(Σ)·E = Aa(EᵀU(Σ)E)Aaᵀ` (`riccatiStep_corner_eq`) and the update keeps the
compression positive definite (`measUpdate_corner_posDef`). -/
lemma riccatiStep_corner_posDef (hR : R.PosDef) (hSg : Sg.PosSemidef)
    (hc : (Eᵀ * Sg * E).PosDef) (hint : Aᵀ * E = E * Aaᵀ)
    (hQE : Eᵀ * Qw * E = 0) (hAa : IsUnit Aa.det) :
    (Eᵀ * riccatiStep C R A Qw Sg * E).PosDef := by
  rw [riccatiStep_corner_eq hint hQE]
  have hU := measUpdate_corner_posDef (C := C) hR hSg hc
  have hcong := hU.posSemidef.mul_mul_conjTranspose_same Aa
  rw [show Aaᴴ = Aaᵀ from conjTranspose_eq_transpose_of_trivial _] at hcong
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hcong.1 fun v hv => ?_
  have hAv : Aaᵀ *ᵥ v ≠ 0 := by
    intro h0
    apply hv
    have h1 := congrArg (fun w => (Aaᵀ)⁻¹ *ᵥ w) h0
    simp only [Matrix.mulVec_mulVec, Matrix.mulVec_zero] at h1
    rwa [Matrix.nonsing_inv_mul _ (by rwa [Matrix.det_transpose]),
      Matrix.one_mulVec] at h1
  have hq : quadForm (Eᵀ * measUpdate C R Sg * E) (Aaᵀ *ᵥ v)
      = quadForm (Aa * (Eᵀ * measUpdate C R Sg * E) * Aaᵀ) v := by
    rw [quadForm_mulVec, Matrix.transpose_transpose]
  change 0 < quadForm (Aa * (Eᵀ * measUpdate C R Sg * E) * Aaᵀ) v
  rw [← hq]
  exact hU.quadForm_pos hAv

end Corner

/-! ### The corner-kernel spectrum theorem -/

variable {ι κ κg ιa : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype κg]
  [Fintype ιa] [DecidableEq ιa]

variable {C : Matrix κ ι ℝ} {R : Matrix κ κ ℝ} {A Qw Sinf : Matrix ι ι ℝ}

/-- **The corner-kernel spectrum theorem**: at a PSD fixed point with
`Q_w = GQGᵀ`, `Q ≻ 0`, if an intertwined corner `EᵀΣ∞E` of the
covariance (with `AᵀE = EAaᵀ`, `E` injective over ℂ) kills a nonzero
vector, then `spec(Aa)` and `spec(F∞)` share an eigenvalue — the
corner's mode is left un-reflected by the filter. -/
theorem exists_common_spectrum_of_corner_kernel
    (hR : R.PosDef) (hSinf : Sinf.PosSemidef)
    (hfix : riccatiStep C R A Qw Sinf = Sinf)
    {G : Matrix ι κg ℝ} {Q : Matrix κg κg ℝ} (hQ : Q.PosDef)
    (hQw : Qw = G * Q * Gᵀ)
    {E : Matrix ι ιa ℝ} {Aa : Matrix ιa ιa ℝ}
    (hint : Aᵀ * E = E * Aaᵀ)
    (hEinj : ∀ u : ιa → ℂ, complexify E *ᵥ u = 0 → u = 0)
    {v : ιa → ℝ} (hv : v ≠ 0) (hker : (Eᵀ * Sinf * E) *ᵥ v = 0) :
    ∃ μ : ℂ, μ ∈ spectrum ℂ (complexify Aa)
      ∧ μ ∈ spectrum ℂ (complexify (errMap C R A Sinf)) := by
  classical
  -- the real facts on the corner kernel
  have hcorner : ∀ x : ιa → ℝ, (Eᵀ * Sinf * E) *ᵥ x = 0 →
      Sinf *ᵥ (E *ᵥ x) = 0 :=
    fun x hx => Matrix.PosSemidef.mulVec_eq_zero_of_conj hSinf hx
  have hinv_real : ∀ x : ιa → ℝ, (Eᵀ * Sinf * E) *ᵥ x = 0 →
      (Eᵀ * Sinf * E * Aaᵀ) *ᵥ x = (0 : Matrix ιa ιa ℝ) *ᵥ x := by
    intro x hx
    have h1 := hcorner x hx
    have h2 : Sinf *ᵥ (Aᵀ *ᵥ (E *ᵥ x)) = 0 :=
      (dare_fixed_ker_transpose_invariant hR hSinf hfix hQ hQw h1).1
    have h3 : Aᵀ *ᵥ (E *ᵥ x) = E *ᵥ (Aaᵀ *ᵥ x) := by
      rw [Matrix.mulVec_mulVec, hint, ← Matrix.mulVec_mulVec]
    rw [h3] at h2
    have h5 : (Eᵀ * Sinf * E * Aaᵀ) *ᵥ x
        = Eᵀ *ᵥ (Sinf *ᵥ (E *ᵥ (Aaᵀ *ᵥ x))) := by
      simp only [← Matrix.mulVec_mulVec]
    rw [h5, h2, Matrix.mulVec_zero, Matrix.zero_mulVec]
  have hagree_real : ∀ x : ιa → ℝ, (Eᵀ * Sinf * E) *ᵥ x = 0 →
      ((errMap C R A Sinf)ᵀ * E) *ᵥ x = (E * Aaᵀ) *ᵥ x := by
    intro x hx
    have h1 := hcorner x hx
    have h2 : Sinf *ᵥ (Aᵀ *ᵥ (E *ᵥ x)) = 0 :=
      (dare_fixed_ker_transpose_invariant hR hSinf hfix hQ hQw h1).1
    have h3 := errMap_transpose_mulVec_eq (C := C) hR hSinf h2
    calc ((errMap C R A Sinf)ᵀ * E) *ᵥ x
        = (errMap C R A Sinf)ᵀ *ᵥ (E *ᵥ x) := by
          rw [← Matrix.mulVec_mulVec]
    _ = Aᵀ *ᵥ (E *ᵥ x) := h3
    _ = (E * Aaᵀ) *ᵥ x := by
          rw [Matrix.mulVec_mulVec, hint]
  -- the complexified corner kernel
  set Kc : Submodule ℂ (ιa → ℂ) :=
    LinearMap.ker (Matrix.mulVecLin (complexify (Eᵀ * Sinf * E)))
    with hKc
  have hvKc : complexifyVec v ∈ Kc := by
    rw [hKc, LinearMap.mem_ker, Matrix.mulVecLin_apply,
      complexify_mulVec, hker, complexifyVec_zero]
  have hKcne : Kc ≠ ⊥ :=
    (Submodule.ne_bot_iff Kc).mpr ⟨complexifyVec v, hvKc,
      fun h0 => hv (complexifyVec_eq_zero_iff.mp h0)⟩
  -- the complexified corner kernel is `complexify Aaᵀ`-invariant
  have hinv : ∀ u ∈ Kc,
      Matrix.mulVecLin (complexify Aaᵀ) u ∈ Kc := by
    intro u hu
    rw [hKc, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hu ⊢
    have h := complexify_mulVec_eq_on_ker hinv_real hu
    rw [complexify_zero, Matrix.zero_mulVec, complexify_mul,
      ← Matrix.mulVec_mulVec] at h
    exact h
  -- an eigenvalue of the restriction
  have hne : Nontrivial Kc := Submodule.nontrivial_iff_ne_bot.mpr hKcne
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue
    ((Matrix.mulVecLin (complexify Aaᵀ)).restrict hinv)
  obtain ⟨⟨u, huK⟩, huvec⟩ := hμ.exists_hasEigenvector
  have hune : u ≠ 0 := by
    intro h0
    exact huvec.2 (by simp [h0])
  have heig : complexify Aaᵀ *ᵥ u = μ • u := by
    have h1 := huvec.apply_eq_smul
    have h2 := congrArg Subtype.val h1
    rw [LinearMap.restrict_apply] at h2
    simpa [Matrix.mulVecLin_apply] using h2
  -- μ is an eigenvalue of Aa
  have hμAa : μ ∈ spectrum ℂ (complexify Aa) := by
    refine Matrix.mem_spectrum_transpose_iff.mp ?_
    rw [← complexify_transpose]
    exact mem_spectrum_of_mulVec_eq_smul hune heig
  -- μ is an eigenvalue of F∞, via the embedded eigenvector
  have huKc : complexify (Eᵀ * Sinf * E) *ᵥ u = 0 := by
    have := huK
    rwa [hKc, LinearMap.mem_ker, Matrix.mulVecLin_apply] at this
  have hFeq : complexify ((errMap C R A Sinf)ᵀ)
      *ᵥ (complexify E *ᵥ u)
      = μ • (complexify E *ᵥ u) := by
    calc complexify ((errMap C R A Sinf)ᵀ) *ᵥ (complexify E *ᵥ u)
        = complexify ((errMap C R A Sinf)ᵀ * E) *ᵥ u := by
          rw [complexify_mul, ← Matrix.mulVec_mulVec]
    _ = complexify (E * Aaᵀ) *ᵥ u :=
          complexify_mulVec_eq_on_ker hagree_real huKc
    _ = complexify E *ᵥ (complexify Aaᵀ *ᵥ u) := by
          rw [complexify_mul, ← Matrix.mulVec_mulVec]
    _ = complexify E *ᵥ (μ • u) := by rw [heig]
    _ = μ • (complexify E *ᵥ u) := by
          rw [Matrix.mulVec_smul]
  have huhne : complexify E *ᵥ u ≠ 0 := fun h0 => hune (hEinj u h0)
  refine ⟨μ, hμAa, ?_⟩
  refine Matrix.mem_spectrum_transpose_iff.mp ?_
  rw [← complexify_transpose]
  exact mem_spectrum_of_mulVec_eq_smul huhne hFeq

end Estimation
