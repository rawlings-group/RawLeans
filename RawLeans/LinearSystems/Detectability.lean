/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/
import RawLeans.LinearSystems.Stability.Schur
import RawLeans.LinearSystems.Hautus
import RawLeans.Matrix.Eigen
import RawLeans.Matrix.QuadFormBounds

/-!
# Detectability and stabilizability

`(A, C)` is *detectable* when every eigenvector of `A` attached to an
eigenvalue on or outside the unit circle is seen by the output map `C`;
`(A, B)` is *stabilizable* when the transposed pair `(Aᵀ, Bᵀ)` is detectable.
These are the Hautus-style definitions, phrased directly in terms of
eigenpairs ("every unstable mode is seen").

Main results:

* `LinearSystems.IsDetectable`, `LinearSystems.IsStabilizable`: definitions;
* the classical implications `IsObservable.isDetectable` and
  `IsControllable.isStabilizable`;
* the restricted Hautus tests `isDetectable_iff_hautus` and
  `isStabilizable_iff_hautus`;
* `IsSchurStable.isDetectable_complexify`: a Schur-stable matrix is
  detectable through any output;
* the unobservable subspace of a detectable pair is stable: an orbit with
  `C Aᵏ v = 0` for every `k` decays
  (`IsDetectable.tendsto_pow_mulVec_of_forall_mul_pow_mulVec_eq_zero`,
  `IsDetectable.tendsto_pow_mulVec_of_mem_unobservableSubspace`, and the real
  form `tendsto_pow_mulVec_of_isDetectable_complexify`), because the
  restriction of `A` to the `A`-invariant unobservable subspace is Schur.

The eigenpair and spectrum facts about complex matrices that these
definitions use are in `RawLeans.Matrix.Eigen`.
-/

namespace LinearSystems

open Matrix


section GeneralIndex

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- **Detectability**: every
eigenvector of `A` whose eigenvalue satisfies `1 ≤ ‖μ‖` is detected by `C`.
Equivalently, all unobservable modes are strictly stable. -/
def IsDetectable
    (A : Matrix ι ι ℂ) (C : Matrix κ ι ℂ) : Prop :=
  ∀ (μ : ℂ) (v : ι → ℂ), 1 ≤ ‖μ‖ → A *ᵥ v = μ • v → C *ᵥ v = 0 → v = 0

/-- `(0, 0)` is detectable though not observable: its only mode, `0`, is stable. -/
example : IsDetectable (0 : Matrix (Fin 1) (Fin 1) ℂ) (0 : Matrix (Fin 1) (Fin 1) ℂ) := by
  intro μ v hμ hAv _
  rw [zero_mulVec, eq_comm, smul_eq_zero] at hAv
  exact hAv.resolve_left (by rintro rfl; norm_num at hμ)

/-- **Stabilizability**: the dual of detectability. `(A, B)` is stabilizable
when `(Aᵀ, Bᵀ)` is detectable, i.e. every left eigenvector of `A` attached to
an eigenvalue with `1 ≤ ‖μ‖` is excited by the input map `B`. -/
def IsStabilizable
    (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) : Prop :=
  IsDetectable Aᵀ Bᵀ

/-- `(0, 0)` is stabilizable though not controllable: its only mode, `0`, is stable. -/
example : IsStabilizable (0 : Matrix (Fin 1) (Fin 1) ℂ) (0 : Matrix (Fin 1) (Fin 1) ℂ) := by
  intro μ v hμ hAv _
  rw [transpose_zero, zero_mulVec, eq_comm, smul_eq_zero] at hAv
  exact hAv.resolve_left (by rintro rfl; norm_num at hμ)

omit [DecidableEq ι] [Fintype κ] in
/-- Stabilizability is insensitive to the sign of the input matrix. -/
lemma IsStabilizable.neg {A : Matrix ι ι ℂ} {B : Matrix ι κ ℂ}
    (h : IsStabilizable A B) : IsStabilizable A (-B) := by
  intro μ v hμ hAv hBv
  refine h μ v hμ hAv ?_
  rw [Matrix.transpose_neg, Matrix.neg_mulVec, neg_eq_zero] at hBv
  exact hBv

omit [DecidableEq ι] [Fintype κ] in
/-- Detectability is invariant under a symmetric state reindexing. -/
lemma isDetectable_submatrix_equiv {ι2 : Type*} [Fintype ι2]
    (e : ι ≃ ι2)
    {A : Matrix ι ι ℝ} {C : Matrix κ ι ℝ} :
    IsDetectable (complexify (A.submatrix ⇑e.symm ⇑e.symm))
        (complexify (C.submatrix id ⇑e.symm))
      ↔ IsDetectable (complexify A) (complexify C) := by
  have hA : complexify (A.submatrix ⇑e.symm ⇑e.symm)
      = (complexify A).submatrix ⇑e.symm ⇑e.symm := rfl
  have hC : complexify (C.submatrix id ⇑e.symm)
      = (complexify C).submatrix id ⇑e.symm := rfl
  constructor
  · intro hd μ v hμ hAv hCv
    set w : ι2 → ℂ := v ∘ ⇑e.symm with hw
    have hwe : w ∘ ⇑e = v := by
      funext i
      simp [hw]
    have h1 : complexify (A.submatrix ⇑e.symm ⇑e.symm) *ᵥ w = μ • w := by
      rw [hA, Matrix.submatrix_mulVec_equiv]
      simp only [Equiv.symm_symm]
      rw [hwe]
      funext i
      simp [hw, hAv]
    have h2 : complexify (C.submatrix id ⇑e.symm) *ᵥ w = 0 := by
      rw [hC, Matrix.submatrix_mulVec_equiv]
      simp only [Equiv.symm_symm]
      rw [hwe]
      funext i
      simp [hCv]
    have h3 := hd μ w hμ h1 h2
    funext i
    have h4 := congrFun h3 (e i)
    simpa [hw] using h4
  · intro hd μ w hμ hAw hCw
    set v : ι → ℂ := w ∘ ⇑e with hv
    have hve : w = v ∘ ⇑e.symm := by
      funext i
      simp [hv]
    have h3 : (v ∘ ⇑e.symm) ∘ ⇑e.symm.symm = v := by
      funext j
      simp
    have h1 : complexify A *ᵥ v = μ • v := by
      rw [hA, Matrix.submatrix_mulVec_equiv, hve, h3] at hAw
      funext i
      have h2 := congrFun hAw (e i)
      simpa [hve] using h2
    have h2 : complexify C *ᵥ v = 0 := by
      rw [hC, Matrix.submatrix_mulVec_equiv, hve, h3] at hCw
      funext i
      exact congrFun hCw i
    have h3 := hd μ v hμ h1 h2
    rw [hve, h3]
    funext i
    simp

/-! ### The classical implications and the Hautus tests -/

omit [Fintype κ] in
/-- Observability implies detectability. -/
theorem IsObservable.isDetectable
    {A : Matrix ι ι ℂ} {C : Matrix κ ι ℂ}
    (h : IsObservable A C) : IsDetectable A C := by
  intro μ v _ hAv hCv
  refine h v fun k => ?_
  rw [← Matrix.mulVec_mulVec, Matrix.pow_mulVec_eq_pow_smul_of_mulVec_eq_smul hAv,
    Matrix.mulVec_smul, hCv, smul_zero]

/-- Controllability implies stabilizability. -/
theorem IsControllable.isStabilizable
    {A : Matrix ι ι ℂ} {B : Matrix ι κ ℂ}
    (h : IsControllable A B) : IsStabilizable A B :=
  ((isControllable_iff_isObservable_transpose A B).mp h).isDetectable

omit [Fintype κ] in
/-- Hautus test for detectability: the Hautus observability block
`[μI - A; C]` has trivial kernel at every `μ` on or outside the unit
circle. -/
theorem isDetectable_iff_hautus
    (A : Matrix ι ι ℂ) (C : Matrix κ ι ℂ) :
    IsDetectable A C
      ↔ ∀ μ : ℂ, 1 ≤ ‖μ‖ →
          LinearMap.ker (hautusObservabilityMatrix A C μ).mulVecLin = ⊥ := by
  constructor
  · intro h μ hμ
    rw [Matrix.ker_mulVecLin_eq_bot_iff]
    intro v hv
    rw [hautusObservabilityMatrix_mulVec_eq_zero_iff] at hv
    exact h μ v hμ hv.1 hv.2
  · intro h μ v hμ hAv hCv
    have hker := (Matrix.ker_mulVecLin_eq_bot_iff).mp (h μ hμ)
    exact hker v ((hautusObservabilityMatrix_mulVec_eq_zero_iff A C μ v).mpr
      ⟨hAv, hCv⟩)

/-- Hautus test for stabilizability: the Hautus controllability block
`[μI - A | B]` has full row rank at every `μ` on or outside the unit
circle. -/
theorem isStabilizable_iff_hautus
    (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) :
    IsStabilizable A B
      ↔ ∀ μ : ℂ, 1 ≤ ‖μ‖ →
          (hautusControllabilityMatrix A B μ).rank = Fintype.card ι := by
  rw [IsStabilizable, isDetectable_iff_hautus]
  refine forall_congr' fun μ => imp_congr_right fun _ => ?_
  rw [LinearMap.ker_eq_bot, Matrix.coe_mulVecLin,
    ← Matrix.rank_eq_card_width_iff_injective_mulVec,
    ← hautusControllabilityMatrix_transpose,
    Matrix.rank_transpose]

omit [Fintype κ] in
/-- A Schur-stable real matrix is detectable through any output map: there
are no modes on or outside the unit circle to detect. -/
theorem IsSchurStable.isDetectable_complexify
    {A : Matrix ι ι ℝ} (hA : IsSchurStable A)
    (C : Matrix κ ι ℝ) :
    IsDetectable (complexify A) (complexify C) := by
  intro μ v hμ hAv _
  by_contra hv
  exact absurd hμ (not_le.mpr (hA μ (mem_spectrum_of_mulVec_eq_smul hv hAv)))

end GeneralIndex

end LinearSystems

/-! ### Unobservable orbits of a detectable pair decay -/

namespace LinearSystems

open Matrix Filter Topology

open scoped Matrix.Norms.Operator

variable {ι π : Type*} [Fintype ι] [DecidableEq ι]

/-- **Unobservable orbits of a detectable pair decay.** If `(A, C)` is
detectable and `C Aᵏ v = 0` for every `k`, then `Aᵏ v → 0`. -/
theorem IsDetectable.tendsto_pow_mulVec_of_forall_mul_pow_mulVec_eq_zero
    {A : Matrix ι ι ℂ} {C : Matrix π ι ℂ} (hdet : IsDetectable A C) {v : ι → ℂ}
    (hv : ∀ k : ℕ, (C * A ^ k) *ᵥ v = 0) :
    Tendsto (fun k => A ^ k *ᵥ v) atTop (𝓝 0) := by
  classical
  -- the orbit-unobservable subspace `N` is `A`-invariant
  set N : Submodule ℂ (ι → ℂ) := ⨅ k : ℕ, LinearMap.ker (C * A ^ k).mulVecLin with hN
  have hmemN : ∀ w, w ∈ N ↔ ∀ k, (C * A ^ k) *ᵥ w = 0 := fun w => by
    simp [hN, Submodule.mem_iInf, LinearMap.mem_ker]
  have hNinv : ∀ w ∈ N, A.mulVecLin w ∈ N := fun w hw => by
    rw [hmemN] at hw ⊢
    intro k
    rw [mulVecLin_apply, mulVec_mulVec, Matrix.mul_assoc, ← pow_succ]
    exact hw (k + 1)
  -- the restriction of `A` to `N` has its spectrum in the open unit disc
  set f : Module.End ℂ N := A.mulVecLin.restrict hNinv with hf
  have hspec : ∀ μ ∈ spectrum ℂ f, ‖μ‖ < 1 := by
    intro μ hμ
    by_contra hge
    obtain ⟨w, hw⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hμ).exists_hasEigenvector
    have hAw : A *ᵥ (w : ι → ℂ) = μ • (w : ι → ℂ) := congrArg Subtype.val hw.apply_eq_smul
    have hCw : C *ᵥ (w : ι → ℂ) = 0 := by
      simpa using (hmemN w).mp w.2 0
    exact hw.2 (Subtype.ext (hdet μ w (not_lt.mp hge) hAw hCw))
  -- in a basis of `N` the restriction is a Schur matrix `F`, whose powers decay
  set b := Module.finBasis ℂ N
  set F := LinearMap.toMatrix b b f with hF
  have hFspec : ∀ μ ∈ spectrum ℂ F, ‖μ‖ < 1 := fun μ hμ =>
    hspec μ (by rwa [← AlgEquiv.spectrum_eq (LinearMap.toMatrixAlgEquiv b) f])
  obtain ⟨c, ρ, -, hρ0, hρ1, hpow⟩ := exists_norm_pow_le_of_spectrum_lt_one hFspec
  have hFpow : Tendsto (fun k => F ^ k) atTop (𝓝 0) := by
    refine squeeze_zero_norm hpow ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).const_mul c
  -- the orbit of `v` in `N` is carried by the powers of `F`
  set x : N := ⟨v, (hmemN v).mpr hv⟩
  have horbit : ∀ k, A ^ k *ᵥ v = ((b.equivFun.symm (F ^ k *ᵥ b.equivFun x) : N) : ι → ℂ) := by
    intro k
    have hfk : ∀ k, (((f ^ k) x : N) : ι → ℂ) = A ^ k *ᵥ v := by
      intro k
      induction k with
      | zero => simp [x]
      | succ k ih =>
        rw [pow_succ', Module.End.mul_apply, hf, LinearMap.coe_restrict_apply, ih,
          mulVecLin_apply, mulVec_mulVec, ← pow_succ']
    rw [← hfk k, hF, LinearMap.toMatrix_pow, Module.Basis.equivFun_apply,
      LinearMap.toMatrix_mulVec_repr, ← Module.Basis.equivFun_apply, LinearEquiv.symm_apply_apply]
  have hcoord : Tendsto (fun k => F ^ k *ᵥ b.equivFun x) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ((continuous_id.matrix_mulVec continuous_const).tendsto 0).comp hFpow
  have hsymm : Continuous b.equivFun.symm.toLinearMap :=
    LinearMap.continuous_of_finiteDimensional _
  have hN0 := (continuous_subtype_val.comp hsymm).tendsto 0 |>.comp hcoord
  simp only [Function.comp_def, map_zero, ZeroMemClass.coe_zero, LinearEquiv.coe_coe] at hN0
  simpa only [horbit] using hN0

/-- **The unobservable subspace of a detectable pair is stable**: if `(A, C)`
is detectable and `v ∈ unobservableSubspace A C`, then `Aᵏ v → 0`.
Cayley–Hamilton (`mul_pow_mulVec_eq_zero_of_forall_lt_card`) extends the
vanishing output from the window of `card ι` steps to the whole orbit. -/
theorem IsDetectable.tendsto_pow_mulVec_of_mem_unobservableSubspace
    {A : Matrix ι ι ℂ} {C : Matrix π ι ℂ} (hdet : IsDetectable A C) {v : ι → ℂ}
    (hv : v ∈ unobservableSubspace A C) :
    Tendsto (fun k => A ^ k *ᵥ v) atTop (𝓝 0) :=
  hdet.tendsto_pow_mulVec_of_forall_mul_pow_mulVec_eq_zero
    (mul_pow_mulVec_eq_zero_of_forall_lt_card A C fun k hk =>
      (mem_unobservableSubspace_iff v).mp hv ⟨k, hk⟩)

/-- **Real unobservable orbits of a detectable pair decay.** If the
complexification of the real pair `(A, C)` is detectable and `C Aᵏ v = 0` for
every `k`, then `Aᵏ v → 0`. -/
theorem tendsto_pow_mulVec_of_isDetectable_complexify {A : Matrix ι ι ℝ} {C : Matrix π ι ℝ}
    (hdet : IsDetectable (complexify A) (complexify C)) {v : ι → ℝ}
    (hv : ∀ k : ℕ, (C * A ^ k) *ᵥ v = 0) :
    Tendsto (fun k => A ^ k *ᵥ v) atTop (𝓝 0) := by
  have hvℂ : ∀ k : ℕ, (complexify C * complexify A ^ k) *ᵥ complexifyVec v = 0 := fun k => by
    rw [← complexify_pow, ← complexify_mul, complexify_mulVec, hv k, complexifyVec_zero]
  have hℂ := hdet.tendsto_pow_mulVec_of_forall_mul_pow_mulVec_eq_zero hvℂ
  rw [tendsto_zero_iff_norm_tendsto_zero] at hℂ ⊢
  refine hℂ.congr fun k => ?_
  rw [← complexify_pow, complexify_mulVec, norm_complexifyVec]

/-- The zero output sees nothing, and the zero matrix is detectable through it:
the orbit of every vector under `0` decays. -/
example (v : Fin 1 → ℂ) :
    Tendsto (fun k => (0 : Matrix (Fin 1) (Fin 1) ℂ) ^ k *ᵥ v) atTop (𝓝 0) := by
  refine IsDetectable.tendsto_pow_mulVec_of_forall_mul_pow_mulVec_eq_zero
    (C := (0 : Matrix (Fin 1) (Fin 1) ℂ)) ?_ fun k => by simp
  intro μ w hμ hAw _
  rw [zero_mulVec, eq_comm, smul_eq_zero] at hAw
  exact hAw.resolve_left (by rintro rfl; norm_num at hμ)

end LinearSystems
