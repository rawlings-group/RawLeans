/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/
import RawLeans.Matrix.Complexify
import RawLeans.Matrix.Recurrence
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Polynomial.Basic

/-!
# The stable/antistable split of a matrix

* `Matrix.charpolyFactor M P` collects the roots of `χ_M` that pass a test `P`,
  with multiplicity; `χ_M` is the product of the factors for `P` and `¬P`,
  which are coprime, and for a real matrix and a conjugation-closed test the
  factor has conjugation-invariant coefficients
  (`Matrix.charpolyFactor_complexify_map_conj`);
* `Matrix.charpolyStable M` collects the roots of `χ_M` in the open unit disc
  and `Matrix.charpolyAntistable M` the rest, so
  `χ_M = charpolyStable M · charpolyAntistable M` with coprime factors;
* for a real matrix `A`, `Matrix.exists_real_split` gives real Bezout
  projections `Ps + Pa = 1` separating the open-disc and closed-exterior
  spectra: the complex projections built from the two factors are invariant
  under entrywise conjugation, because the root multiset is
  conjugation-invariant and the projection does not depend on the Bezout
  certificate (a Cayley–Hamilton divisibility argument), hence they have real
  entries;
* `Matrix.stabProj`, `Matrix.antiProj` and the stable subspace
  `Matrix.stableSubspace A = range (stabProj A)`.
-/

namespace Matrix

open Polynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The factor of the characteristic polynomial selected by a test -/

section Factor

/-- The factor of the characteristic polynomial `χ_M` collecting the roots
that pass the test `P`, with multiplicity: `∏_{μ ∈ roots χ_M, P μ} (X − μ)`. -/
noncomputable def charpolyFactor (M : Matrix ι ι ℂ) (P : ℂ → Prop) [DecidablePred P] :
    ℂ[X] :=
  ((M.charpoly.roots.filter P).map fun μ => X - C μ).prod

variable (M : Matrix ι ι ℂ) (P : ℂ → Prop) [DecidablePred P]

/-- The selected factor is monic. -/
lemma charpolyFactor_monic : (charpolyFactor M P).Monic :=
  monic_multisetProd_X_sub_C _

/-- The characteristic polynomial is the product of the factors for `P` and
for `¬P`. -/
lemma charpolyFactor_mul_charpolyFactor_not :
    charpolyFactor M P * charpolyFactor M (fun μ => ¬ P μ) = M.charpoly := by
  have hcard : Multiset.card M.charpoly.roots = M.charpoly.natDegree :=
    splits_iff_card_roots.mp (IsAlgClosed.splits M.charpoly)
  have hfactorization := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  rw [M.charpoly_monic.leadingCoeff, C_1, one_mul] at hfactorization
  unfold charpolyFactor
  rw [← Multiset.prod_add, ← Multiset.map_add, Multiset.filter_add_not, hfactorization]

variable {M P}

/-- Every root of the selected factor passes the test. -/
lemma of_isRoot_charpolyFactor {μ : ℂ} (h : (charpolyFactor M P).IsRoot μ) : P μ := by
  unfold charpolyFactor at h
  rw [IsRoot.def, eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.map_map,
    Multiset.mem_map] at h
  obtain ⟨ν, hν, hzero⟩ := h
  have hμν : μ = ν := by
    simpa [sub_eq_zero] using hzero
  exact hμν ▸ (Multiset.mem_filter.mp hν).2

variable (M P)

/-- The factors for `P` and for `¬P` are coprime: no root passes and fails
the test. -/
lemma isCoprime_charpolyFactor_not :
    IsCoprime (charpolyFactor M P) (charpolyFactor M fun μ => ¬ P μ) := by
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := ℂ) ℂ]
  intro a
  by_contra h
  rw [not_or, not_not, not_not, coe_aeval_eq_eval] at h
  exact of_isRoot_charpolyFactor (P := fun μ => ¬ P μ) h.2 (of_isRoot_charpolyFactor h.1)

/-- The characteristic polynomial of a complexified real matrix is the
complexified characteristic polynomial. -/
lemma charpoly_complexify (A : Matrix ι ι ℝ) :
    (complexify A).charpoly = A.charpoly.map Complex.ofRealHom := by
  rw [← charpoly_map A Complex.ofRealHom]
  rfl

/-- The factor selected by a conjugation-closed test has conjugation-invariant
coefficients: conjugation permutes the roots of a real characteristic
polynomial and preserves the selection. -/
lemma charpolyFactor_complexify_map_conj (A : Matrix ι ι ℝ) (P : ℂ → Prop) [DecidablePred P]
    (hP : ∀ μ, P (starRingEnd ℂ μ) ↔ P μ) :
    (charpolyFactor (complexify A) P).map (starRingEnd ℂ) = charpolyFactor (complexify A) P := by
  -- the characteristic polynomial and its root multiset are conjugation-invariant
  have hcharpoly : (complexify A).charpoly.map (starRingEnd ℂ) = (complexify A).charpoly := by
    rw [charpoly_complexify, Polynomial.map_map]
    congr 1
    ext x
    simp [Complex.conj_ofReal]
  have hroots : (complexify A).charpoly.roots.map (starRingEnd ℂ)
      = (complexify A).charpoly.roots := by
    have hcard : Multiset.card (complexify A).charpoly.roots
        = (complexify A).charpoly.natDegree :=
      splits_iff_card_roots.mp (IsAlgClosed.splits _)
    have h := roots_map_of_injective_of_card_eq_natDegree (RingHom.injective (starRingEnd ℂ))
      hcard
    rwa [hcharpoly] at h
  -- conjugation sends the factor `X − μ` to `X − μ̄`
  unfold charpolyFactor
  have hprod := map_multiset_prod (mapRingHom (starRingEnd ℂ))
    (((complexify A).charpoly.roots.filter P).map fun μ => X - C μ)
  simp only [coe_mapRingHom] at hprod
  rw [hprod, Multiset.map_map]
  have hfactor : ((fun x => Polynomial.map (starRingEnd ℂ) x) ∘ fun μ => X - C μ)
      = (fun μ => X - C μ) ∘ (starRingEnd ℂ) := by
    funext μ
    simp
  rw [hfactor, ← Multiset.map_map]
  congr 2
  -- selecting commutes with conjugation, and the roots are conjugation-invariant
  have hfilter : ((complexify A).charpoly.roots.filter P).map (starRingEnd ℂ)
      = ((complexify A).charpoly.roots.map (starRingEnd ℂ)).filter P := by
    rw [Multiset.filter_map]
    congr 1
    exact Multiset.filter_congr fun μ _ => (hP μ).symm
  rw [hfilter, hroots]

end Factor

/-! ### The stable and antistable factors -/

/-- The stable factor of the characteristic polynomial: the roots in the open
unit disc. -/
noncomputable def charpolyStable (M : Matrix ι ι ℂ) : Polynomial ℂ :=
  charpolyFactor M fun μ => ‖μ‖ < 1

/-- The antistable factor of the characteristic polynomial: the roots off the
open unit disc. -/
noncomputable def charpolyAntistable (M : Matrix ι ι ℂ) : Polynomial ℂ :=
  charpolyFactor M fun μ => ¬ ‖μ‖ < 1

/-- The stable factor is the factor selected by the open unit disc. -/
lemma charpolyStable_eq_charpolyFactor (M : Matrix ι ι ℂ) :
    charpolyStable M = charpolyFactor M (fun μ => ‖μ‖ < 1) := rfl

/-- The antistable factor is the factor selected by the complement of the
open unit disc. -/
lemma charpolyAntistable_eq_charpolyFactor (M : Matrix ι ι ℂ) :
    charpolyAntistable M = charpolyFactor M (fun μ => ¬ ‖μ‖ < 1) := rfl

/-- The characteristic polynomial factors as the stable times the antistable
factor: `χ_M = χ_M^s · χ_M^a`. -/
lemma charpolyStable_mul_charpolyAntistable (M : Matrix ι ι ℂ) :
    charpolyStable M * charpolyAntistable M = M.charpoly :=
  charpolyFactor_mul_charpolyFactor_not M _

/-- Every root of the stable factor lies in the open unit disc. -/
lemma norm_lt_one_of_isRoot_charpolyStable {M : Matrix ι ι ℂ} {μ : ℂ}
    (h : (charpolyStable M).IsRoot μ) : ‖μ‖ < 1 :=
  of_isRoot_charpolyFactor h

/-- No root of the antistable factor lies in the open unit disc. -/
lemma not_norm_lt_one_of_isRoot_charpolyAntistable {M : Matrix ι ι ℂ} {μ : ℂ}
    (h : (charpolyAntistable M).IsRoot μ) : ¬ ‖μ‖ < 1 :=
  of_isRoot_charpolyFactor (P := fun μ => ¬ ‖μ‖ < 1) h

/-- The stable and antistable factors are coprime. -/
lemma isCoprime_charpolyStable_charpolyAntistable (M : Matrix ι ι ℂ) :
    IsCoprime (charpolyStable M) (charpolyAntistable M) :=
  isCoprime_charpolyFactor_not M _

/-- Polynomial calculus on an eigenvector. -/
lemma aeval_mulVec_of_mulVec_eq_smul {M : Matrix ι ι ℂ} {μ : ℂ}
    {w : ι → ℂ} (hw : M *ᵥ w = μ • w) (p : Polynomial ℂ) :
    Polynomial.aeval M p *ᵥ w = Polynomial.eval μ p • w := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Matrix.add_mulVec, hp, hq, Polynomial.eval_add,
      add_smul]
  | monomial n a =>
    have hpow : ∀ k : ℕ, M ^ k *ᵥ w = μ ^ k • w :=
      Matrix.pow_mulVec_eq_pow_smul_of_mulVec_eq_smul hw
    have hscalar_matrix_action : (algebraMap ℂ (Matrix ι ι ℂ)) a *ᵥ w
        = a • w := by
      rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
        Matrix.one_mulVec]
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial,
      ← Matrix.mulVec_mulVec, hpow, Matrix.mulVec_smul, hscalar_matrix_action, smul_smul]
    congr 1
    ring

/-- Evaluating a polynomial commutes with transposition: `p(M)ᵀ = p(Mᵀ)`. -/
lemma aeval_transpose (M : Matrix ι ι ℂ) (p : Polynomial ℂ) :
    (Polynomial.aeval M p)ᵀ = Polynomial.aeval Mᵀ p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, Matrix.transpose_add, hp, hq, map_add]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial,
      Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.one_mul,
      Matrix.transpose_smul, Matrix.transpose_pow]

/-! ### The real spectral split -/

/-- The stable factor is conjugation-invariant. -/
private lemma charpolyStable_complexify_conj (A : Matrix ι ι ℝ) :
    (charpolyStable (complexify A)).map (starRingEnd ℂ)
      = charpolyStable (complexify A) :=
  charpolyFactor_complexify_map_conj A (fun μ => ‖μ‖ < 1) (fun μ => by simp)

/-- The antistable factor is conjugation-invariant. -/
private lemma charpolyAntistable_complexify_conj (A : Matrix ι ι ℝ) :
    (charpolyAntistable (complexify A)).map (starRingEnd ℂ)
      = charpolyAntistable (complexify A) :=
  charpolyFactor_complexify_map_conj A (fun μ => ¬ ‖μ‖ < 1) (fun μ => by simp)

/-- The spectral projection does not depend on the Bezout certificate
(a Cayley–Hamilton divisibility argument). -/
private lemma bezout_proj_indep (M : Matrix ι ι ℂ)
    {u v u' v' : Polynomial ℂ}
    (h : u * charpolyStable M + v * charpolyAntistable M = 1)
    (h' : u' * charpolyStable M + v' * charpolyAntistable M = 1) :
    Polynomial.aeval M (v * charpolyAntistable M)
      = Polynomial.aeval M (v' * charpolyAntistable M) := by
  -- Two certificates differ by a multiple of the factors.
  have hdiff : (v - v') * charpolyAntistable M = (u' - u) * charpolyStable M := by
    linear_combination h - h'
  -- The factors are coprime, so the stable factor divides `v - v'`.
  have hstab_dvd : charpolyStable M ∣ v - v' :=
    (isCoprime_charpolyStable_charpolyAntistable M).dvd_of_dvd_mul_right
      ⟨u' - u, by rw [hdiff]; ring⟩
  obtain ⟨w, hw⟩ := hstab_dvd
  -- Hence the two projections differ by a multiple of `stab · anti`, the
  -- characteristic polynomial, which Cayley–Hamilton annihilates.
  have hcharpoly : v * charpolyAntistable M - v' * charpolyAntistable M = w * M.charpoly := by
    rw [← charpolyStable_mul_charpolyAntistable M]
    linear_combination charpolyAntistable M * hw
  have hzero : Polynomial.aeval M (v * charpolyAntistable M)
      - Polynomial.aeval M (v' * charpolyAntistable M) = 0 := by
    rw [← map_sub, hcharpoly, map_mul, Matrix.aeval_self_charpoly, mul_zero]
  exact sub_eq_zero.mp hzero

/-- Entrywise conjugation of a polynomial in a matrix: evaluate the
conjugated polynomial at the conjugated matrix. -/
private lemma map_conj_aeval (M : Matrix ι ι ℂ) (p : Polynomial ℂ) :
    (Polynomial.aeval M p).map (starRingEnd ℂ)
      = Polynomial.aeval (M.map (starRingEnd ℂ))
          (p.map (starRingEnd ℂ)) := by
  -- Entrywise conjugation is a ring homomorphism of matrices, and a ring
  -- homomorphism commutes with polynomial evaluation: it lands at the
  -- conjugated matrix along the conjugated scalar embedding, which is the
  -- scalar embedding of the conjugated coefficients.
  change (starRingEnd ℂ).mapMatrix (Polynomial.aeval M p) = _
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂,
    Polynomial.eval₂_map]
  congr 1
  refine RingHom.ext fun c => ?_
  change (algebraMap ℂ (Matrix ι ι ℂ) c).map (starRingEnd ℂ)
    = algebraMap ℂ (Matrix ι ι ℂ) ((starRingEnd ℂ) c)
  rw [Matrix.algebraMap_eq_diagonal, Matrix.algebraMap_eq_diagonal,
    Matrix.diagonal_map (map_zero _)]
  rfl

/-- **The real spectral split**: real Bezout projections
separating the open-disc and closed-exterior spectra of a real
matrix. -/
theorem exists_real_split (A : Matrix ι ι ℝ) :
    ∃ Ps Pa : Matrix ι ι ℝ,
      Ps + Pa = 1 ∧
      A * Ps = Ps * A ∧ A * Pa = Pa * A ∧
      Ps * Ps = Ps ∧ Pa * Pa = Pa ∧
      Polynomial.aeval (complexify A) (charpolyStable (complexify A))
        * complexify Ps = 0 ∧
      Polynomial.aeval (complexify A) (charpolyAntistable (complexify A))
        * complexify Pa = 0 := by
  classical
  -- (1) Over `ℂ`, a Bezout certificate `u·stab + v·anti = 1` for the coprime
  -- factors gives the stable projection `Psc = (v·anti)(M)`.
  set M : Matrix ι ι ℂ := complexify A with hM
  obtain ⟨u, v, huv⟩ := isCoprime_charpolyStable_charpolyAntistable M
  set Psc : Matrix ι ι ℂ :=
    Polynomial.aeval M (v * charpolyAntistable M) with hPsc
  -- (2) Conjugating the certificate gives another certificate, because the
  -- factors are real; the projection does not depend on the certificate, so
  -- it is conjugation-invariant.
  have hMconj : M.map (starRingEnd ℂ) = M := by
    funext i j
    simp [hM, Matrix.map_apply, complexify_apply, Complex.conj_ofReal]
  have hmap_v_anti : (v.map (starRingEnd ℂ)) * charpolyAntistable M
      = ((v * charpolyAntistable M).map (starRingEnd ℂ)) := by
    rw [Polynomial.map_mul, charpolyAntistable_complexify_conj]
  have hconjBezoutPair :
      (u.map (starRingEnd ℂ)) * charpolyStable M
        + (v.map (starRingEnd ℂ)) * charpolyAntistable M = 1 := by
    have hconj_cert := congrArg (Polynomial.map (starRingEnd ℂ)) huv
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_one] at hconj_cert
    rw [← charpolyStable_complexify_conj A, ← charpolyAntistable_complexify_conj A]
    exact hconj_cert
  have hconj : Psc.map (starRingEnd ℂ) = Psc := by
    rw [hPsc, map_conj_aeval, hMconj, ← hmap_v_anti]
    exact bezout_proj_indep M hconjBezoutPair huv
  -- (3) A conjugation-invariant matrix has real entries: its real part
  -- complexifies back to it.
  set Ps : Matrix ι ι ℝ := Matrix.of fun i j => (Psc i j).re
  have hPsC : complexify Ps = Psc := by
    funext i j
    have hfixed : (starRingEnd ℂ) (Psc i j) = Psc i j := by
      have := congrFun (congrFun hconj i) j
      simpa [Matrix.map_apply] using this
    have him_zero : (Psc i j).im = 0 := Complex.conj_eq_iff_im.mp hfixed
    change ((Psc i j).re : ℂ) = Psc i j
    rw [← Complex.re_add_im (Psc i j), him_zero]
    simp
  -- (4) The identities over `ℂ`: `Psc` is a polynomial in `M`, so it commutes
  -- with `M`; idempotence and the two factor annihilations each reduce to a
  -- multiple of `stab · anti`, the characteristic polynomial.
  have hcommP : ∀ p : Polynomial ℂ,
      M * Polynomial.aeval M p = Polynomial.aeval M p * M := by
    intro p
    have hleft : M * Polynomial.aeval M p
        = Polynomial.aeval M (Polynomial.X * p) := by
      rw [map_mul, Polynomial.aeval_X]
    have hright : Polynomial.aeval M p * M
        = Polynomial.aeval M (p * Polynomial.X) := by
      rw [map_mul, Polynomial.aeval_X]
    rw [hleft, hright, mul_comm p Polynomial.X]
  have hchar0 : Polynomial.aeval M M.charpoly = 0 :=
    Matrix.aeval_self_charpoly M
  have hfactors_zero : Polynomial.aeval M (charpolyStable M * charpolyAntistable M)
      = (0 : Matrix ι ι ℂ) := by
    rw [charpolyStable_mul_charpolyAntistable]
    exact hchar0
  have hPsc2 : Psc * Psc = Psc := by
    have hidem_poly :
        (v * charpolyAntistable M) * (v * charpolyAntistable M) - v * charpolyAntistable M
        = -(v * u) * (charpolyStable M * charpolyAntistable M) := by
      have hcert : v * charpolyAntistable M - 1 = -(u * charpolyStable M) := by
        linear_combination huv
      calc (v * charpolyAntistable M) * (v * charpolyAntistable M) - v * charpolyAntistable M
          = (v * charpolyAntistable M) * (v * charpolyAntistable M - 1) := by ring
      _ = (v * charpolyAntistable M) * (-(u * charpolyStable M)) := by rw [hcert]
      _ = -(v * u) * (charpolyStable M * charpolyAntistable M) := by ring
    have hidem_sub : Psc * Psc - Psc = 0 := by
      change Polynomial.aeval M (v * charpolyAntistable M)
          * Polynomial.aeval M (v * charpolyAntistable M)
          - Polynomial.aeval M (v * charpolyAntistable M) = 0
      rw [← map_mul, ← map_sub, hidem_poly, map_mul, hfactors_zero, mul_zero]
    exact sub_eq_zero.mp hidem_sub
  have hMPsc : M * Psc = Psc * M := hcommP _
  have hstabPsc : Polynomial.aeval M (charpolyStable M) * Psc = 0 := by
    rw [hPsc, ← map_mul,
      show charpolyStable M * (v * charpolyAntistable M)
        = v * (charpolyStable M * charpolyAntistable M) from by ring,
      charpolyStable_mul_charpolyAntistable, map_mul, hchar0, mul_zero]
  have hantiPac : Polynomial.aeval M (charpolyAntistable M) * (1 - Psc) = 0 := by
    -- the complementary projection is `(u·stab)(M)`
    have hcompl : (1 : Matrix ι ι ℂ) - Psc
        = Polynomial.aeval M (u * charpolyStable M) := by
      have hsum : Polynomial.aeval M (u * charpolyStable M) + Psc = 1 := by
        rw [hPsc, ← map_add, huv, map_one]
      rw [← hsum]
      abel
    rw [hcompl, ← map_mul,
      show charpolyAntistable M * (u * charpolyStable M)
        = u * (charpolyStable M * charpolyAntistable M) from by ring,
      charpolyStable_mul_charpolyAntistable, map_mul, hchar0, mul_zero]
  -- (5) Descend to `ℝ` through the injective complexification, with
  -- `Pa = 1 - Ps`.
  have hcplxSub : complexify (1 - Ps) = 1 - complexify Ps := by
    funext i j
    simp [complexify_apply, Matrix.sub_apply, Matrix.one_apply,
      apply_ite]
  refine ⟨Ps, 1 - Ps, by abel, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine complexify_injective ?_
    rw [complexify_mul, complexify_mul, hPsC]
    exact hMPsc
  · refine complexify_injective ?_
    rw [complexify_mul, complexify_mul, hcplxSub, hPsC,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
      hMPsc]
  · refine complexify_injective ?_
    rw [complexify_mul, hPsC]
    exact hPsc2
  · refine complexify_injective ?_
    rw [complexify_mul, hcplxSub, hPsC]
    have hcompl_sq : (1 - Psc) * (1 - Psc)
        = 1 - Psc - (Psc - Psc * Psc) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
        Matrix.mul_one]
    rw [hcompl_sq, hPsc2, sub_self, sub_zero]
  · rw [hPsC]
    exact hstabPsc
  · rw [hcplxSub, hPsC]
    exact hantiPac

/-! ### The projections as definitions -/

/-- The real stable spectral projection (chosen). -/
noncomputable def stabProj (A : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  (exists_real_split A).choose

/-- The real antistable spectral projection (chosen). -/
noncomputable def antiProj (A : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  (exists_real_split A).choose_spec.choose

/-- The stable and antistable projections sum to the identity. -/
lemma stabProj_add_antiProj (A : Matrix ι ι ℝ) :
    stabProj A + antiProj A = 1 :=
  (exists_real_split A).choose_spec.choose_spec.1

/-- The stable projection commutes with `A`. -/
lemma stabProj_comm (A : Matrix ι ι ℝ) :
    A * stabProj A = stabProj A * A :=
  (exists_real_split A).choose_spec.choose_spec.2.1

/-- The antistable projection commutes with `A`. -/
lemma antiProj_comm (A : Matrix ι ι ℝ) :
    A * antiProj A = antiProj A * A :=
  (exists_real_split A).choose_spec.choose_spec.2.2.1

/-- The stable projection is idempotent. -/
lemma stabProj_mul_self (A : Matrix ι ι ℝ) :
    stabProj A * stabProj A = stabProj A :=
  (exists_real_split A).choose_spec.choose_spec.2.2.2.1

/-- The antistable projection is idempotent. -/
lemma antiProj_mul_self (A : Matrix ι ι ℝ) :
    antiProj A * antiProj A = antiProj A :=
  (exists_real_split A).choose_spec.choose_spec.2.2.2.2.1

/-- The stable factor of `χ_A` annihilates the range of the stable projection:
`χ_A^s(A) Ps = 0` (over `ℂ`). -/
lemma aeval_charpolyStable_mul_stabProj (A : Matrix ι ι ℝ) :
    Polynomial.aeval (complexify A) (charpolyStable (complexify A))
      * complexify (stabProj A) = 0 :=
  (exists_real_split A).choose_spec.choose_spec.2.2.2.2.2.1

/-- The antistable factor of `χ_A` annihilates the range of the antistable
projection: `χ_A^a(A) Pa = 0` (over `ℂ`). -/
lemma aeval_charpolyAntistable_mul_antiProj (A : Matrix ι ι ℝ) :
    Polynomial.aeval (complexify A) (charpolyAntistable (complexify A))
      * complexify (antiProj A) = 0 :=
  (exists_real_split A).choose_spec.choose_spec.2.2.2.2.2.2

/-- The real stable subspace. -/
noncomputable def stableSubspace (A : Matrix ι ι ℝ) :
    Submodule ℝ (ι → ℝ) :=
  LinearMap.range ((stabProj A).mulVecLin)

end Matrix
