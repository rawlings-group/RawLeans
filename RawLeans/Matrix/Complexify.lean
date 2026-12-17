import Mathlib.Analysis.Complex.Norm
import RawLeans.Matrix.QuadForm
import Mathlib.Analysis.Matrix.Normed
/-!
# Complexification of real matrices and vectors

The estimation layer of the library lives over `ℝ`, while the
eigenvalue arguments (Hautus tests, Schur stability, spectral growth bounds)
live over `ℂ`, following `LinearSystems.Hautus`. This file provides the
entrywise complexification maps

* `Matrix.complexify A = A.map Complex.ofReal` for matrices, and
* `Matrix.complexifyVec v = fun i => (v i : ℂ)` for vectors,

together with the compatibility lemmas the `ℝ`/`ℂ` boundary needs:
multiplicativity, powers, `mulVec`, the real part of the complexified
Hermitian form, and preservation of the `L∞` operator norm
(`Matrix.Norms.Operator`) and of the sup norm on vectors.
-/

namespace Matrix

variable {ι κ σ : Type*} [Fintype ι] [Fintype κ] [Fintype σ]

/-- Entrywise complexification of a real matrix. -/
def complexify (A : Matrix ι κ ℝ) : Matrix ι κ ℂ :=
  A.map Complex.ofReal

/-- Entrywise complexification of a real vector. -/
def complexifyVec (v : ι → ℝ) : ι → ℂ :=
  fun i => v i

omit [Fintype ι] [Fintype κ] in
/-- The entries of a complexified matrix are the real entries viewed in `ℂ`. -/
@[simp]
lemma complexify_apply (A : Matrix ι κ ℝ) (i : ι) (j : κ) :
    complexify A i j = (A i j : ℂ) :=
  rfl

omit [Fintype ι] in
/-- The entries of a complexified vector are the real entries viewed in `ℂ`. -/
@[simp]
lemma complexifyVec_apply (v : ι → ℝ) (i : ι) :
    complexifyVec v i = (v i : ℂ) :=
  rfl

omit [Fintype ι] [Fintype κ] in
/-- Complexification of real matrices is injective. -/
lemma complexify_injective : Function.Injective (complexify : Matrix ι κ ℝ → Matrix ι κ ℂ) :=
  Matrix.map_injective Complex.ofReal_injective

omit [Fintype ι] [Fintype κ] in
/-- The zero matrix complexifies to the zero matrix. -/
@[simp]
lemma complexify_zero : complexify (0 : Matrix ι κ ℝ) = 0 := by
  ext i j
  simp

omit [Fintype ι] in
/-- The identity matrix complexifies to the identity matrix. -/
@[simp]
lemma complexify_one [DecidableEq ι] : complexify (1 : Matrix ι ι ℝ) = 1 :=
  Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one

omit [Fintype ι] in
/-- The zero vector complexifies to the zero vector. -/
@[simp]
lemma complexifyVec_zero : complexifyVec (0 : ι → ℝ) = 0 := by
  funext i
  simp

omit [Fintype ι] in
/-- A complexified real vector is zero exactly when the real vector is zero. -/
@[simp]
lemma complexifyVec_eq_zero_iff {v : ι → ℝ} :
    complexifyVec v = 0 ↔ v = 0 :=
  ⟨fun h => Complex.ofReal_injective.comp_left (h.trans complexifyVec_zero.symm), fun h => by
    rw [h, complexifyVec_zero]⟩

omit [Fintype ι] [Fintype κ] in
/-- Complexification is additive: `(A + B)_ℂ = A_ℂ + B_ℂ`. -/
@[simp]
lemma complexify_add (A B : Matrix ι κ ℝ) :
    complexify (A + B) = complexify A + complexify B := by
  ext i j
  simp

omit [Fintype ι] [Fintype σ] in
/-- Complexification is multiplicative: `(A B)_ℂ = A_ℂ B_ℂ`. -/
lemma complexify_mul (A : Matrix ι κ ℝ) (B : Matrix κ σ ℝ) :
    complexify (A * B) = complexify A * complexify B :=
  Matrix.map_mul (f := Complex.ofRealHom)

/-- Complexification commutes with powers: `(A ^ k)_ℂ = (A_ℂ) ^ k`. -/
lemma complexify_pow [DecidableEq ι] (A : Matrix ι ι ℝ) (k : ℕ) :
    complexify (A ^ k) = complexify A ^ k :=
  map_pow Complex.ofRealHom.mapMatrix A k

omit [Fintype ι] [Fintype κ] in
/-- Complexification commutes with transposition. -/
lemma complexify_transpose (A : Matrix ι κ ℝ) :
    complexify Aᵀ = (complexify A)ᵀ :=
  rfl

omit [Fintype ι] [Fintype κ] in
/-- Complexification commutes with negation. -/
@[simp]
lemma complexify_neg (A : Matrix ι κ ℝ) : complexify (-A) = -complexify A := by
  ext i j
  simp

omit [Fintype ι] [Fintype κ] in
/-- Complexification commutes with subtraction. -/
@[simp]
lemma complexify_sub (A B : Matrix ι κ ℝ) :
    complexify (A - B) = complexify A - complexify B := by
  ext i j
  simp

omit [Fintype ι] in
/-- Real part of a complexified action on a complex vector. -/
lemma complexify_mulVec_re (A : Matrix ι κ ℝ) (w : κ → ℂ) (i : ι) :
    ((complexify A *ᵥ w) i).re = (A *ᵥ fun j => (w j).re) i := by
  simp only [Matrix.mulVec, dotProduct, complexify_apply, Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ => Complex.re_ofReal_mul _ _

omit [Fintype ι] in
/-- Imaginary part of a complexified action on a complex vector. -/
lemma complexify_mulVec_im (A : Matrix ι κ ℝ) (w : κ → ℂ) (i : ι) :
    ((complexify A *ᵥ w) i).im = (A *ᵥ fun j => (w j).im) i := by
  simp only [Matrix.mulVec, dotProduct, complexify_apply, Complex.im_sum]
  exact Finset.sum_congr rfl fun j _ => Complex.im_ofReal_mul _ _

omit [Fintype ι] in
/-- A complexified action vanishes when it kills both real and imaginary parts. -/
lemma complexify_mulVec_eq_zero (M : Matrix ι κ ℝ) (w : κ → ℂ)
    (hre : M *ᵥ (fun j => (w j).re) = 0)
    (him : M *ᵥ (fun j => (w j).im) = 0) :
    complexify M *ᵥ w = 0 := by
  funext i
  refine Complex.ext ?_ ?_
  · rw [complexify_mulVec_re M w i, hre]
    rfl
  · rw [complexify_mulVec_im M w i, him]
    rfl

/-- **Transport lemma**: a real identity `M₁x = M₂x`, valid on the
real kernel of `N`, holds complexified on the complex kernel of `N`
(split into real and imaginary parts, apply, recombine). -/
lemma complexify_mulVec_eq_on_ker {ι' ιa : Type*} [Fintype ιa]
    {M₁ M₂ : Matrix ι' ιa ℝ} {N : Matrix ιa ιa ℝ}
    (h : ∀ x : ιa → ℝ, N *ᵥ x = 0 → M₁ *ᵥ x = M₂ *ᵥ x)
    {u : ιa → ℂ} (hu : complexify N *ᵥ u = 0) :
    complexify M₁ *ᵥ u = complexify M₂ *ᵥ u := by
  have hur : N *ᵥ (fun j => (u j).re) = 0 := by
    funext i
    have h0 : (complexify N *ᵥ u) i = 0 := by rw [hu]; rfl
    have hre := complexify_mulVec_re N u i
    rw [h0] at hre
    simpa using hre.symm
  have hui : N *ᵥ (fun j => (u j).im) = 0 := by
    funext i
    have h0 : (complexify N *ᵥ u) i = 0 := by rw [hu]; rfl
    have him := complexify_mulVec_im N u i
    rw [h0] at him
    simpa using him.symm
  have h1 := h _ hur
  have h2 := h _ hui
  funext i
  have e1 : ∀ M : Matrix ι' ιa ℝ, (complexify M *ᵥ u) i
      = ((M *ᵥ fun j => (u j).re) i : ℝ)
        + ((M *ᵥ fun j => (u j).im) i : ℝ) * Complex.I := by
    intro M
    rw [← Complex.re_add_im ((complexify M *ᵥ u) i),
      complexify_mulVec_re, complexify_mulVec_im]
  rw [e1 M₁, e1 M₂, h1, h2]

omit [Fintype ι] in
/-- A complexified matrix acts on a complexified vector as the complexification
of the real product: `A_ℂ v_ℂ = (A v)_ℂ`. -/
lemma complexify_mulVec (A : Matrix ι κ ℝ) (v : κ → ℝ) :
    complexify A *ᵥ complexifyVec v = complexifyVec (A *ᵥ v) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, complexify_apply, complexifyVec_apply]
  push_cast
  rfl

/-- The real part of the complexified Hermitian form `x* M x` of a real matrix
is the sum of the real quadratic forms of the real and imaginary parts of
`x`. -/
lemma re_star_dotProduct_complexify_mulVec (M : Matrix ι ι ℝ) (x : ι → ℂ) :
    (star x ⬝ᵥ (complexify M *ᵥ x)).re
      = quadForm M (fun i => (x i).re) + quadForm M (fun i => (x i).im) := by
  have hL : (star x ⬝ᵥ (complexify M *ᵥ x)).re
      = ∑ i, ∑ j, M i j * ((x i).re * (x j).re + (x i).im * (x j).im) := by
    simp only [dotProduct, Matrix.mulVec, complexify_apply, Pi.star_apply]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Complex.mul_re, Complex.mul_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have hR : quadForm M (fun i => (x i).re) + quadForm M (fun i => (x i).im)
      = ∑ i, ∑ j, M i j * ((x i).re * (x j).re + (x i).im * (x j).im) := by
    simp only [quadForm, dotProduct, Matrix.mulVec]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hL, hR]

section Norms

open scoped Matrix.Norms.Operator

/-- Complexification preserves the `L∞` operator norm (`nnnorm` version). -/
lemma linfty_opNNNorm_complexify (A : Matrix ι κ ℝ) :
    ‖complexify A‖₊ = ‖A‖₊ := by
  simp only [Matrix.linfty_opNNNorm_def, complexify_apply, Complex.nnnorm_real]

/-- Complexification preserves the `L∞` operator norm. -/
lemma linfty_opNorm_complexify (A : Matrix ι κ ℝ) :
    ‖complexify A‖ = ‖A‖ :=
  congrArg NNReal.toReal (linfty_opNNNorm_complexify A)

/-- Complexification preserves the sup norm on vectors (`nnnorm` version). -/
lemma nnnorm_complexifyVec (v : ι → ℝ) : ‖complexifyVec v‖₊ = ‖v‖₊ := by
  simp only [Pi.nnnorm_def, complexifyVec_apply, Complex.nnnorm_real]

/-- Complexification preserves the sup norm on vectors. -/
lemma norm_complexifyVec (v : ι → ℝ) : ‖complexifyVec v‖ = ‖v‖ :=
  congrArg NNReal.toReal (nnnorm_complexifyVec v)

end Norms

end Matrix
