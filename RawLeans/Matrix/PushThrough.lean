/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Real.Basic

/-!
# Push-through identities

Inverse identities for real matrices of the Woodbury type, used by the
measurement update of a Kalman filter and by closed forms of the Riccati
difference equation:

* `Matrix.transpose_mul_add_mul_mul_transpose_inv`, the push-through
  `Γᵀ(S₀ + ΓXΓᵀ)⁻¹ = (I + ΓᵀS₀⁻¹ΓX)⁻¹ΓᵀS₀⁻¹`;
* `Matrix.homographic_slide`: one measurement update of `DN⁻¹` is
  `D((I + ΓᵀS₀⁻¹Γ DN⁻¹)N)⁻¹`, so a homographic form `DN⁻¹` stays one;
* `Matrix.one_add_mul_inv_mul_comm`: `(I + DG)⁻¹D = D(I + GD)⁻¹`;
* the consequences of `S = S̃ + CΣCᵀ` for the conditioned block
  `Û = Σ − ΣCᵀS⁻¹CΣ`: the inverse bracket
  `Matrix.inv_eq_inv_add_inv_mul_mul_inv`, the push-through
  `Matrix.pushthrough` (`S̃⁻¹CÛ = S⁻¹CΣ`) and its variants, and the
  information form `Matrix.inv_sub_mul_inv_mul_eq` (`Û⁻¹ = Σ⁻¹ + CᵀS̃⁻¹C`).
-/

namespace Matrix

/-! ### The push-through and the homographic slide -/

section Slide

variable {n' p' : Type*} [Fintype n'] [DecidableEq n'] [Fintype p']
  [DecidableEq p']

/-- **The push-through**:
`Γᵀ(S₀ + ΓXΓᵀ)⁻¹ = (I + ΓᵀS₀⁻¹ΓX)⁻¹ · ΓᵀS₀⁻¹`. -/
lemma transpose_mul_add_mul_mul_transpose_inv (Γ : Matrix p' n' ℝ) (S₀ : Matrix p' p' ℝ)
    (X : Matrix n' n' ℝ) (hS₀ : IsUnit S₀.det)
    (hSV : IsUnit (S₀ + Γ * X * Γᵀ).det)
    (hN : IsUnit (1 + Γᵀ * S₀⁻¹ * Γ * X).det) :
    Γᵀ * (S₀ + Γ * X * Γᵀ)⁻¹
      = (1 + Γᵀ * S₀⁻¹ * Γ * X)⁻¹ * (Γᵀ * S₀⁻¹) := by
  have hkey : (1 + Γᵀ * S₀⁻¹ * Γ * X) * Γᵀ
      = Γᵀ * S₀⁻¹ * (S₀ + Γ * X * Γᵀ) := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add,
      Matrix.mul_assoc Γᵀ S₀⁻¹ S₀, Matrix.nonsing_inv_mul _ hS₀,
      Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  calc Γᵀ * (S₀ + Γ * X * Γᵀ)⁻¹
      = (1 + Γᵀ * S₀⁻¹ * Γ * X)⁻¹
        * ((1 + Γᵀ * S₀⁻¹ * Γ * X) * Γᵀ)
        * (S₀ + Γ * X * Γᵀ)⁻¹ := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hN,
          Matrix.one_mul]
  _ = (1 + Γᵀ * S₀⁻¹ * Γ * X)⁻¹ * (Γᵀ * S₀⁻¹)
        * ((S₀ + Γ * X * Γᵀ) * (S₀ + Γ * X * Γᵀ)⁻¹) := by
      rw [hkey]
      simp only [Matrix.mul_assoc]
  _ = (1 + Γᵀ * S₀⁻¹ * Γ * X)⁻¹ * (Γᵀ * S₀⁻¹) := by
      rw [Matrix.mul_nonsing_inv _ hSV, Matrix.mul_one]

/-- **The homographic slide of one Riccati step**: the gap bracket
collapses onto the next denominator. -/
lemma homographic_slide (Γ : Matrix p' n' ℝ) (S₀ : Matrix p' p' ℝ)
    (D N : Matrix n' n' ℝ) (hS₀ : IsUnit S₀.det)
    (hSV : IsUnit (S₀ + Γ * (D * N⁻¹) * Γᵀ).det)
    (hY : IsUnit (1 + Γᵀ * S₀⁻¹ * Γ * (D * N⁻¹)).det) :
    D * N⁻¹ - D * N⁻¹ * Γᵀ * (S₀ + Γ * (D * N⁻¹) * Γᵀ)⁻¹
        * (Γ * (D * N⁻¹))
      = D * ((1 + Γᵀ * S₀⁻¹ * Γ * (D * N⁻¹)) * N)⁻¹ := by
  have hpush := Matrix.transpose_mul_add_mul_mul_transpose_inv Γ S₀ (D * N⁻¹) hS₀ hSV hY
  have h1 : D * N⁻¹ * Γᵀ * (S₀ + Γ * (D * N⁻¹) * Γᵀ)⁻¹
      * (Γ * (D * N⁻¹))
      = D * N⁻¹ * ((1 + Γᵀ * S₀⁻¹ * Γ * (D * N⁻¹))⁻¹
        * (Γᵀ * S₀⁻¹ * Γ * (D * N⁻¹))) := by
    rw [Matrix.mul_assoc (D * N⁻¹) Γᵀ _, hpush]
    simp only [Matrix.mul_assoc]
  rw [h1]
  have h4 : (1 : Matrix n' n' ℝ)
      - (1 + Γᵀ * S₀⁻¹ * Γ * (D * N⁻¹))⁻¹
        * (Γᵀ * S₀⁻¹ * Γ * (D * N⁻¹))
      = (1 + Γᵀ * S₀⁻¹ * Γ * (D * N⁻¹))⁻¹ := by
    calc (1 : Matrix n' n' ℝ)
        - (1 + Γᵀ * S₀⁻¹ * Γ * (D * N⁻¹))⁻¹
          * (Γᵀ * S₀⁻¹ * Γ * (D * N⁻¹))
        = (1 + Γᵀ * S₀⁻¹ * Γ * (D * N⁻¹))⁻¹
            * (1 + Γᵀ * S₀⁻¹ * Γ * (D * N⁻¹))
          - (1 + Γᵀ * S₀⁻¹ * Γ * (D * N⁻¹))⁻¹
            * (Γᵀ * S₀⁻¹ * Γ * (D * N⁻¹)) := by
          rw [Matrix.nonsing_inv_mul _ hY]
    _ = (1 + Γᵀ * S₀⁻¹ * Γ * (D * N⁻¹))⁻¹
          * (1 + Γᵀ * S₀⁻¹ * Γ * (D * N⁻¹)
            - Γᵀ * S₀⁻¹ * Γ * (D * N⁻¹)) := by
        rw [Matrix.mul_sub]
    _ = (1 + Γᵀ * S₀⁻¹ * Γ * (D * N⁻¹))⁻¹ := by
        rw [add_sub_cancel_right, Matrix.mul_one]
  calc D * N⁻¹
      - D * N⁻¹ * ((1 + Γᵀ * S₀⁻¹ * Γ * (D * N⁻¹))⁻¹
        * (Γᵀ * S₀⁻¹ * Γ * (D * N⁻¹)))
      = D * N⁻¹ * ((1 : Matrix n' n' ℝ)
          - (1 + Γᵀ * S₀⁻¹ * Γ * (D * N⁻¹))⁻¹
            * (Γᵀ * S₀⁻¹ * Γ * (D * N⁻¹))) := by
        rw [Matrix.mul_sub, Matrix.mul_one]
  _ = D * N⁻¹ * (1 + Γᵀ * S₀⁻¹ * Γ * (D * N⁻¹))⁻¹ := by
      rw [h4]
  _ = D * ((1 + Γᵀ * S₀⁻¹ * Γ * (D * N⁻¹)) * N)⁻¹ := by
      rw [Matrix.mul_inv_rev]
      simp only [Matrix.mul_assoc]

/-- The homographic slide commutes across the difference:
`(I + DG)⁻¹D = D(I + GD)⁻¹`. -/
lemma one_add_mul_inv_mul_comm {D G : Matrix n' n' ℝ} (h : IsUnit (1 + G * D).det)
    (h' : IsUnit (1 + D * G).det) :
    (1 + D * G)⁻¹ * D = D * (1 + G * D)⁻¹ := by
  have hkey : (1 + D * G) * (D * (1 + G * D)⁻¹) = D := by
    have h1 : (1 + D * G) * D = D * (1 + G * D) := by
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add,
        Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc, h1, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ h, Matrix.mul_one]
  calc (1 + D * G)⁻¹ * D
      = (1 + D * G)⁻¹ * ((1 + D * G) * (D * (1 + G * D)⁻¹)) := by
        rw [hkey]
  _ = D * (1 + G * D)⁻¹ := by
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h',
        Matrix.one_mul]

end Slide

/-! ### Consequences of `S = S̃ + C Σ Cᵀ`

Identities that follow from `S = S̃ + CΣCᵀ` alone, with `S` and `S̃`
invertible: the inverse bracket, the push-through `S̃⁻¹CÛ = S⁻¹CΣ` for the
conditioned block `Û = Σ − ΣCᵀS⁻¹CΣ`, and the information form
`Û(Σ⁻¹ + CᵀS̃⁻¹C) = 1`. -/

section PushThrough

variable {a q : Type*} [Fintype a] [DecidableEq a] [Fintype q]
  [DecidableEq q]

variable {Saa : Matrix a a ℝ} {Ceff : Matrix q a ℝ}
  {Sfull Stil : Matrix q q ℝ}

omit [DecidableEq a] in
/-- The inverse-difference bracket:
`S̃⁻¹ = S⁻¹ + S⁻¹·(C·Σₐₐ·Cᵀ)·S̃⁻¹`. -/
lemma inv_eq_inv_add_inv_mul_mul_inv (hS : Sfull = Stil + Ceff * Saa * Ceffᵀ)
    (hSf : IsUnit Sfull.det) (hSt : IsUnit Stil.det) :
    Stil⁻¹ = Sfull⁻¹ + Sfull⁻¹ * (Ceff * Saa * Ceffᵀ) * Stil⁻¹ := by
  calc Stil⁻¹ = Sfull⁻¹ * Sfull * Stil⁻¹ := by
        rw [Matrix.nonsing_inv_mul _ hSf, Matrix.one_mul]
  _ = Sfull⁻¹ * (Stil + Ceff * Saa * Ceffᵀ) * Stil⁻¹ := by rw [← hS]
  _ = Sfull⁻¹ * Stil * Stil⁻¹
      + Sfull⁻¹ * (Ceff * Saa * Ceffᵀ) * Stil⁻¹ := by
      rw [Matrix.mul_add, Matrix.add_mul]
  _ = Sfull⁻¹ + Sfull⁻¹ * (Ceff * Saa * Ceffᵀ) * Stil⁻¹ := by
      rw [Matrix.mul_assoc Sfull⁻¹ Stil Stil⁻¹,
        Matrix.mul_nonsing_inv _ hSt, Matrix.mul_one]

omit [DecidableEq a] in
/-- **The push-through**:
`S̃⁻¹·C·Û = S⁻¹·C·Σₐₐ` where `Û = Σₐₐ − Σₐₐ·Cᵀ·S⁻¹·C·Σₐₐ`. -/
lemma pushthrough (hS : Sfull = Stil + Ceff * Saa * Ceffᵀ)
    (hSf : IsUnit Sfull.det) (hSt : IsUnit Stil.det) :
    Stil⁻¹ * Ceff
        * (Saa - Saa * Ceffᵀ * Sfull⁻¹ * (Ceff * Saa))
      = Sfull⁻¹ * Ceff * Saa := by
  have h1 : Stil⁻¹ * Ceff
        * (Saa - Saa * Ceffᵀ * Sfull⁻¹ * (Ceff * Saa))
      = Stil⁻¹ * ((Sfull - Ceff * Saa * Ceffᵀ) * (Sfull⁻¹
          * (Ceff * Saa))) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    congr 1
    · rw [show Sfull * (Sfull⁻¹ * (Ceff * Saa))
          = Ceff * Saa by
        rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hSf,
          Matrix.one_mul]]
      rw [Matrix.mul_assoc]
    · simp only [Matrix.mul_assoc]
  rw [h1, show Sfull - Ceff * Saa * Ceffᵀ = Stil by
      rw [hS]; abel,
    ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hSt, Matrix.one_mul,
    ← Matrix.mul_assoc]

omit [DecidableEq a] in
/-- The mirrored push-through:
`Û·Cᵀ·S̃⁻¹ = Σₐₐ·Cᵀ·S⁻¹` (for symmetric `Σₐₐ`, `S`, `S̃`). -/
lemma pushthrough_transpose (hS : Sfull = Stil + Ceff * Saa * Ceffᵀ)
    (hSf : IsUnit Sfull.det) (hSt : IsUnit Stil.det)
    (hSaaSym : Saaᵀ = Saa) (hSfSym : Sfullᵀ = Sfull)
    (hStSym : Stilᵀ = Stil) :
    (Saa - Saa * Ceffᵀ * Sfull⁻¹ * (Ceff * Saa)) * Ceffᵀ * Stil⁻¹
      = Saa * Ceffᵀ * Sfull⁻¹ := by
  have h := congrArg Matrix.transpose (Matrix.pushthrough hS hSf hSt)
  simp only [Matrix.transpose_mul, Matrix.transpose_sub,
    Matrix.transpose_transpose, Matrix.transpose_nonsing_inv,
    hSaaSym, hSfSym, hStSym] at h
  simp only [← Matrix.mul_assoc] at h ⊢
  exact h

/-- **The information form** (a Woodbury identity):
`Û·(Σₐₐ⁻¹ + Cᵀ·S̃⁻¹·C) = 1`. -/
lemma sub_mul_inv_add_eq_one (hS : Sfull = Stil + Ceff * Saa * Ceffᵀ)
    (hSf : IsUnit Sfull.det) (hSt : IsUnit Stil.det)
    (hSa : IsUnit Saa.det) :
    (Saa - Saa * Ceffᵀ * Sfull⁻¹ * (Ceff * Saa))
      * (Saa⁻¹ + Ceffᵀ * Stil⁻¹ * Ceff) = 1 := by
  have hb := Matrix.inv_eq_inv_add_inv_mul_mul_inv hS hSf hSt
  have h2 : Saa * (Ceffᵀ * Stil⁻¹ * Ceff)
      = Saa * Ceffᵀ * Sfull⁻¹ * Ceff
        + Saa * Ceffᵀ * Sfull⁻¹ * (Ceff * Saa)
          * (Ceffᵀ * Stil⁻¹ * Ceff) := by
    calc Saa * (Ceffᵀ * Stil⁻¹ * Ceff)
        = Saa * (Ceffᵀ * (Sfull⁻¹
            + Sfull⁻¹ * (Ceff * Saa * Ceffᵀ) * Stil⁻¹) * Ceff) := by
          conv_lhs => rw [hb]
    _ = Saa * Ceffᵀ * Sfull⁻¹ * Ceff
        + Saa * Ceffᵀ * Sfull⁻¹ * (Ceff * Saa)
          * (Ceffᵀ * Stil⁻¹ * Ceff) := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.mul_nonsing_inv _ hSa]
  have h1 : Saa * Ceffᵀ * Sfull⁻¹ * (Ceff * Saa) * Saa⁻¹
      = Saa * Ceffᵀ * Sfull⁻¹ * Ceff := by
    rw [Matrix.mul_assoc (Saa * Ceffᵀ * Sfull⁻¹) (Ceff * Saa) Saa⁻¹,
      Matrix.mul_assoc Ceff Saa Saa⁻¹, Matrix.mul_nonsing_inv _ hSa,
      Matrix.mul_one]
  rw [h1, h2]
  abel

/-- The conditioned block `Û` is invertible. -/
lemma isUnit_det_sub_mul_inv_mul (hS : Sfull = Stil + Ceff * Saa * Ceffᵀ)
    (hSf : IsUnit Sfull.det) (hSt : IsUnit Stil.det)
    (hSa : IsUnit Saa.det) :
    IsUnit (Saa - Saa * Ceffᵀ * Sfull⁻¹ * (Ceff * Saa)).det :=
  Matrix.isUnit_det_of_right_inverse (Matrix.sub_mul_inv_add_eq_one hS hSf hSt hSa)

/-- `Û⁻¹ = Σₐₐ⁻¹ + Cᵀ·S̃⁻¹·C`. -/
lemma inv_sub_mul_inv_mul_eq (hS : Sfull = Stil + Ceff * Saa * Ceffᵀ)
    (hSf : IsUnit Sfull.det) (hSt : IsUnit Stil.det)
    (hSa : IsUnit Saa.det) :
    (Saa - Saa * Ceffᵀ * Sfull⁻¹ * (Ceff * Saa))⁻¹
      = Saa⁻¹ + Ceffᵀ * Stil⁻¹ * Ceff :=
  Matrix.inv_eq_right_inv (Matrix.sub_mul_inv_add_eq_one hS hSf hSt hSa)

omit [DecidableEq a] in
/-- The push-through with a left factor. -/
lemma pushthrough_left (hS : Sfull = Stil + Ceff * Saa * Ceffᵀ)
    (hSf : IsUnit Sfull.det) (hSt : IsUnit Stil.det)
    {k : Type*} (Y : Matrix k q ℝ) :
    Y * Stil⁻¹ * Ceff * (Saa - Saa * Ceffᵀ * Sfull⁻¹ * (Ceff * Saa))
      = Y * Sfull⁻¹ * (Ceff * Saa) := by
  calc Y * Stil⁻¹ * Ceff
        * (Saa - Saa * Ceffᵀ * Sfull⁻¹ * (Ceff * Saa))
      = Y * (Stil⁻¹ * Ceff
          * (Saa - Saa * Ceffᵀ * Sfull⁻¹ * (Ceff * Saa))) := by
        simp only [Matrix.mul_assoc]
  _ = Y * (Sfull⁻¹ * Ceff * Saa) := by rw [Matrix.pushthrough hS hSf hSt]
  _ = Y * Sfull⁻¹ * (Ceff * Saa) := by simp only [Matrix.mul_assoc]

omit [DecidableEq a] in
/-- The mirrored push-through with a right factor. -/
lemma pushthrough_right (hS : Sfull = Stil + Ceff * Saa * Ceffᵀ)
    (hSf : IsUnit Sfull.det) (hSt : IsUnit Stil.det)
    (hSaaSym : Saaᵀ = Saa) (hSfSym : Sfullᵀ = Sfull)
    (hStSym : Stilᵀ = Stil)
    {k : Type*} (Y : Matrix q k ℝ) :
    (Saa - Saa * Ceffᵀ * Sfull⁻¹ * (Ceff * Saa)) * (Ceffᵀ
        * (Stil⁻¹ * Y))
      = Saa * Ceffᵀ * Sfull⁻¹ * Y := by
  calc (Saa - Saa * Ceffᵀ * Sfull⁻¹ * (Ceff * Saa))
        * (Ceffᵀ * (Stil⁻¹ * Y))
      = (Saa - Saa * Ceffᵀ * Sfull⁻¹ * (Ceff * Saa)) * Ceffᵀ
          * Stil⁻¹ * Y := by
        simp only [Matrix.mul_assoc]
  _ = Saa * Ceffᵀ * Sfull⁻¹ * Y := by
      rw [Matrix.pushthrough_transpose hS hSf hSt hSaaSym hSfSym hStSym]

omit [DecidableEq a] in
/-- The bracket, sandwiched. -/
lemma inv_bracket_sandwich (hS : Sfull = Stil + Ceff * Saa * Ceffᵀ)
    (hSf : IsUnit Sfull.det) (hSt : IsUnit Stil.det)
    {k k' : Type*}
    (Y : Matrix k q ℝ) (Z : Matrix q k' ℝ) :
    Y * Stil⁻¹ * Z
      = Y * Sfull⁻¹ * Z
        + Y * Sfull⁻¹ * (Ceff * Saa * Ceffᵀ) * (Stil⁻¹ * Z) := by
  have hb := Matrix.inv_eq_inv_add_inv_mul_mul_inv hS hSf hSt
  calc Y * Stil⁻¹ * Z
      = Y * (Sfull⁻¹ + Sfull⁻¹ * (Ceff * Saa * Ceffᵀ) * Stil⁻¹)
          * Z := by rw [← hb]
  _ = Y * Sfull⁻¹ * Z
      + Y * Sfull⁻¹ * (Ceff * Saa * Ceffᵀ) * (Stil⁻¹ * Z) := by
      rw [Matrix.mul_add, Matrix.add_mul]
      congr 1
      simp only [Matrix.mul_assoc]

end PushThrough

end Matrix
