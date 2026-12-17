import Mathlib
import RawLeans.Matrix.Pseudoinverse
import RawLeans.Optimization.QuadraticMin
import RawLeans.Matrix.ConstrainedQuadratic
set_option linter.style.header false

namespace Optimization

/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/

/-
Proposition 5.a (`prop:mina`): minimum of a semidefinite
quadratic subject to `Au = b`.
-/

open Matrix

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

omit [DecidableEq n] [DecidableEq m] in
/-- Rectangular transpose swap. -/
lemma dot_transpose' (A : Matrix m n ℝ) (p : n → ℝ) (γ : m → ℝ) :
    p ⬝ᵥ Aᵀ *ᵥ γ = (A *ᵥ p) ⬝ᵥ γ := by
  rw [dotProduct_mulVec, vecMul_transpose]

/-- A linear functional vanishing on `N(A)` is represented by some `A'γ`.
This is the fundamental theorem of linear algebra in the only form Prop 5.a
needs, and it is provable as pure linear algebra: `φ` factors through `A`
because `ker A ≤ ker φ`, and the factor is extended to all of `ℝ^m`. -/
lemma exists_transpose_mulVec (A : Matrix m n ℝ) (v : n → ℝ)
    (h : ∀ p, A *ᵥ p = 0 → p ⬝ᵥ v = 0) : ∃ γ, Aᵀ *ᵥ γ = v := by
  classical
  let φ : (n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun p => p ⬝ᵥ v
      map_add' := fun x y => add_dotProduct x y v
      map_smul' := fun c x => by simpa using smul_dotProduct c x v }
  let L := A.mulVecLin
  have hker : LinearMap.ker L ≤ LinearMap.ker φ := by
    intro p hp
    simp only [LinearMap.mem_ker] at hp ⊢
    exact h p (by simpa [L, Matrix.mulVecLin_apply] using hp)
  let Q := (LinearMap.ker L).liftQ φ hker
  let e := L.quotKerEquivRange
  obtain ⟨ψ, hψ⟩ := (Q.comp e.symm.toLinearMap).exists_extend
  -- `ψ` agrees with `φ` after composing with `L`
  have hcomp : ∀ p, ψ (L p) = p ⬝ᵥ v := by
    intro p
    have hmem : L p ∈ LinearMap.range L := ⟨p, rfl⟩
    have h1 := LinearMap.congr_fun hψ ⟨L p, hmem⟩
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
      LinearEquiv.coe_coe] at h1
    have he : e.symm ⟨L p, hmem⟩ = Submodule.Quotient.mk p := by
      apply e.injective
      simp [e]
    rw [h1, he]
    simp [Q, φ]
  -- represent `ψ` as a dot product
  refine ⟨fun i => ψ (Pi.single i 1), ?_⟩
  have hrep : ∀ y : m → ℝ, ψ y = y ⬝ᵥ (fun i => ψ (Pi.single i 1)) := by
    intro y
    have hs : ∀ x : m, (fun j => if x = j then (1:ℝ) else 0) = Pi.single x 1 := by
      intro x; funext j; simp [Pi.single_apply, eq_comm]
    rw [LinearMap.pi_apply_eq_sum_univ ψ y]
    simp only [dotProduct, smul_eq_mul, hs]
  -- test against every `p`
  have key : ∀ p : n → ℝ, p ⬝ᵥ (Aᵀ *ᵥ (fun i => ψ (Pi.single i 1))) = p ⬝ᵥ v := by
    intro p
    rw [dot_transpose', ← hrep, ← hcomp p]
    simp [L]
  set w := Aᵀ *ᵥ (fun i => ψ (Pi.single i 1)) - v with hwdef
  have hww : w ⬝ᵥ w = 0 := by
    rw [hwdef, dotProduct_sub, key, sub_self]
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hww)

/-- The scalar quadratic `αg + ½α²q` with `q ≥ 0` goes negative when `g ≠ 0`.
This is the paper's "choose `p` with the correct sign, small enough that the
linear term dominates", with the step chosen explicitly. -/
lemma exists_neg_step {g q : ℝ} (hq : 0 ≤ q) (hg : g ≠ 0) :
    ∃ α : ℝ, α * g + (1/2) * (α ^ 2 * q) < 0 := by
  have hg2 : 0 < g ^ 2 := by positivity
  rcases hq.eq_or_lt with h | h
  · exact ⟨-g, by nlinarith⟩
  · exact ⟨-g / q, by field_simp; nlinarith⟩

/-- The objective along a feasible step `u + α • p`. -/
lemma Vq_step {D : Matrix n n ℝ} {d : n → ℝ} (hD : Dᵀ = D) (u p : n → ℝ) (α : ℝ) :
    Vq D d (u + α • p) = Vq D d u + α * (p ⬝ᵥ (D *ᵥ u + d))
      + (1/2) * (α ^ 2 * (p ⬝ᵥ D *ᵥ p)) := by
  rw [Vq_expand (D := D) (d := d) hD u (u + α • p)]
  have h1 : u + α • p - u = α • p := by abel
  rw [h1]
  simp only [smul_dotProduct, dotProduct_smul, mulVec_smul, smul_eq_mul]
  ring

/-- **Proposition 5.a, the KKT characterization.**  With `D ≥ 0`, a feasible `u`
minimizes `V` subject to `Au = b` iff `Du + d = A'γ` for some `γ` -- the paper's
"`Du+d` is orthogonal to `N(A)`", i.e. `Du + d ∈ R(A')`. -/
theorem kkt_iff (D : Matrix n n ℝ) (d : n → ℝ) (hD : Dᵀ = D)
    (A : Matrix m n ℝ) (b : m → ℝ)
    (hker : ∀ p, A *ᵥ p = 0 → 0 ≤ p ⬝ᵥ D *ᵥ p)
    (u : n → ℝ) (hfeas : A *ᵥ u = b) :
    (∀ v, A *ᵥ v = b → Vq D d u ≤ Vq D d v) ↔ ∃ γ, D *ᵥ u + d = Aᵀ *ᵥ γ := by
  -- RawLeans' constrained minimization, with `H = D`, `Z = A'`, `c = -d`
  have key := Matrix.IsHermitian.isMinOn_iff_exists_multiplier (isHermitian_of_transpose hD)
    (Z := Aᵀ) (c := -d)
    (d := b) (fun v hv => by rw [transpose_transpose] at hv; exact hker v hv) u
  have hV : ∀ y, D.quadForm y / 2 - (-d) ⬝ᵥ y = Vq D d y := fun y => by
    simp only [Vq, quadForm, neg_dotProduct, dotProduct_comm d y]
    ring
  simp only [transpose_transpose, hfeas, true_and, isMinOn_iff, Set.mem_setOf_eq, hV] at key
  rw [key]
  constructor
  · rintro ⟨μ, hμ⟩
    refine ⟨-μ, funext fun i => ?_⟩
    have := congrFun hμ i
    simp only [Pi.add_apply, Pi.neg_apply, mulVec_neg] at this ⊢
    linarith
  · rintro ⟨γ, hγ⟩
    refine ⟨-γ, funext fun i => ?_⟩
    have := congrFun hγ i
    simp only [Pi.add_apply, Pi.neg_apply, mulVec_neg] at this ⊢
    linarith

/-- **Proposition 5.a, the KKT characterization.**  The `D ≥ 0` case of
`kkt_iff`: positive semidefiniteness everywhere is more than the proof uses. -/
theorem mina_kkt (D : Matrix n n ℝ) (d : n → ℝ) (hpsd : D.PosSemidef)
    (A : Matrix m n ℝ) (b : m → ℝ) (u : n → ℝ) (hfeas : A *ᵥ u = b) :
    (∀ v, A *ᵥ v = b → Vq D d u ≤ Vq D d v) ↔ ∃ γ, D *ᵥ u + d = Aᵀ *ᵥ γ :=
  kkt_iff D d (Matrix.isHermitian_iff_isSymm.mp hpsd.1) A b
    (fun p _ => by simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg p) u hfeas

/-! ### The block form `M`, `c` -/

/-- `M = [D, -A'; -A, 0]`. -/
def Mblk (D : Matrix n n ℝ) (A : Matrix m n ℝ) : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  Matrix.fromBlocks D (-Aᵀ) (-A) 0

/-- `c = [d; b]`. -/
def cblk (d : n → ℝ) (b : m → ℝ) : n ⊕ m → ℝ := Sum.elim d b

/-- The block product, written out. -/
lemma Mblk_mulVec (D : Matrix n n ℝ) (A : Matrix m n ℝ) (u : n → ℝ) (γ : m → ℝ) :
    Mblk D A *ᵥ Sum.elim u γ = Sum.elim (D *ᵥ u - Aᵀ *ᵥ γ) (-(A *ᵥ u)) := by
  rw [Mblk, fromBlocks_mulVec]
  simp [neg_mulVec, sub_eq_add_neg]

/-- `M [u; γ] = -c` is exactly feasibility together with the KKT equation,
which is the paper's (eq:dLdugam). -/
lemma Mblk_mulVec_eq (D : Matrix n n ℝ) (d : n → ℝ) (A : Matrix m n ℝ) (b : m → ℝ)
    (u : n → ℝ) (γ : m → ℝ) :
    Mblk D A *ᵥ Sum.elim u γ = -(cblk d b)
      ↔ (D *ᵥ u + d = Aᵀ *ᵥ γ ∧ A *ᵥ u = b) := by
  rw [Mblk_mulVec]
  constructor
  · intro h
    constructor
    · funext i
      have hi := congrFun h (Sum.inl i)
      simp [cblk] at hi
      simp only [Pi.add_apply]
      linarith
    · funext i
      have hi := congrFun h (Sum.inr i)
      simp [cblk] at hi
      linarith
  · rintro ⟨h1, h2⟩
    funext i
    cases i with
    | inl i =>
      have hi := congrFun h1 i
      simp only [Pi.add_apply] at hi
      simp [cblk]
      linarith
    | inr i =>
      have hi := congrFun h2 i
      simp [cblk]
      linarith

/-- **Proposition 5.a, part 1.**  A solution exists iff `c ∈ R(M)`. -/
theorem mina_exists (D : Matrix n n ℝ) (d : n → ℝ) (hpsd : D.PosSemidef)
    (A : Matrix m n ℝ) (b : m → ℝ) :
    (∃ u, A *ᵥ u = b ∧ ∀ v, A *ᵥ v = b → Vq D d u ≤ Vq D d v)
      ↔ ∃ z, Mblk D A *ᵥ z = cblk d b := by
  constructor
  · rintro ⟨u, hfeas, hmin⟩
    obtain ⟨γ, hγ⟩ := (mina_kkt D d hpsd A b u hfeas).mp hmin
    refine ⟨-Sum.elim u γ, ?_⟩
    rw [mulVec_neg, (Mblk_mulVec_eq D d A b u γ).mpr ⟨hγ, hfeas⟩, neg_neg]
  · rintro ⟨z, hz⟩
    have hz' : Mblk D A *ᵥ Sum.elim (fun i => -z (Sum.inl i)) (fun i => -z (Sum.inr i))
        = -(cblk d b) := by
      have : Sum.elim (fun i => -z (Sum.inl i)) (fun i => -z (Sum.inr i)) = -z := by
        funext i; cases i <;> rfl
      rw [this, mulVec_neg, hz]
    obtain ⟨hγ, hfeas⟩ := (Mblk_mulVec_eq D d A b _ _).mp hz'
    exact ⟨_, hfeas, (mina_kkt D d hpsd A b _ hfeas).mpr ⟨_, hγ⟩⟩

/-- **Proposition 5.a, part 2 (optimal value).**  `V⁰ = ½(u⁰'d + γ⁰'b)`, which is
the paper's `-½ c'M⁺c` written without a pseudoinverse. -/
theorem mina_value (D : Matrix n n ℝ) (d : n → ℝ) (A : Matrix m n ℝ) (b : m → ℝ)
    (u : n → ℝ) (γ : m → ℝ) (hfeas : A *ᵥ u = b) (hγ : D *ᵥ u + d = Aᵀ *ᵥ γ) :
    Vq D d u = (1/2) * (u ⬝ᵥ d + γ ⬝ᵥ b) := by
  have h : D *ᵥ u = Aᵀ *ᵥ γ - d := by rw [← hγ]; abel
  have h2 : u ⬝ᵥ Aᵀ *ᵥ γ = b ⬝ᵥ γ := by rw [dot_transpose', hfeas]
  simp only [Vq, h, dotProduct_sub, h2]
  rw [dotProduct_comm b γ]
  ring

end Optimization
