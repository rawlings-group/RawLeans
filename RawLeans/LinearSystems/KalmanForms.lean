/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/
import RawLeans.LinearSystems.Staircase
import RawLeans.LinearSystems.Controllability
import RawLeans.LinearSystems.Observability
import RawLeans.LinearSystems.Trajectory

/-!
# The Kalman decompositions of a pair, in orthonormal coordinates

For a real pair over any finite index type, orthonormal coordinates split the
state into two blocks, `x = P₁ x₁ + P₂ x₂`, with

`P₁ᵀ P₁ = 1`, `P₂ᵀ P₂ = 1`, `P₂ᵀ P₁ = 0`, `P₁ P₁ᵀ + P₂ P₂ᵀ = 1`,

and the blocks of `A` are `A₁ = P₁ᵀ A P₁`, `A₁₂ = P₁ᵀ A P₂`, `A₂ = P₂ᵀ A P₂`.

* `exists_controllability_form`: the first block is the reachable subspace of
  `(A, G)`; `A` is block upper triangular, `G` enters only the first block,
  and `(A₁, G₁)` is controllable.
* `exists_observability_form`: the dual. The second block is unobserved,
  `C = C₁ P₁ᵀ`, and `(A₁, C₁)` is observable.
* `exists_stabilizability_form`: the first block is the stabilizable subspace
  `reachable ⊔ stable`; `(A₁, G₁)` is stabilizable and every eigenvalue of
  `A₂` satisfies `1 ≤ |μ|`. This is the staircase of
  `RawLeans.LinearSystems.Staircase` in matrix form.

The orthonormal split itself is `exists_orthonormal_split`, for any subspace.
-/

set_option linter.style.header false

namespace LinearSystems

open Matrix Module Filter Topology

open scoped RealInnerProductSpace

variable {ι κ π : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype π] [DecidableEq π]

/-! ### Orthonormal splits -/

section Split

variable {k l : ℕ} {P₁ : Matrix ι (Fin k) ℝ} {P₂ : Matrix ι (Fin l) ℝ}

/-- Two orthonormal blocks of columns that together have as many columns as
the space has dimensions resolve the identity: `P₁ P₁ᵀ + P₂ P₂ᵀ = 1`. -/
lemma add_mul_transpose_eq_one_of_orthonormal (e : ι ≃ Fin k ⊕ Fin l)
    (h₁ : P₁ᵀ * P₁ = 1) (h₂ : P₂ᵀ * P₂ = 1) (h₂₁ : P₂ᵀ * P₁ = 0) :
    P₁ * P₁ᵀ + P₂ * P₂ᵀ = 1 := by
  have h₁₂ : P₁ᵀ * P₂ = 0 := by simpa using congrArg transpose h₂₁
  have hrc : fromRows P₁ᵀ P₂ᵀ * fromCols P₁ P₂ = 1 := by
    rw [fromRows_mul_fromCols, h₁, h₂, h₁₂, h₂₁, fromBlocks_one]
  rw [← fromCols_mul_fromRows]
  exact (fromCols_mul_fromRows_eq_one_comm e _ _ _ _).mpr hrc

/-- Under the resolution `P₁ P₁ᵀ + P₂ P₂ᵀ = 1`, a matrix whose columns `P₂ᵀ`
annihilates factors through `P₁`. -/
lemma eq_mul_transpose_mul_of_resolution {α : Type*} {M : Matrix ι α ℝ}
    (hres : P₁ * P₁ᵀ + P₂ * P₂ᵀ = 1) (hM : P₂ᵀ * M = 0) : M = P₁ * (P₁ᵀ * M) := by
  calc M = (P₁ * P₁ᵀ + P₂ * P₂ᵀ) * M := by rw [hres, Matrix.one_mul]
    _ = P₁ * (P₁ᵀ * M) := by
      rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, hM, Matrix.mul_zero, add_zero]

/-- Under the resolution `P₁ P₁ᵀ + P₂ P₂ᵀ = 1`, a matrix whose rows `P₁`
annihilates factors through `P₂ᵀ`. -/
lemma eq_mul_mul_transpose_of_resolution {α : Type*} [Fintype α] {M : Matrix α ι ℝ}
    (hres : P₁ * P₁ᵀ + P₂ * P₂ᵀ = 1) (hM : M * P₁ = 0) : M = M * P₂ * P₂ᵀ := by
  calc M = M * (P₁ * P₁ᵀ + P₂ * P₂ᵀ) := by rw [hres, Matrix.mul_one]
    _ = M * P₂ * P₂ᵀ := by
      rw [Matrix.mul_add, ← Matrix.mul_assoc, hM, Matrix.zero_mul, zero_add, Matrix.mul_assoc]

end Split

omit [Fintype ι] [DecidableEq ι] in
/-- The `j`-th column of a product. -/
private lemma col_mul {α β : Type*} [Fintype α] (M : Matrix ι α ℝ) (N : Matrix α β ℝ) (j : β) :
    (fun i => (M * N) i j) = M *ᵥ fun i => N i j := by
  funext i
  simp [mul_apply, mulVec, dotProduct]

omit [DecidableEq ι] in
/-- A product vanishes when the left factor annihilates every column of the
right one. -/
private lemma mul_eq_zero_of_forall_col {α β : Type*} {M : Matrix α ι ℝ} {N : Matrix ι β ℝ}
    (h : ∀ j, M *ᵥ (fun i => N i j) = 0) : M * N = 0 := by
  ext i j
  simpa [mulVec, dotProduct, mul_apply] using congrFun (h j) i

omit [Fintype ι] [DecidableEq ι] in
/-- `P *ᵥ y` is the combination of the columns of `P` with weights `y`. -/
private lemma mulVec_eq_sum_col {α : Type*} [Fintype α] (P : Matrix ι α ℝ) (y : α → ℝ) :
    P *ᵥ y = ∑ j, y j • fun i => P i j := by
  funext i
  simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]

/-- **An orthonormal split adapted to a subspace.** For any subspace `V` of
`ℝ^ι` there are orthonormal blocks of columns `P₁`, spanning `V`, and `P₂`,
spanning its orthogonal complement:

`P₁ᵀ P₁ = 1`, `P₂ᵀ P₂ = 1`, `P₂ᵀ P₁ = 0`, `P₁ P₁ᵀ + P₂ P₂ᵀ = 1`,

with every column of `P₁` in `V`, and `x ∈ V` exactly when `P₂ᵀ x = 0`. -/
theorem exists_orthonormal_split (V : Submodule ℝ (ι → ℝ)) :
    ∃ (k l : ℕ) (P₁ : Matrix ι (Fin k) ℝ) (P₂ : Matrix ι (Fin l) ℝ),
      P₁ᵀ * P₁ = 1 ∧ P₂ᵀ * P₂ = 1 ∧ P₂ᵀ * P₁ = 0 ∧ P₁ * P₁ᵀ + P₂ * P₂ᵀ = 1 ∧
      (∀ j, (fun i => P₁ i j) ∈ V) ∧ ∀ x, x ∈ V ↔ P₂ᵀ *ᵥ x = 0 := by
  classical
  -- `ℝ^ι` with the dot product as its inner product
  set e : (ι → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ ι := (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm with he
  have hinner : ∀ x y : ι → ℝ, ⟪e x, e y⟫ = x ⬝ᵥ y := fun x y => by
    change WithLp.ofLp (e y) ⬝ᵥ star (WithLp.ofLp (e x)) = x ⬝ᵥ y
    simp [he, dotProduct_comm]
  have hdot : ∀ a b : EuclideanSpace ℝ ι, e.symm a ⬝ᵥ e.symm b = ⟪a, b⟫ := fun a b => by
    rw [← hinner]
    simp
  -- orthonormal bases of `V` and of its orthogonal complement
  set V' := V.map e.toLinearMap
  set b₁ := stdOrthonormalBasis ℝ V'
  set b₂ := stdOrthonormalBasis ℝ V'ᗮ
  set P₁ : Matrix ι (Fin (finrank ℝ V')) ℝ := of fun i j => e.symm (b₁ j : EuclideanSpace ℝ ι) i
  set P₂ : Matrix ι (Fin (finrank ℝ V'ᗮ)) ℝ := of fun i j => e.symm (b₂ j : EuclideanSpace ℝ ι) i
  have hP₁ : ∀ j, (fun i => P₁ i j) = e.symm (b₁ j : EuclideanSpace ℝ ι) := fun j => rfl
  have hP₂ : ∀ j, (fun i => P₂ i j) = e.symm (b₂ j : EuclideanSpace ℝ ι) := fun j => rfl
  have h₁ : P₁ᵀ * P₁ = 1 := by
    ext i j
    rw [show (P₁ᵀ * P₁) i j = e.symm (b₁ i : EuclideanSpace ℝ ι) ⬝ᵥ e.symm (b₁ j : EuclideanSpace ℝ ι)
        from by simp [P₁, P₁, mul_apply, dotProduct], hdot, ← Submodule.coe_inner, orthonormal_iff_ite.mp b₁.orthonormal,
      one_apply]
  have h₂ : P₂ᵀ * P₂ = 1 := by
    ext i j
    rw [show (P₂ᵀ * P₂) i j = e.symm (b₂ i : EuclideanSpace ℝ ι) ⬝ᵥ e.symm (b₂ j : EuclideanSpace ℝ ι)
        from by simp [P₂, P₂, mul_apply, dotProduct], hdot, ← Submodule.coe_inner, orthonormal_iff_ite.mp b₂.orthonormal,
      one_apply]
  have h₂₁ : P₂ᵀ * P₁ = 0 := by
    ext i j
    rw [show (P₂ᵀ * P₁) i j = e.symm (b₂ i : EuclideanSpace ℝ ι) ⬝ᵥ e.symm (b₁ j : EuclideanSpace ℝ ι)
        from by simp [P₂, P₁, mul_apply, dotProduct], hdot, Matrix.zero_apply]
    exact Submodule.inner_left_of_mem_orthogonal (b₁ j).2 (b₂ i).2
  have hcard : Fintype.card ι = Fintype.card (Fin (finrank ℝ V') ⊕ Fin (finrank ℝ V'ᗮ)) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      Submodule.finrank_add_finrank_orthogonal, finrank_euclideanSpace]
  have hres := add_mul_transpose_eq_one_of_orthonormal (Fintype.equivOfCardEq hcard) h₁ h₂ h₂₁
  have hcol : ∀ j, (fun i => P₁ i j) ∈ V := fun j => by
    rw [hP₁, ← Submodule.mem_map_equiv]
    exact (b₁ j).2
  refine ⟨_, _, P₁, P₂, h₁, h₂, h₂₁, hres, hcol, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · -- `P₂ᵀ x` lists the inner products of `x` with the basis of `Vᗮ`
    funext j
    have hxV : e x ∈ V' := by
      rw [Submodule.mem_map_equiv]
      simpa using hx
    have h := Submodule.inner_left_of_mem_orthogonal hxV (b₂ j).2
    rw [← e.symm_apply_apply x, ← hdot] at h
    simpa [mulVec, dotProduct, P₂] using h
  · -- `x = P₁ (P₁ᵀ x)` is a combination of the columns of `P₁`
    have hx' : x = P₁ *ᵥ (P₁ᵀ *ᵥ x) := by
      calc x = (P₁ * P₁ᵀ + P₂ * P₂ᵀ) *ᵥ x := by rw [hres, one_mulVec]
        _ = P₁ *ᵥ (P₁ᵀ *ᵥ x) := by
          rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hx, mulVec_zero, add_zero]
    rw [hx', mulVec_eq_sum_col]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hcol j)

/-! ### The controllability form -/

omit [DecidableEq κ] in
/-- A pair is controllable iff its reachable subspace is the whole space. -/
theorem isControllable_iff_reachableSubspace_eq_top (A : Matrix ι ι ℝ) (G : Matrix ι κ ℝ) :
    IsControllable A G ↔ reachableSubspace A G = ⊤ := by
  rw [Submodule.eq_top_iff']
  refine forall_congr' fun x => ⟨fun ⟨u, hu⟩ => ?_, fun hx => ?_⟩
  · exact LinearMap.mem_range.mpr ⟨u, by rw [reachMap_apply, hu]⟩
  · obtain ⟨u, hu⟩ := LinearMap.mem_range.mp hx
    exact ⟨u, by rw [← hu, reachMap_apply]⟩

/-- Intertwining passes to powers: `A P = P A₁` gives `Aʲ P = P A₁ʲ`. -/
private lemma pow_mul_eq_mul_pow {α : Type*} [Fintype α] [DecidableEq α] {A : Matrix ι ι ℝ}
    {P : Matrix ι α ℝ} {A₁ : Matrix α α ℝ} (h : A * P = P * A₁) (j : ℕ) :
    A ^ j * P = P * A₁ ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc,
      ← pow_succ]

/-- **The Kalman controllability decomposition.** Orthonormal coordinates
whose first block is the reachable subspace of `(A, G)`: `A` is block upper
triangular, `G` enters only the first block, and the first block
`(A₁, G₁) = (P₁ᵀ A P₁, P₁ᵀ G)` is controllable. -/
theorem exists_controllability_form (A : Matrix ι ι ℝ) (G : Matrix ι κ ℝ) :
    ∃ (k l : ℕ) (P₁ : Matrix ι (Fin k) ℝ) (P₂ : Matrix ι (Fin l) ℝ),
      P₁ᵀ * P₁ = 1 ∧ P₂ᵀ * P₂ = 1 ∧ P₂ᵀ * P₁ = 0 ∧ P₁ * P₁ᵀ + P₂ * P₂ᵀ = 1 ∧
      A * P₁ = P₁ * (P₁ᵀ * A * P₁) ∧ P₂ᵀ * A = P₂ᵀ * A * P₂ * P₂ᵀ ∧
      G = P₁ * (P₁ᵀ * G) ∧ P₂ᵀ * G = 0 ∧
      IsControllable (P₁ᵀ * A * P₁) (P₁ᵀ * G) ∧
      ∀ x, x ∈ reachableSubspace A G ↔ P₂ᵀ *ᵥ x = 0 := by
  obtain ⟨k, l, P₁, P₂, h₁, h₂, h₂₁, hres, hcol, hmem⟩ :=
    exists_orthonormal_split (reachableSubspace A G)
  -- the reachable subspace is `A`-invariant and contains the columns of `G`
  have hAP : P₂ᵀ * (A * P₁) = 0 := mul_eq_zero_of_forall_col fun j => by
    rw [col_mul]
    exact (hmem _).mp (mulVec_mem_reachableSubspace (hcol j))
  have hG : P₂ᵀ * G = 0 := mul_eq_zero_of_forall_col fun j => by
    have hGj : (fun i => G i j) = A ^ 0 *ᵥ (G *ᵥ Pi.single j 1) := by
      rw [pow_zero, one_mulVec, mulVec_single_one]
      rfl
    rw [hGj]
    exact (hmem _).mp (pow_mul_mulVec_mem_reachableSubspace 0 _)
  have hA₁ : A * P₁ = P₁ * (P₁ᵀ * A * P₁) := by
    rw [Matrix.mul_assoc P₁ᵀ]
    exact eq_mul_transpose_mul_of_resolution hres hAP
  have hG₁ : G = P₁ * (P₁ᵀ * G) := eq_mul_transpose_mul_of_resolution hres hG
  refine ⟨k, l, P₁, P₂, h₁, h₂, h₂₁, hres, hA₁,
    eq_mul_mul_transpose_of_resolution hres (by rw [Matrix.mul_assoc]; exact hAP), hG₁, hG,
    ?_, hmem⟩
  -- every `x₁` is reachable: lift it by `P₁`, reach it, and project back by `P₁ᵀ`
  rw [isControllable_iff_reachableSubspace_eq_top, Submodule.eq_top_iff']
  intro x₁
  have hlift : P₁ *ᵥ x₁ ∈ reachableSubspace A G := by
    rw [mulVec_eq_sum_col]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hcol j)
  obtain ⟨u, hu⟩ := LinearMap.mem_range.mp hlift
  have hproj : ∀ j : ℕ, P₁ᵀ * (A ^ j * G) = (P₁ᵀ * A * P₁) ^ j * (P₁ᵀ * G) := fun j => by
    calc P₁ᵀ * (A ^ j * G) = P₁ᵀ * (A ^ j * P₁) * (P₁ᵀ * G) := by
          conv_lhs => rw [hG₁]
          simp only [Matrix.mul_assoc]
      _ = (P₁ᵀ * P₁) * (P₁ᵀ * A * P₁) ^ j * (P₁ᵀ * G) := by
          rw [pow_mul_eq_mul_pow hA₁ j]
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [h₁, Matrix.one_mul]
  have hx₁ : x₁ = ∑ j : Fin (Fintype.card ι), ((P₁ᵀ * A * P₁) ^ (j : ℕ) * (P₁ᵀ * G)) *ᵥ u j := by
    calc x₁ = P₁ᵀ *ᵥ (P₁ *ᵥ x₁) := by rw [mulVec_mulVec, h₁, one_mulVec]
      _ = _ := by
        rw [← hu, reachMap_apply, mulVec_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [mulVec_mulVec, hproj]
  rw [hx₁]
  exact Submodule.sum_mem _ fun j _ => by
    rw [← mulVec_mulVec]
    exact pow_mul_mulVec_mem_reachableSubspace _ _

/-! ### The observability form -/

/-- **The Kalman observability decomposition.** Orthonormal coordinates
whose second block is unobserved: the second block is `A`-invariant, the
output reads only the first block, `C = C₁ P₁ᵀ` with `C₁ = C P₁`, and the
first block `(A₁, C₁) = (P₁ᵀ A P₁, C P₁)` is observable. This is the
controllability form of the dual pair `(Aᵀ, Cᵀ)`. -/
theorem exists_observability_form (A : Matrix ι ι ℝ) (C : Matrix π ι ℝ) :
    ∃ (k l : ℕ) (P₁ : Matrix ι (Fin k) ℝ) (P₂ : Matrix ι (Fin l) ℝ),
      P₁ᵀ * P₁ = 1 ∧ P₂ᵀ * P₂ = 1 ∧ P₂ᵀ * P₁ = 0 ∧ P₁ * P₁ᵀ + P₂ * P₂ᵀ = 1 ∧
      P₁ᵀ * A = P₁ᵀ * A * P₁ * P₁ᵀ ∧ A * P₂ = P₂ * (P₂ᵀ * A * P₂) ∧
      C = C * P₁ * P₁ᵀ ∧ C * P₂ = 0 ∧
      IsObservable (P₁ᵀ * A * P₁) (C * P₁) := by
  obtain ⟨k, l, P₁, P₂, h₁, h₂, h₂₁, hres, hA₁, hA₂, hC₁, hC₂, hctrl, -⟩ :=
    exists_controllability_form Aᵀ Cᵀ
  refine ⟨k, l, P₁, P₂, h₁, h₂, h₂₁, hres, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [transpose_mul, Matrix.mul_assoc] using congrArg transpose hA₁
  · simpa [transpose_mul, Matrix.mul_assoc] using congrArg transpose hA₂
  · simpa [transpose_mul, Matrix.mul_assoc] using congrArg transpose hC₁
  · simpa [transpose_mul] using congrArg transpose hC₂
  · have h := (isControllable_iff_isObservable_transpose _ _).mp hctrl
    simpa [transpose_mul, Matrix.mul_assoc] using h

/-! ### The stabilizability form -/

/-- A stabilizable pair has the whole space as its stabilizable subspace
`reachable ⊔ stable`: its orthogonal complement, the unstable uncontrollable
subspace, is zero. -/
theorem stabilizableSubspace_eq_top_of_isStabilizable {A : Matrix ι ι ℝ} {G : Matrix ι κ ℝ}
    (h : IsStabilizable (complexify A) (complexify G)) : stabilizableSubspace A G = ⊤ := by
  have hbot : dotOrthogonal (stabilizableSubspace A G) = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun v hv => eq_zero_of_mem_unstableUncontrollableSubspace h hv
  have hc := (isCompl_dotOrthogonal (stabilizableSubspace A G)).sup_eq_top
  rwa [hbot, sup_bot_eq] at hc

/-- **The Kalman stabilizability decomposition.** Orthonormal coordinates
whose first block is the stabilizable subspace `reachable ⊔ stable` of
`(A, G)`: `A` is block upper triangular, `G` enters only the first block, the
first block `(A₁, G₁) = (P₁ᵀ A P₁, P₁ᵀ G)` is stabilizable, and every
eigenvalue of `A₂ = P₂ᵀ A P₂` satisfies `1 ≤ |μ|`. -/
theorem exists_stabilizability_form (A : Matrix ι ι ℝ) (G : Matrix ι κ ℝ) :
    ∃ (k l : ℕ) (P₁ : Matrix ι (Fin k) ℝ) (P₂ : Matrix ι (Fin l) ℝ),
      P₁ᵀ * P₁ = 1 ∧ P₂ᵀ * P₂ = 1 ∧ P₂ᵀ * P₁ = 0 ∧ P₁ * P₁ᵀ + P₂ * P₂ᵀ = 1 ∧
      A * P₁ = P₁ * (P₁ᵀ * A * P₁) ∧ P₂ᵀ * A = P₂ᵀ * A * P₂ * P₂ᵀ ∧
      G = P₁ * (P₁ᵀ * G) ∧ P₂ᵀ * G = 0 ∧
      IsStabilizable (complexify (P₁ᵀ * A * P₁)) (complexify (P₁ᵀ * G)) ∧
      (∀ μ ∈ spectrum ℂ (complexify (P₂ᵀ * A * P₂)), 1 ≤ ‖μ‖) ∧
      ∀ x, x ∈ stabilizableSubspace A G ↔ P₂ᵀ *ᵥ x = 0 := by
  set W := Staircase.stairW A G with hWdef
  set P₁ := W.toRows₁ᵀ
  set P₂ := W.toRows₂ᵀ
  have hW : W = fromRows P₁ᵀ P₂ᵀ := by simp [P₁, P₂, fromRows_toRows]
  -- the rows of `W` are orthonormal, so `Wᵀ` is its inverse
  have hWWt : W * Wᵀ = 1 := by
    ext a b
    calc (W * Wᵀ) a b = (fun j => W a j) ⬝ᵥ (fun j => W b j) := by
          simp [mul_apply, dotProduct]
      _ = (1 : Matrix _ _ ℝ) a b := by
          rw [hWdef, Staircase.stairW_row_eq_basis, Staircase.stairW_row_eq_basis,
            Staircase.staircaseBasis_apply, Staircase.staircaseBasis_apply,
            Staircase.stairVec_dot, one_apply]
  have hWinv : Staircase.stairWinv A G = Wᵀ := by
    calc Staircase.stairWinv A G = Staircase.stairWinv A G * (W * Wᵀ) := by
          rw [hWWt, Matrix.mul_one]
      _ = Wᵀ := by rw [← Matrix.mul_assoc, Staircase.stairWinv_mul_stairW, Matrix.one_mul]
  have hWtW : Wᵀ * W = 1 := by rw [← hWinv]; exact Staircase.stairWinv_mul_stairW A G
  have hWt : Wᵀ = fromCols P₁ P₂ := by rw [hW, transpose_fromRows, transpose_transpose,
    transpose_transpose]
  -- the orthonormality relations, block by block
  have hgram : fromBlocks (P₁ᵀ * P₁) (P₁ᵀ * P₂) (P₂ᵀ * P₁) (P₂ᵀ * P₂) = fromBlocks 1 0 0 1 := by
    rw [← fromRows_mul_fromCols, ← hW, ← hWt, hWWt, fromBlocks_one]
  obtain ⟨h₁, -, h₂₁, h₂⟩ := fromBlocks_inj.mp hgram
  have hres : P₁ * P₁ᵀ + P₂ * P₂ᵀ = 1 := by rw [← fromCols_mul_fromRows, ← hW, ← hWt, hWtW]
  -- the staircase matrices in block form
  have hAblocks : Staircase.stairA A G =
      fromBlocks (P₁ᵀ * A * P₁) (P₁ᵀ * A * P₂) (P₂ᵀ * A * P₁) (P₂ᵀ * A * P₂) := by
    rw [Staircase.stairA_eq, hWinv, ← hWdef, hWt, hW, fromRows_mul, fromRows_mul_fromCols]
  have hGrows : Staircase.stairG A G = fromRows (P₁ᵀ * G) (P₂ᵀ * G) := by
    rw [Staircase.stairG_eq, ← hWdef, hW, fromRows_mul]
  have h₂₁A : P₂ᵀ * A * P₁ = 0 := by
    have h := Staircase.stairA_toBlocks₂₁ A G
    rwa [hAblocks, toBlocks_fromBlocks₂₁] at h
  have hG₂ : P₂ᵀ * G = 0 := by
    ext i j
    have h := Staircase.stairG_inr_eq_zero A G i j
    rwa [hGrows, fromRows_apply_inr] at h
  have hG₁ : Staircase.stairG₁ A G = P₁ᵀ * G := by
    ext i j
    simp [Staircase.stairG₁, hGrows]
  refine ⟨_, _, P₁, P₂, h₁, h₂, h₂₁, hres, ?_, eq_mul_mul_transpose_of_resolution hres h₂₁A,
    eq_mul_transpose_mul_of_resolution hres hG₂, hG₂, ?_, ?_, fun x => ?_⟩
  · rw [Matrix.mul_assoc P₁ᵀ]
    exact eq_mul_transpose_mul_of_resolution hres (by rw [← Matrix.mul_assoc]; exact h₂₁A)
  · have h := Staircase.stair_stabilizable A G
    rwa [hAblocks, toBlocks_fromBlocks₁₁, hG₁] at h
  · have h := Staircase.stairA₂_antistable A G
    rwa [hAblocks, toBlocks_fromBlocks₂₂] at h
  · rw [Staircase.mem_stabilizableSubspace_iff_inr, ← hWdef, hW, fromRows_mulVec, funext_iff]
    rfl

/-- **The reachable subspace is the span of every `AʲG`**, not only the first
`card ι` of them (Cayley–Hamilton, `pow_mul_mulVec_mem_reachableSubspace`). -/
theorem reachableSubspace_eq_iSup (A : Matrix ι ι ℝ) (G : Matrix ι κ ℝ) :
    reachableSubspace A G = ⨆ j : ℕ, LinearMap.range ((A ^ j * G).mulVecLin) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hx
    rw [reachMap_apply]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.mem_iSup_of_mem (j : ℕ) ⟨u j, rfl⟩
  · refine iSup_le fun j => ?_
    rintro _ ⟨u, rfl⟩
    have h := pow_mul_mulVec_mem_reachableSubspace (A := A) (G := G) j u
    rwa [mulVec_mulVec] at h

/-- **The unobservable subspace is the set of states never seen**: the output
`C Aᵏ x` vanishes at every time, not only for `k < card ι` (Cayley–Hamilton). -/
theorem mem_unobservableSubspace_iff_forall {A : Matrix ι ι ℝ} {C : Matrix π ι ℝ}
    {x : ι → ℝ} : x ∈ unobservableSubspace A C ↔ ∀ k : ℕ, C *ᵥ (A ^ k *ᵥ x) = 0 := by
  rw [mem_unobservableSubspace_iff]
  constructor
  · intro h k
    rw [mulVec_mulVec]
    exact mul_pow_mulVec_eq_zero_of_forall_lt_card A C (fun k hk => h ⟨k, hk⟩) k
  · intro h k
    rw [← mulVec_mulVec]
    exact h k

/-! ### The stable subspace is the set of decaying states -/

/-- **A decaying trajectory starts in the stable subspace.** If `Aᵏ x → 0`, then
`x` lies in the range of the stable spectral projection of `A`.

The antistable part `y = P_a x` decays too, since `P_a` commutes with `A`. In
orthonormal coordinates `P₁` for the range of `P_a`, the restriction
`A₁ = P₁ᵀ A P₁` has every eigenvalue on or outside the unit circle (the
antistable factor of the characteristic polynomial annihilates that range), so
its decaying orbit `P₁ᵀ y` is zero (`eq_zero_of_tendsto_pow_mulVec'`). -/
theorem mem_stableSubspace_of_tendsto {A : Matrix ι ι ℝ} {x : ι → ℝ}
    (hx : Tendsto (fun k => A ^ k *ᵥ x) atTop (𝓝 0)) : x ∈ stableSubspace A := by
  set Pa := antiProj A
  set V : Submodule ℝ (ι → ℝ) := LinearMap.range Pa.mulVecLin
  have hPaPa : Pa * Pa = Pa := antiProj_mul_self A
  have hcommk : ∀ k : ℕ, Pa * A ^ k = A ^ k * Pa := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← antiProj_comm,
        ← Matrix.mul_assoc]
  -- `V` is `A`-invariant, and `P_a` fixes it
  have hinv : ∀ z ∈ V, A *ᵥ z ∈ V := by
    rintro z ⟨w, rfl⟩
    exact ⟨A *ᵥ w, by
      change Pa *ᵥ (A *ᵥ w) = A *ᵥ (Pa *ᵥ w)
      rw [mulVec_mulVec, mulVec_mulVec, antiProj_comm]⟩
  have hfix : ∀ z ∈ V, Pa *ᵥ z = z := by
    rintro z ⟨w, rfl⟩
    change Pa *ᵥ (Pa *ᵥ w) = Pa *ᵥ w
    rw [mulVec_mulVec, hPaPa]
  obtain ⟨k, l, P₁, P₂, h₁, -, -, hres, hcol, hmem⟩ := exists_orthonormal_split V
  have hAP : P₂ᵀ * (A * P₁) = 0 := mul_eq_zero_of_forall_col fun j => by
    rw [col_mul]
    exact (hmem _).mp (hinv _ (hcol j))
  have hA₁ : A * P₁ = P₁ * (P₁ᵀ * A * P₁) := by
    rw [Matrix.mul_assoc P₁ᵀ]
    exact eq_mul_transpose_mul_of_resolution hres hAP
  have hPaP₁ : Pa * P₁ = P₁ := by
    ext i j
    have := congrFun (hfix _ (hcol j)) i
    simpa [mulVec, dotProduct, mul_apply] using this
  -- every eigenvalue of the restriction lies on or outside the unit circle
  have hspec : ∀ μ ∈ spectrum ℂ (complexify (P₁ᵀ * A * P₁)), 1 ≤ ‖μ‖ := by
    intro μ hμ
    obtain ⟨v, hv, hAv⟩ := exists_mulVec_eq_smul_of_mem_spectrum hμ
    set u := complexify P₁ *ᵥ v
    have hAu : complexify A *ᵥ u = μ • u := by
      rw [mulVec_mulVec, ← complexify_mul, hA₁, complexify_mul, ← mulVec_mulVec, hAv,
        mulVec_smul]
    have hu : u ≠ 0 := fun h0 => hv (by
      have := congrArg (fun w => complexify P₁ᵀ *ᵥ w) h0
      simpa [u, mulVec_mulVec, ← complexify_mul, h₁, complexify_one] using this)
    have hann : Polynomial.aeval (complexify A) (charpolyAntistable (complexify A)) *ᵥ u = 0 := by
      rw [show u = complexify Pa *ᵥ u by
            rw [mulVec_mulVec, ← complexify_mul, hPaP₁], mulVec_mulVec,
        aeval_charpolyAntistable_mul_antiProj, zero_mulVec]
    rw [aeval_mulVec_of_mulVec_eq_smul hAu] at hann
    rcases smul_eq_zero.mp hann with h | h
    · exact not_lt.mp (not_norm_lt_one_of_isRoot_charpolyAntistable h)
    · exact absurd h hu
  -- the antistable part of `x` decays, and so do its coordinates
  set y := Pa *ᵥ x
  have hyV : y ∈ V := ⟨x, rfl⟩
  have hy : y = P₁ *ᵥ (P₁ᵀ *ᵥ y) := by
    calc y = (P₁ * P₁ᵀ + P₂ * P₂ᵀ) *ᵥ y := by rw [hres, one_mulVec]
      _ = P₁ *ᵥ (P₁ᵀ *ᵥ y) := by
        rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, (hmem y).mp hyV, mulVec_zero,
          add_zero]
  have hydef : y = Pa *ᵥ x := rfl
  have hpow : ∀ j : ℕ, (P₁ᵀ * A * P₁) ^ j *ᵥ (P₁ᵀ *ᵥ y) = P₁ᵀ *ᵥ (Pa *ᵥ (A ^ j *ᵥ x)) := by
    intro j
    have hPj : A ^ j * P₁ = P₁ * (P₁ᵀ * A * P₁) ^ j := pow_mul_eq_mul_pow hA₁ j
    calc (P₁ᵀ * A * P₁) ^ j *ᵥ (P₁ᵀ *ᵥ y)
        = ((P₁ᵀ * P₁) * (P₁ᵀ * A * P₁) ^ j) *ᵥ (P₁ᵀ *ᵥ y) := by rw [h₁, Matrix.one_mul]
      _ = (P₁ᵀ * (A ^ j * P₁)) *ᵥ (P₁ᵀ *ᵥ y) := by rw [hPj, Matrix.mul_assoc]
      _ = P₁ᵀ *ᵥ (A ^ j *ᵥ (P₁ *ᵥ (P₁ᵀ *ᵥ y))) := by simp only [← mulVec_mulVec]
      _ = P₁ᵀ *ᵥ (A ^ j *ᵥ y) := by rw [← hy]
      _ = P₁ᵀ *ᵥ (Pa *ᵥ (A ^ j *ᵥ x)) := by
        rw [hydef]
        congr 1
        rw [mulVec_mulVec, ← hcommk, ← mulVec_mulVec]
  have hdecay : Tendsto (fun j => (P₁ᵀ * A * P₁) ^ j *ᵥ (P₁ᵀ *ᵥ y)) atTop (𝓝 0) := by
    have hc : Continuous fun z : ι → ℝ => P₁ᵀ *ᵥ (Pa *ᵥ z) :=
      continuous_const.matrix_mulVec (continuous_const.matrix_mulVec continuous_id)
    have h0 := (hc.tendsto 0).comp hx
    simp only [mulVec_zero] at h0
    exact h0.congr fun j => (hpow j).symm
  have hy0 : y = 0 := by
    rw [hy, eq_zero_of_tendsto_pow_mulVec' hspec hdecay, mulVec_zero]
  -- so `x = P_s x`, which lies in the stable subspace
  refine ⟨x, ?_⟩
  change stabProj A *ᵥ x = x
  have h := congrArg (fun M => M *ᵥ x) (stabProj_add_antiProj A)
  simp only [add_mulVec, one_mulVec] at h
  rw [show antiProj A *ᵥ x = 0 from hy0, add_zero] at h
  exact h

/-- **The stable subspace is the set of decaying states**: `x ∈ stableSubspace A`
iff `Aᵏ x → 0`. -/
theorem mem_stableSubspace_iff_tendsto {A : Matrix ι ι ℝ} {x : ι → ℝ} :
    x ∈ stableSubspace A ↔ Tendsto (fun k => A ^ k *ᵥ x) atTop (𝓝 0) :=
  ⟨tendsto_pow_mulVec_of_mem_stableSubspace, mem_stableSubspace_of_tendsto⟩

end LinearSystems
