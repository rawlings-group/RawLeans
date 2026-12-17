/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/
import RawLeans.LinearSystems.Controllability
import RawLeans.Matrix.StableSplit
import RawLeans.Matrix.Spectral.Splitting
import RawLeans.LinearSystems.Detectability

/-!
# Reachable, stabilizable and unstable-uncontrollable subspaces

For a real matrix pair `(A, G)`, with `A : Matrix ι ι ℝ` and
`G : Matrix ι κ ℝ`, this file defines

* `LinearSystems.reachMap A G`: the map `(u₀, …, u_{N-1}) ↦ Σⱼ AʲG uⱼ`
  with `N = card ι`, and its range `reachableSubspace A G`;
* `stabilizableSubspace A G`: the reachable subspace plus the stable
  subspace of `A`;
* `unstableUncontrollableSubspace A G`: the dot-product annihilator of the
  stabilizable subspace;
* `NoUnitCircleUncontrollable A G`: no uncontrollable eigenvalue of `(A, G)`
  on the unit circle, in the left-eigenvector (PBH) form.

Main results:

* `pow_mul_mulVec_mem_reachableSubspace`: `AᵏG u` is reachable for every
  `k`, by Cayley–Hamilton;
* `mulVec_mem_reachableSubspace` and `mulVec_mem_stabilizableSubspace`: both
  subspaces are `A`-invariant.

A change of state coordinates `x̃ = T x` with two-sided inverse `T⁺` sends
`(A, G, C)` to `(T A T⁺, T G, C T⁺)`:

* `antistableUncontrollableSubspace A G`: the annihilator of
  `reachable ⊔ spectralSubspace A (‖μ‖ ≤ 1)`, the uncontrollable directions
  whose modes satisfy `|λ| > 1`; it lies in the unstable, uncontrollable
  subspace
  (`antistableUncontrollableSubspace_le_unstableUncontrollableSubspace`);
* `mem_reachableSubspace_conj_iff`, `mem_stableSubspace_conj_iff`,
  `mem_stabilizableSubspace_conj_iff`: the subspaces move with `T`;
  `mem_unstableUncontrollableSubspace_conj_iff`,
  `mem_antistableUncontrollableSubspace_conj_iff`: the annihilators move with
  `T⁺ᵀ` (`v` lies in the new subspace exactly when `Tᵀ v` lies in the old
  one), as the kernel of a congruence `T Σ Tᵀ` does;
* `isDetectable_conj_iff`, `isStabilizable_conj_iff`,
  `noUnitCircleUncontrollable_conj_iff`: the Hautus conditions are
  coordinate-free;
* `UnitCircleUncontrollableSemisimple A G`: no uncontrollable Jordan chain of
  length two at a unit-circle eigenvalue (coordinate-free by
  `unitCircleUncontrollableSemisimple_conj_iff`, and implied by
  `NoUnitCircleUncontrollable`);
* `eq_zero_of_mem_unstableUncontrollableSubspace`: under stabilizability the
  unstable, uncontrollable subspace is zero;
* `mem_stabilizableSubspace_fromBlocks_iff`,
  `mem_unstableUncontrollableSubspace_fromBlocks_iff`: in the stabilizability
  form `A = [[A₁, A₁₂], [0, A₂]]`, `G = [G₁; 0]` with `(A₁, G₁)` stabilizable
  and `|λ(A₂)| ≥ 1`, the stabilizable subspace is the first block of
  coordinates and the unstable, uncontrollable subspace the second.
-/

namespace LinearSystems

open Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
variable (A : Matrix ι ι ℝ) (G : Matrix ι κ ℝ)

/-- The reachability map of `(A, G)`: an input sequence of length
`N = card ι` goes to `Σⱼ AʲG uⱼ`, the state reached from the origin. -/
noncomputable def reachMap : (Fin (Fintype.card ι) → κ → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun us := ∑ j : Fin (Fintype.card ι), (A ^ (j : ℕ) * G) *ᵥ us j
  map_add' us vs := by
    simp only [Pi.add_apply, Matrix.mulVec_add, Finset.sum_add_distrib]
  map_smul' c us := by
    simp only [Pi.smul_apply, Matrix.mulVec_smul, RingHom.id_apply, Finset.smul_sum]

/-- The reachability map sends `u` to `Σⱼ AʲG uⱼ`. -/
lemma reachMap_apply (us : Fin (Fintype.card ι) → κ → ℝ) :
    reachMap A G us = ∑ j : Fin (Fintype.card ι), (A ^ (j : ℕ) * G) *ᵥ us j := rfl

/-- The reachable subspace of `(A, G)`: the range of the reachability
map. -/
noncomputable def reachableSubspace : Submodule ℝ (ι → ℝ) :=
  LinearMap.range (reachMap A G)

/-- The stabilizable subspace of `(A, G)`: the reachable subspace plus the
stable subspace of `A`. -/
noncomputable def stabilizableSubspace : Submodule ℝ (ι → ℝ) :=
  reachableSubspace A G ⊔ stableSubspace A

/-- The unstable, uncontrollable subspace of `(A, G)`: the vectors
orthogonal (for the dot product) to the stabilizable subspace. -/
noncomputable def unstableUncontrollableSubspace : Submodule ℝ (ι → ℝ) where
  carrier := {v | ∀ u ∈ stabilizableSubspace A G, u ⬝ᵥ v = 0}
  add_mem' ha hb u hu := by rw [dotProduct_add, ha u hu, hb u hu, add_zero]
  zero_mem' _ _ := dotProduct_zero _
  smul_mem' c v hv u hu := by rw [dotProduct_smul, hv u hu, smul_zero]

/-- `(A, G)` has no uncontrollable eigenvalue on the unit circle: a left
eigenvector `v` of `A` for an eigenvalue `μ` with `‖μ‖ = 1` and `vᴴG = 0`
is zero. -/
def NoUnitCircleUncontrollable : Prop :=
  ∀ (μ : ℂ) (v : ι → ℂ), ‖μ‖ = 1 →
    (complexify A)ᵀ *ᵥ v = μ • v → (complexify G)ᵀ *ᵥ v = 0 → v = 0

/-- `(0, 0)` has no uncontrollable eigenvalue on the unit circle: its only eigenvalue is
`0`. -/
example : NoUnitCircleUncontrollable (0 : Matrix (Fin 1) (Fin 1) ℝ)
    (0 : Matrix (Fin 1) (Fin 1) ℝ) := by
  intro μ v hμ hAv _
  rw [complexify_zero, transpose_zero, zero_mulVec, eq_comm, smul_eq_zero] at hAv
  exact hAv.resolve_left (by rintro rfl; norm_num at hμ)

variable {A G}

/-- `AᵏG u` is reachable for every `k`. For `k < card ι` it is one slot of
the reachability map; beyond that, Cayley–Hamilton writes `Aᵏ` through
strictly lower powers. -/
lemma pow_mul_mulVec_mem_reachableSubspace (k : ℕ) (u : κ → ℝ) :
    A ^ k *ᵥ (G *ᵥ u) ∈ reachableSubspace A G := by
  set N := Fintype.card ι
  rcases Nat.eq_zero_or_pos N with hN0 | hN0
  · -- the state space is trivial
    have hempty : IsEmpty ι := Fintype.card_eq_zero_iff.mp hN0
    rw [Subsingleton.elim (A ^ k *ᵥ (G *ᵥ u)) 0]
    exact Submodule.zero_mem _
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases Nat.lt_or_ge k N with hk | hk
  · -- a single slot of the reachability map
    refine ⟨(Pi.single ⟨k, hk⟩ u : Fin N → κ → ℝ), ?_⟩
    rw [reachMap_apply, Finset.sum_eq_single ⟨k, hk⟩]
    · rw [Pi.single_eq_same, ← Matrix.mulVec_mulVec]
    · intro i _ hij
      rw [Pi.single_eq_of_ne hij, Matrix.mulVec_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · -- Cayley–Hamilton: `A^N = q(A)` for `q = X^N − χ_A` of degree `< N`
    set q : Polynomial ℝ := Polynomial.X ^ N - A.charpoly with hq_def
    have hAN : A ^ N = Polynomial.aeval A q := by
      rw [hq_def, map_sub, Matrix.aeval_self_charpoly, sub_zero, map_pow,
        Polynomial.aeval_X]
    have hdegq : q.natDegree < N := by
      have hcharpoly_monic := A.charpoly_monic
      have hcharpoly_deg : A.charpoly.natDegree = N := Matrix.charpoly_natDegree_eq_dim A
      rcases eq_or_ne q 0 with hq_zero | hq_nonzero
      · rw [hq_zero]
        simpa using hN0
      have hdeg_lt_XN : q.degree < (Polynomial.X ^ N : Polynomial ℝ).degree := by
        rw [hq_def]
        refine Polynomial.degree_sub_lt_left ?_ (pow_ne_zero N Polynomial.X_ne_zero) ?_
        · rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree
            hcharpoly_monic.ne_zero, hcharpoly_deg]
        · rw [Polynomial.leadingCoeff_X_pow, hcharpoly_monic.leadingCoeff]
      have hdeg_lt_N : q.degree < (N : ℕ) := by
        rwa [Polynomial.degree_X_pow] at hdeg_lt_XN
      exact Polynomial.natDegree_lt_iff_degree_lt hq_nonzero |>.mpr
        (by exact_mod_cast hdeg_lt_N)
    -- `A^k = A^(k-N) A^N` is a combination of the powers `A^(k-N+i)`, `i ≤ deg q`
    have hAk_as_sum : A ^ k = ∑ i ∈ Finset.range (q.natDegree + 1),
        q.coeff i • A ^ (k - N + i) := by
      rw [show A ^ k = A ^ (k - N) * A ^ N by rw [← pow_add]; congr 1; omega, hAN,
        Polynomial.aeval_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_smul, ← pow_add]
    rw [hAk_as_sum, Matrix.sum_mulVec]
    refine Submodule.sum_mem _ fun i hi => ?_
    rw [Matrix.smul_mulVec]
    refine Submodule.smul_mem _ _ (ih (k - N + i) ?_)
    have := Finset.mem_range.mp hi
    omega

/-- The reachable subspace is `A`-invariant. -/
lemma mulVec_mem_reachableSubspace {x : ι → ℝ} (hx : x ∈ reachableSubspace A G) :
    A *ᵥ x ∈ reachableSubspace A G := by
  obtain ⟨us, rfl⟩ := hx
  rw [reachMap_apply, Matrix.mulVec_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ', ← Matrix.mulVec_mulVec]
  exact pow_mul_mulVec_mem_reachableSubspace _ _

/-- The stable subspace of `A` is `A`-invariant, since `A` commutes with the
stable projection. -/
lemma mulVec_mem_stableSubspace {x : ι → ℝ} (hx : x ∈ stableSubspace A) :
    A *ᵥ x ∈ stableSubspace A := by
  obtain ⟨y, hy⟩ := hx
  rw [Matrix.mulVecLin_apply] at hy
  refine ⟨A *ᵥ y, ?_⟩
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← stabProj_comm,
    ← Matrix.mulVec_mulVec, hy]

/-- The stabilizable subspace is `A`-invariant. -/
lemma mulVec_mem_stabilizableSubspace {x : ι → ℝ} (hx : x ∈ stabilizableSubspace A G) :
    A *ᵥ x ∈ stabilizableSubspace A G := by
  obtain ⟨r, hr, s, hs, rfl⟩ := Submodule.mem_sup.mp hx
  rw [Matrix.mulVec_add]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (mulVec_mem_reachableSubspace hr))
    (Submodule.mem_sup_right (mulVec_mem_stableSubspace hs))

/-- The columns of `G` are reachable. -/
lemma mulVec_mem_stabilizableSubspace_of_input (u : κ → ℝ) :
    G *ᵥ u ∈ stabilizableSubspace A G := by
  have h := pow_mul_mulVec_mem_reachableSubspace (A := A) (G := G) 0 u
  rw [pow_zero, Matrix.one_mulVec] at h
  exact Submodule.mem_sup_left h

end LinearSystems

/-! ### The antistable, uncontrollable subspace and changes of coordinates -/

namespace LinearSystems

open Matrix

variable {ι ι' κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  [Fintype κ]

/-- **The antistable, uncontrollable subspace** of `(A, G)`: the vectors
orthogonal (for the dot product) to the reachable subspace and to the real
spectral subspace of the eigenvalues with `|λ| ≤ 1`. -/
noncomputable def antistableUncontrollableSubspace (A : Matrix ι ι ℝ) (G : Matrix ι κ ℝ) :
    Submodule ℝ (ι → ℝ) where
  carrier := {v | ∀ u ∈ reachableSubspace A G ⊔ spectralSubspace A (fun μ => ‖μ‖ ≤ 1),
    u ⬝ᵥ v = 0}
  add_mem' ha hb u hu := by rw [dotProduct_add, ha u hu, hb u hu, add_zero]
  zero_mem' _ _ := dotProduct_zero _
  smul_mem' c v hv u hu := by rw [dotProduct_smul, hv u hu, smul_zero]

variable {T : Matrix ι' ι ℝ} {Tinv : Matrix ι ι' ℝ}

/-- A change of coordinates maps reachable states to reachable states:
`x ∈ R(A, G) ⇒ T x ∈ R(T A T⁺, T G)`. -/
lemma mulVec_mem_reachableSubspace_conj (hT : Tinv * T = 1) (hT' : T * Tinv = 1)
    {A : Matrix ι ι ℝ} {G : Matrix ι κ ℝ} {x : ι → ℝ} (hx : x ∈ reachableSubspace A G) :
    T *ᵥ x ∈ reachableSubspace (T * A * Tinv) (T * G) := by
  obtain ⟨us, rfl⟩ := hx
  rw [reachMap_apply, mulVec_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  -- `T Aʲ G u = (T A T⁺)ʲ (T G) u`
  have hterm : T *ᵥ ((A ^ (j : ℕ) * G) *ᵥ us j)
      = (T * A * Tinv) ^ (j : ℕ) *ᵥ ((T * G) *ᵥ us j) := by
    rw [pow_conj_of_mul_eq_one hT hT', mulVec_mulVec, mulVec_mulVec]
    congr 1
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Tinv T, hT, Matrix.one_mul]
  rw [hterm]
  exact pow_mul_mulVec_mem_reachableSubspace _ _

/-- **The reachable subspace moves with the coordinates**:
`x ∈ R(T A T⁺, T G) ↔ T⁺ x ∈ R(A, G)`. -/
theorem mem_reachableSubspace_conj_iff (hT : Tinv * T = 1) (hT' : T * Tinv = 1)
    (A : Matrix ι ι ℝ) (G : Matrix ι κ ℝ) (x : ι' → ℝ) :
    x ∈ reachableSubspace (T * A * Tinv) (T * G) ↔ Tinv *ᵥ x ∈ reachableSubspace A G := by
  constructor
  · intro hx
    have h := mulVec_mem_reachableSubspace_conj hT' hT hx
    have hA : Tinv * (T * A * Tinv) * T = A := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Tinv T, hT, Matrix.one_mul, Matrix.mul_one]
    rwa [hA, ← Matrix.mul_assoc, hT, Matrix.one_mul] at h
  · intro hx
    have h := mulVec_mem_reachableSubspace_conj hT hT' hx
    rwa [mulVec_mulVec, hT', one_mulVec] at h

omit [Fintype κ] in
/-- **The stable subspace moves with the coordinates**:
`x ∈ stable(T A T⁺) ↔ T⁺ x ∈ stable(A)`. -/
theorem mem_stableSubspace_conj_iff (hT : Tinv * T = 1) (hT' : T * Tinv = 1)
    (A : Matrix ι ι ℝ) (x : ι' → ℝ) :
    x ∈ stableSubspace (T * A * Tinv) ↔ Tinv *ᵥ x ∈ stableSubspace A := by
  rw [stableSubspace_eq_spectralSubspace, stableSubspace_eq_spectralSubspace]
  exact mem_spectralSubspace_conj_iff A _ norm_lt_one_conj_iff hT hT' x

/-- Membership in a sum of two subspaces moves with the coordinates when
membership in each summand does. -/
private lemma mem_sup_conj_iff {V W : Submodule ℝ (ι → ℝ)} {V' W' : Submodule ℝ (ι' → ℝ)}
    (hT : Tinv * T = 1) (hT' : T * Tinv = 1)
    (hV : ∀ x, x ∈ V' ↔ Tinv *ᵥ x ∈ V) (hW : ∀ x, x ∈ W' ↔ Tinv *ᵥ x ∈ W) (x : ι' → ℝ) :
    x ∈ V' ⊔ W' ↔ Tinv *ᵥ x ∈ V ⊔ W := by
  have hback : ∀ y, Tinv *ᵥ (T *ᵥ y) = y := fun y => by rw [mulVec_mulVec, hT, one_mulVec]
  constructor
  · intro hx
    obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
    rw [mulVec_add]
    exact Submodule.add_mem_sup ((hV v).mp hv) ((hW w).mp hw)
  · intro hx
    obtain ⟨v, hv, w, hw, hvw⟩ := Submodule.mem_sup.mp hx
    -- `x = T (T⁺ x) = T v + T w`
    have hx_eq : x = T *ᵥ v + T *ᵥ w := by
      rw [← mulVec_add, hvw, mulVec_mulVec, hT', one_mulVec]
    rw [hx_eq]
    exact Submodule.add_mem_sup ((hV _).mpr (by rwa [hback])) ((hW _).mpr (by rwa [hback]))

/-- **The stabilizable subspace moves with the coordinates**. -/
theorem mem_stabilizableSubspace_conj_iff (hT : Tinv * T = 1) (hT' : T * Tinv = 1)
    (A : Matrix ι ι ℝ) (G : Matrix ι κ ℝ) (x : ι' → ℝ) :
    x ∈ stabilizableSubspace (T * A * Tinv) (T * G) ↔ Tinv *ᵥ x ∈ stabilizableSubspace A G :=
  mem_sup_conj_iff hT hT' (mem_reachableSubspace_conj_iff hT hT' A G)
    (mem_stableSubspace_conj_iff hT hT' A) x

/-- The subspace `reachable ⊔ spectral(|λ| ≤ 1)` moves with the coordinates. -/
private lemma mem_reachable_sup_disc_conj_iff (hT : Tinv * T = 1) (hT' : T * Tinv = 1)
    (A : Matrix ι ι ℝ) (G : Matrix ι κ ℝ) (x : ι' → ℝ) :
    x ∈ reachableSubspace (T * A * Tinv) (T * G)
        ⊔ spectralSubspace (T * A * Tinv) (fun μ => ‖μ‖ ≤ 1)
      ↔ Tinv *ᵥ x ∈ reachableSubspace A G ⊔ spectralSubspace A (fun μ => ‖μ‖ ≤ 1) :=
  mem_sup_conj_iff hT hT' (mem_reachableSubspace_conj_iff hT hT' A G)
    (mem_spectralSubspace_conj_iff A _ norm_le_one_conj_iff hT hT') x

/-- Dot-product annihilators move with `T⁺ᵀ` when the annihilated subspaces
move with `T`: `v ⟂ V'` exactly when `Tᵀ v ⟂ V`. -/
private lemma annihilator_conj_iff {V : Submodule ℝ (ι → ℝ)} {V' : Submodule ℝ (ι' → ℝ)}
    (hT : Tinv * T = 1) (hT' : T * Tinv = 1) (hV : ∀ x, x ∈ V' ↔ Tinv *ᵥ x ∈ V)
    (v : ι' → ℝ) :
    (∀ u ∈ V', u ⬝ᵥ v = 0) ↔ ∀ y ∈ V, y ⬝ᵥ (Tᵀ *ᵥ v) = 0 := by
  constructor
  · intro h y hy
    rw [← mulVec_dotProduct_eq]
    exact h _ ((hV _).mpr (by rwa [mulVec_mulVec, hT, one_mulVec]))
  · intro h u hu
    rw [show u = T *ᵥ (Tinv *ᵥ u) by rw [mulVec_mulVec, hT', one_mulVec],
      mulVec_dotProduct_eq]
    exact h _ ((hV u).mp hu)

/-- **The unstable, uncontrollable subspace moves with `T⁺ᵀ`**:
`v ∈ 𝒳_{u,uc}(T A T⁺, T G) ↔ Tᵀ v ∈ 𝒳_{u,uc}(A, G)`. -/
theorem mem_unstableUncontrollableSubspace_conj_iff (hT : Tinv * T = 1) (hT' : T * Tinv = 1)
    (A : Matrix ι ι ℝ) (G : Matrix ι κ ℝ) (v : ι' → ℝ) :
    v ∈ unstableUncontrollableSubspace (T * A * Tinv) (T * G)
      ↔ Tᵀ *ᵥ v ∈ unstableUncontrollableSubspace A G :=
  annihilator_conj_iff hT hT' (mem_stabilizableSubspace_conj_iff hT hT' A G) v

/-- **The antistable, uncontrollable subspace moves with `T⁺ᵀ`**:
`v ∈ 𝒳_{a,uc}(T A T⁺, T G) ↔ Tᵀ v ∈ 𝒳_{a,uc}(A, G)`. -/
theorem mem_antistableUncontrollableSubspace_conj_iff (hT : Tinv * T = 1)
    (hT' : T * Tinv = 1) (A : Matrix ι ι ℝ) (G : Matrix ι κ ℝ) (v : ι' → ℝ) :
    v ∈ antistableUncontrollableSubspace (T * A * Tinv) (T * G)
      ↔ Tᵀ *ᵥ v ∈ antistableUncontrollableSubspace A G :=
  annihilator_conj_iff hT hT' (mem_reachable_sup_disc_conj_iff hT hT' A G) v

omit [DecidableEq ι'] in
/-- **The antistable, uncontrollable subspace lies in the unstable,
uncontrollable one**: the stable subspace lies in the spectral subspace of
`|λ| ≤ 1`, so a vector orthogonal to the larger sum is orthogonal to the
smaller one. -/
theorem antistableUncontrollableSubspace_le_unstableUncontrollableSubspace
    (A : Matrix ι ι ℝ) (G : Matrix ι κ ℝ) :
    antistableUncontrollableSubspace A G ≤ unstableUncontrollableSubspace A G := by
  intro v hv u hu
  exact hv u ((sup_le_sup_left
    (stableSubspace_le_spectralSubspace norm_le_one_conj_iff fun _ h => h.le) _) hu)

omit [DecidableEq ι'] [Fintype κ] in
/-- An unobserved eigenvector of `A` gives one of `T A T⁺` through `T`. -/
private lemma isDetectable_of_conj {C : Matrix κ ι ℝ} (hT : Tinv * T = 1) (A : Matrix ι ι ℝ)
    (h : IsDetectable (complexify (T * A * Tinv)) (complexify (C * Tinv))) :
    IsDetectable (complexify A) (complexify C) := by
  intro μ v hμ hAv hCv
  have hTinvT : complexify Tinv * complexify T = 1 := by
    rw [← complexify_mul, hT, complexify_one]
  -- `T v` is an unobserved eigenvector of `T A T⁺`
  have hTv := h μ (complexify T *ᵥ v) hμ (by
    rw [complexify_mul, complexify_mul, mulVec_mulVec, Matrix.mul_assoc, hTinvT,
      Matrix.mul_one, ← mulVec_mulVec, hAv, mulVec_smul]) (by
    rw [complexify_mul, mulVec_mulVec, Matrix.mul_assoc, hTinvT, Matrix.mul_one, hCv])
  have h1 := congrArg (complexify Tinv *ᵥ ·) hTv
  simpa only [mulVec_mulVec, hTinvT, one_mulVec, mulVec_zero] using h1

omit [Fintype κ] in
/-- **Detectability is coordinate-free**: `(T A T⁺, C T⁺)` is detectable
exactly when `(A, C)` is. -/
theorem isDetectable_conj_iff {C : Matrix κ ι ℝ} (hT : Tinv * T = 1) (hT' : T * Tinv = 1)
    (A : Matrix ι ι ℝ) :
    IsDetectable (complexify (T * A * Tinv)) (complexify (C * Tinv))
      ↔ IsDetectable (complexify A) (complexify C) := by
  refine ⟨isDetectable_of_conj hT A, fun h => isDetectable_of_conj hT' _ ?_⟩
  have hA : Tinv * (T * A * Tinv) * T = A := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Tinv T, hT, Matrix.one_mul, Matrix.mul_one]
  rwa [hA, Matrix.mul_assoc, hT, Matrix.mul_one]

omit [Fintype κ] in
/-- An uncontrollable unit-circle left eigenvector of `T A T⁺` gives one of
`A` through `Tᵀ`. -/
private lemma noUnitCircleUncontrollable_of_conj {G : Matrix ι κ ℝ} (hT : Tinv * T = 1)
    (hT' : T * Tinv = 1) (A : Matrix ι ι ℝ) (h : NoUnitCircleUncontrollable A G) :
    NoUnitCircleUncontrollable (T * A * Tinv) (T * G) := by
  intro μ v hμ hAv hGv
  have hTt : (complexify Tinv)ᵀ * (complexify T)ᵀ = 1 := by
    rw [← transpose_mul, ← complexify_mul, hT', complexify_one, transpose_one]
  have hTt' : (complexify T)ᵀ * (complexify Tinv)ᵀ = 1 := by
    rw [← transpose_mul, ← complexify_mul, hT, complexify_one, transpose_one]
  -- `Tᵀ v` is an uncontrollable unit-circle left eigenvector of `A`
  have hM : (complexify T)ᵀ * (complexify (T * A * Tinv))ᵀ
      = (complexify A)ᵀ * (complexify T)ᵀ := by
    rw [complexify_mul, complexify_mul, transpose_mul, transpose_mul, ← Matrix.mul_assoc, hTt',
      Matrix.one_mul]
  have hw := h μ ((complexify T)ᵀ *ᵥ v) hμ (by
    rw [mulVec_mulVec, ← hM, ← mulVec_mulVec, hAv, mulVec_smul]) (by
    rw [mulVec_mulVec, ← transpose_mul, ← complexify_mul]
    exact hGv)
  have h1 := congrArg ((complexify Tinv)ᵀ *ᵥ ·) hw
  simpa only [mulVec_mulVec, hTt, one_mulVec, mulVec_zero] using h1

omit [Fintype κ] in
/-- **"No uncontrollable unit-circle eigenvalue" is coordinate-free.** -/
theorem noUnitCircleUncontrollable_conj_iff {G : Matrix ι κ ℝ} (hT : Tinv * T = 1)
    (hT' : T * Tinv = 1) (A : Matrix ι ι ℝ) :
    NoUnitCircleUncontrollable (T * A * Tinv) (T * G) ↔ NoUnitCircleUncontrollable A G := by
  refine ⟨fun h => ?_, noUnitCircleUncontrollable_of_conj hT hT' A⟩
  have h' := noUnitCircleUncontrollable_of_conj hT' hT _ h
  have hA : Tinv * (T * A * Tinv) * T = A := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Tinv T, hT, Matrix.one_mul, Matrix.mul_one]
  rwa [hA, ← Matrix.mul_assoc, hT, Matrix.one_mul] at h'

omit [Fintype κ] in
/-- An unexcited left eigenvector of `T A T⁺` at `|λ| ≥ 1` gives one of `A`
through `Tᵀ`. -/
private lemma isStabilizable_of_conj {G : Matrix ι κ ℝ} (hT : Tinv * T = 1) (hT' : T * Tinv = 1)
    (A : Matrix ι ι ℝ) (h : IsStabilizable (complexify A) (complexify G)) :
    IsStabilizable (complexify (T * A * Tinv)) (complexify (T * G)) := by
  intro μ v hμ hAv hGv
  have hTt : (complexify Tinv)ᵀ * (complexify T)ᵀ = 1 := by
    rw [← transpose_mul, ← complexify_mul, hT', complexify_one, transpose_one]
  have hTt' : (complexify T)ᵀ * (complexify Tinv)ᵀ = 1 := by
    rw [← transpose_mul, ← complexify_mul, hT, complexify_one, transpose_one]
  have hM : (complexify T)ᵀ * (complexify (T * A * Tinv))ᵀ
      = (complexify A)ᵀ * (complexify T)ᵀ := by
    rw [complexify_mul, complexify_mul, transpose_mul, transpose_mul, ← Matrix.mul_assoc, hTt',
      Matrix.one_mul]
  have hw := h μ ((complexify T)ᵀ *ᵥ v) hμ (by
    rw [mulVec_mulVec, ← hM, ← mulVec_mulVec, hAv, mulVec_smul]) (by
    rw [mulVec_mulVec, ← transpose_mul, ← complexify_mul]
    exact hGv)
  have h1 := congrArg ((complexify Tinv)ᵀ *ᵥ ·) hw
  simpa only [mulVec_mulVec, hTt, one_mulVec, mulVec_zero] using h1

omit [Fintype κ] in
/-- **Stabilizability is coordinate-free**: `(T A T⁺, T G)` is stabilizable
exactly when `(A, G)` is. -/
theorem isStabilizable_conj_iff {G : Matrix ι κ ℝ} (hT : Tinv * T = 1) (hT' : T * Tinv = 1)
    (A : Matrix ι ι ℝ) :
    IsStabilizable (complexify (T * A * Tinv)) (complexify (T * G))
      ↔ IsStabilizable (complexify A) (complexify G) := by
  refine ⟨fun h => ?_, isStabilizable_of_conj hT hT' A⟩
  have h' := isStabilizable_of_conj hT' hT _ h
  have hA : Tinv * (T * A * Tinv) * T = A := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Tinv T, hT, Matrix.one_mul, Matrix.mul_one]
  rwa [hA, ← Matrix.mul_assoc, hT, Matrix.one_mul] at h'

/-! ### Semisimple unit-circle uncontrollable modes -/

/-- **The uncontrollable unit-circle modes of `(A, G)` are semisimple**: no
uncontrollable Jordan chain of length two sits at an eigenvalue on the unit
circle. In Hautus form, over `ℂ`: if `|μ| = 1`, `Aᵀ w = μ w` and
`Aᵀ v = μ v + w` with `Gᵀ v = 0` and `Gᵀ w = 0` (so the chain is orthogonal to
the reachable subspace), then `w = 0`. -/
def UnitCircleUncontrollableSemisimple (A : Matrix ι ι ℝ) (G : Matrix ι κ ℝ) : Prop :=
  ∀ (μ : ℂ) (v w : ι → ℂ), ‖μ‖ = 1 → (complexify A)ᵀ *ᵥ w = μ • w →
    (complexify A)ᵀ *ᵥ v = μ • v + w → (complexify G)ᵀ *ᵥ v = 0 → (complexify G)ᵀ *ᵥ w = 0 →
      w = 0

/-- The identity with no input has every mode uncontrollable and on the unit
circle, and all of them semisimple. -/
example : UnitCircleUncontrollableSemisimple (1 : Matrix (Fin 1) (Fin 1) ℝ)
    (0 : Matrix (Fin 1) (Fin 1) ℝ) := by
  intro μ v w _ hw hv _ _
  simp only [complexify_one, transpose_one, one_mulVec] at hw hv
  by_cases hμ : μ = 1
  · subst hμ
    simpa using hv
  · have h : (1 - μ) • w = 0 := by rw [sub_smul, one_smul, ← hw, sub_self]
    exact (smul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (Ne.symm hμ))

omit [DecidableEq ι] [Fintype κ] in
variable {A : Matrix ι ι ℝ} {G : Matrix ι κ ℝ} in
/-- With no uncontrollable eigenvalue on the unit circle there is no chain to
consider: the modes are (vacuously) semisimple. -/
theorem NoUnitCircleUncontrollable.unitCircleUncontrollableSemisimple
    (h : NoUnitCircleUncontrollable A G) : UnitCircleUncontrollableSemisimple A G :=
  fun μ _ w hμ hw _ _ hGw => h μ w hμ hw hGw

omit [Fintype κ] in
/-- An uncontrollable unit-circle Jordan chain of `T A T⁺` gives one of `A`
through `Tᵀ`. -/
private lemma unitCircleUncontrollableSemisimple_of_conj {G : Matrix ι κ ℝ} (hT : Tinv * T = 1)
    (hT' : T * Tinv = 1) (A : Matrix ι ι ℝ) (h : UnitCircleUncontrollableSemisimple A G) :
    UnitCircleUncontrollableSemisimple (T * A * Tinv) (T * G) := by
  intro μ v w hμ hAw hAv hGv hGw
  have hTt : (complexify Tinv)ᵀ * (complexify T)ᵀ = 1 := by
    rw [← transpose_mul, ← complexify_mul, hT', complexify_one, transpose_one]
  have hTt' : (complexify T)ᵀ * (complexify Tinv)ᵀ = 1 := by
    rw [← transpose_mul, ← complexify_mul, hT, complexify_one, transpose_one]
  have hM : (complexify T)ᵀ * (complexify (T * A * Tinv))ᵀ
      = (complexify A)ᵀ * (complexify T)ᵀ := by
    rw [complexify_mul, complexify_mul, transpose_mul, transpose_mul, ← Matrix.mul_assoc, hTt',
      Matrix.one_mul]
  have hG : ∀ x : ι' → ℂ, (complexify (T * G))ᵀ *ᵥ x = (complexify G)ᵀ *ᵥ ((complexify T)ᵀ *ᵥ x) :=
    fun x => by rw [mulVec_mulVec, ← transpose_mul, ← complexify_mul]
  -- `(Tᵀ v, Tᵀ w)` is an uncontrollable unit-circle chain of `A`
  have hw := h μ ((complexify T)ᵀ *ᵥ v) ((complexify T)ᵀ *ᵥ w) hμ (by
    rw [mulVec_mulVec, ← hM, ← mulVec_mulVec, hAw, mulVec_smul]) (by
    rw [mulVec_mulVec, ← hM, ← mulVec_mulVec, hAv, mulVec_add, mulVec_smul])
    (by rw [← hG]; exact hGv) (by rw [← hG]; exact hGw)
  have h1 := congrArg ((complexify Tinv)ᵀ *ᵥ ·) hw
  simpa only [mulVec_mulVec, hTt, one_mulVec, mulVec_zero] using h1

omit [Fintype κ] in
/-- **Semisimplicity of the uncontrollable unit-circle modes is
coordinate-free.** -/
theorem unitCircleUncontrollableSemisimple_conj_iff {G : Matrix ι κ ℝ} (hT : Tinv * T = 1)
    (hT' : T * Tinv = 1) (A : Matrix ι ι ℝ) :
    UnitCircleUncontrollableSemisimple (T * A * Tinv) (T * G)
      ↔ UnitCircleUncontrollableSemisimple A G := by
  refine ⟨fun h => ?_, unitCircleUncontrollableSemisimple_of_conj hT hT' A⟩
  have h' := unitCircleUncontrollableSemisimple_of_conj hT' hT _ h
  have hA : Tinv * (T * A * Tinv) * T = A := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Tinv T, hT, Matrix.one_mul, Matrix.mul_one]
  rwa [hA, ← Matrix.mul_assoc, hT, Matrix.one_mul] at h'

/-! ### Stabilizability in subspace form -/

section SubspaceForm

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- The reachable subspace lies in every `A`-invariant subspace that contains
the range of `G`. -/
lemma reachableSubspace_le_of_invariant {A : Matrix ι ι ℝ} {G : Matrix ι κ ℝ}
    {V : Submodule ℝ (ι → ℝ)} (hA : ∀ x ∈ V, A *ᵥ x ∈ V) (hG : ∀ u, G *ᵥ u ∈ V) :
    reachableSubspace A G ≤ V := by
  have hpow : ∀ k : ℕ, ∀ y ∈ V, A ^ k *ᵥ y ∈ V := by
    intro k
    induction k with
    | zero => intro y hy; rwa [pow_zero, one_mulVec]
    | succ k ih => intro y hy; rw [pow_succ', ← mulVec_mulVec]; exact hA _ (ih y hy)
  rintro x ⟨us, rfl⟩
  rw [reachMap_apply]
  exact Submodule.sum_mem _ fun j _ => by rw [← mulVec_mulVec]; exact hpow _ _ (hG _)

/-- **Stabilizability leaves no unstable, uncontrollable direction**: if every
left eigenvector of `A` at an eigenvalue with `|λ| ≥ 1` is excited by `G`
(`IsStabilizable`, the Hautus form), then a vector orthogonal to
`reachable ⊔ stable` is zero.

A nonzero such vector would make the complex annihilator of the (`A`-invariant)
stabilizable subspace a nonzero `Aᵀ`-invariant subspace, and `Aᵀ` has an
eigenvector `w` there. It is not excited by `G`, since `G`'s columns are
reachable. At `|λ| ≥ 1` stabilizability forbids it; at `|λ| < 1`, the
antistable factor `p` of `χ_A` maps everything into the stable subspace, so
`0 = (p(A) x) ⬝ w = p(λ) (x ⬝ w)` for every `x` with `p(λ) ≠ 0`. -/
theorem eq_zero_of_mem_unstableUncontrollableSubspace {A : Matrix ι ι ℝ} {G : Matrix ι κ ℝ}
    (hstab : IsStabilizable (complexify A) (complexify G)) {v : ι → ℝ}
    (hv : v ∈ unstableUncontrollableSubspace A G) : v = 0 := by
  classical
  by_contra hv0
  -- the complex annihilator of the stabilizable subspace
  let U : Submodule ℂ (ι → ℂ) :=
    { carrier := {w | ∀ u ∈ stabilizableSubspace A G, complexifyVec u ⬝ᵥ w = 0}
      add_mem' := fun ha hb u hu => by rw [dotProduct_add, ha u hu, hb u hu, add_zero]
      zero_mem' := fun _ _ => dotProduct_zero _
      smul_mem' := fun c w hw u hu => by rw [dotProduct_smul, hw u hu, smul_zero] }
  have hinv : ∀ w ∈ U, (complexify A)ᵀ *ᵥ w ∈ U := fun w hw u hu => by
    rw [dotProduct_mulVec, vecMul_transpose, complexify_mulVec]
    exact hw _ (mulVec_mem_stabilizableSubspace hu)
  have hvU : complexifyVec v ∈ U := fun u hu => by
    have h : complexifyVec u ⬝ᵥ complexifyVec v = ((u ⬝ᵥ v : ℝ) : ℂ) := by
      simp [dotProduct, complexifyVec_apply]
    rw [h, hv u hu, Complex.ofReal_zero]
  have : Nontrivial U := ⟨⟨⟨_, hvU⟩, 0, fun h =>
    hv0 (complexifyVec_eq_zero_iff.mp (congrArg Subtype.val h))⟩⟩
  -- an eigenvector of `Aᵀ` in the annihilator
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (((complexify A)ᵀ.mulVecLin).restrict hinv)
  obtain ⟨w, hw⟩ := hμ.exists_hasEigenvector
  have hw0 : (w : ι → ℂ) ≠ 0 := fun h => hw.2 (Subtype.ext h)
  have hAw : (complexify A)ᵀ *ᵥ (w : ι → ℂ) = μ • (w : ι → ℂ) := by
    exact congrArg Subtype.val hw.apply_eq_smul
  -- it is not excited by `G`: the columns of `G` are reachable
  have hGw : (complexify G)ᵀ *ᵥ (w : ι → ℂ) = 0 := by
    funext j
    have h := w.2 _ (mulVec_mem_stabilizableSubspace_of_input (A := A) (G := G) (Pi.single j 1))
    rw [mulVec_single_one] at h
    simpa [mulVec, dotProduct, complexifyVec_apply] using h
  rcases le_or_gt 1 ‖μ‖ with hμ1 | hμ1
  · exact hw0 (hstab μ _ hμ1 hAw hGw)
  · -- the antistable factor `p` of `χ_A` maps into the stable subspace
    set p := realCharpolyFactor A fun ν => ¬ ‖ν‖ < 1
    have hrange : ∀ y, Polynomial.aeval A p *ᵥ y ∈ stabilizableSubspace A G := fun y => by
      refine Submodule.mem_sup_right ?_
      rw [stableSubspace_eq_spectralSubspace, mem_spectralSubspace, mulVec_mulVec, ← map_mul,
        realCharpolyFactor_mul_not A _ norm_lt_one_conj_iff, aeval_self_charpoly, zero_mulVec]
    -- `p(A)ᵀ w = p(μ) w`, and `p(μ) ≠ 0` because the roots of `p` lie off the open disc
    have hpw : (complexify (Polynomial.aeval A p))ᵀ *ᵥ (w : ι → ℂ)
        = (p.map Complex.ofRealHom).eval μ • (w : ι → ℂ) := by
      rw [complexify_aeval, aeval_transpose, aeval_mulVec_of_mulVec_eq_smul hAw]
    have hpμ : (p.map Complex.ofRealHom).eval μ ≠ 0 := fun h =>
      of_isRoot_map_realCharpolyFactor _ (not_conj_iff (fun ν : ℂ => ‖ν‖ < 1) norm_lt_one_conj_iff)
        h hμ1
    apply hw0
    funext j
    have h := w.2 _ (hrange (Pi.single j 1))
    rw [← complexify_mulVec, ← vecMul_transpose, ← dotProduct_mulVec, hpw, dotProduct_smul,
      smul_eq_mul, mul_eq_zero] at h
    have hej : complexifyVec (Pi.single j (1 : ℝ)) ⬝ᵥ (w : ι → ℂ) = (w : ι → ℂ) j := by
      simp [dotProduct, complexifyVec_apply, Pi.single_apply, apply_ite (Complex.ofReal)]
    rw [← hej]
    exact h.resolve_left hpμ

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {A₁ : Matrix α α ℝ} {A₁₂ : Matrix α β ℝ} {A₂ : Matrix β β ℝ} {G₁ : Matrix α κ ℝ}

/-- **The stabilizable subspace of the stabilizability form** is the first
block of coordinates: for `A = [[A₁, A₁₂], [0, A₂]]`, `G = [G₁; 0]` with
`(A₁, G₁)` stabilizable and every eigenvalue of `A₂` of modulus `≥ 1`,
`x ∈ reachable ⊔ stable` exactly when `x₂ = 0`. -/
theorem mem_stabilizableSubspace_fromBlocks_iff
    (hstab : IsStabilizable (complexify A₁) (complexify G₁))
    (hA₂ : ∀ μ ∈ spectrum ℂ (complexify A₂), 1 ≤ ‖μ‖) (x : α ⊕ β → ℝ) :
    x ∈ stabilizableSubspace (fromBlocks A₁ A₁₂ 0 A₂) (fromRows G₁ (0 : Matrix β κ ℝ))
      ↔ x ∘ Sum.inr = 0 := by
  set M := fromBlocks A₁ A₁₂ 0 A₂
  set G := fromRows G₁ (0 : Matrix β κ ℝ)
  -- the first block of coordinates, as a subspace
  set E₁ : Submodule ℝ (α ⊕ β → ℝ) := LinearMap.ker (LinearMap.funLeft ℝ ℝ Sum.inr)
  have hE₁ : ∀ y, y ∈ E₁ ↔ y ∘ Sum.inr = 0 := fun y => Iff.rfl
  -- `(x₁, 0) ↦ (A₁ x₁, 0)` and `u ↦ (G₁ u, 0)`: the lift of the first block
  have hlift_A : ∀ y : α → ℝ, M *ᵥ Sum.elim y 0 = Sum.elim (A₁ *ᵥ y) 0 := fun y => by
    funext i
    rcases i with i | i <;> simp [M, fromBlocks_mulVec]
  have hlift_G : ∀ u, G *ᵥ u = Sum.elim (G₁ *ᵥ u) 0 := fun u => by
    funext i
    rcases i with i | i <;> simp [G, fromRows_mulVec]
  constructor
  · -- `reachable ⊔ stable` lies in the first block
    intro hx
    have hle : stabilizableSubspace M G ≤ E₁ := by
      refine sup_le ?_ ?_
      · refine reachableSubspace_le_of_invariant (fun y hy => ?_) (fun u => ?_)
        · rw [hE₁] at hy ⊢
          rw [← Sum.elim_comp_inl_inr y, hy, hlift_A]
          rfl
        · rw [hE₁, hlift_G]
          rfl
      · intro y hy
        rw [stableSubspace_eq_spectralSubspace] at hy
        exact spectralSubspace_fromBlocks_inr_eq_zero norm_lt_one_conj_iff
          (fun μ hμ => not_lt.mpr (hA₂ μ hμ)) hy
    exact (hE₁ x).mp (hle hx)
  · -- the first block lies in `reachable ⊔ stable`: `(A₁, G₁)` is stabilizable
    intro hx
    have hx_eq : x = Sum.elim (x ∘ Sum.inl) 0 := by
      rw [← hx, Sum.elim_comp_inl_inr]
    have htop : stabilizableSubspace A₁ G₁ = ⊤ := by
      have hbot : dotOrthogonal (stabilizableSubspace A₁ G₁) = ⊥ :=
        (Submodule.eq_bot_iff _).mpr fun v hv =>
          eq_zero_of_mem_unstableUncontrollableSubspace hstab hv
      have h := (isCompl_dotOrthogonal (stabilizableSubspace A₁ G₁)).sup_eq_top
      rwa [hbot, sup_bot_eq] at h
    obtain ⟨r, hr, s, hs, hrs⟩ :=
      Submodule.mem_sup.mp (htop ▸ Submodule.mem_top : x ∘ Sum.inl ∈ stabilizableSubspace A₁ G₁)
    have hsplit : x = Sum.elim r 0 + Sum.elim s 0 := by
      rw [hx_eq, ← hrs]
      funext i
      rcases i with i | i <;> simp
    rw [hsplit]
    refine Submodule.add_mem_sup ?_ ?_
    · -- reachable states of `(A₁, G₁)` lift to reachable states
      set L : (α → ℝ) →ₗ[ℝ] (α ⊕ β → ℝ) :=
        { toFun := fun y => Sum.elim y 0
          map_add' := fun y z => by funext i; rcases i with i | i <;> simp
          map_smul' := fun c y => by funext i; rcases i with i | i <;> simp }
      have hreach : reachableSubspace A₁ G₁ ≤ (reachableSubspace M G).comap L := by
        refine reachableSubspace_le_of_invariant (fun y hy => ?_) (fun u => ?_)
        · rw [Submodule.mem_comap] at hy ⊢
          change Sum.elim (A₁ *ᵥ y) 0 ∈ _
          rw [← hlift_A]
          exact mulVec_mem_reachableSubspace hy
        · rw [Submodule.mem_comap]
          change Sum.elim (G₁ *ᵥ u) 0 ∈ _
          rw [← hlift_G]
          have h := pow_mul_mulVec_mem_reachableSubspace (A := M) (G := G) 0 u
          rwa [pow_zero, one_mulVec] at h
      exact hreach hr
    · -- stable states of `A₁` lift to stable states
      rw [stableSubspace_eq_spectralSubspace] at hs ⊢
      exact sumElim_zero_mem_spectralSubspace_fromBlocks norm_lt_one_conj_iff hs

/-- **The unstable, uncontrollable subspace of the stabilizability form** is
the second block of coordinates: for `A = [[A₁, A₁₂], [0, A₂]]`,
`G = [G₁; 0]` with `(A₁, G₁)` stabilizable and every eigenvalue of `A₂` of
modulus `≥ 1`, `v ∈ 𝒳_{u,uc}(A, G)` exactly when `v₁ = 0`. -/
theorem mem_unstableUncontrollableSubspace_fromBlocks_iff
    (hstab : IsStabilizable (complexify A₁) (complexify G₁))
    (hA₂ : ∀ μ ∈ spectrum ℂ (complexify A₂), 1 ≤ ‖μ‖) (v : α ⊕ β → ℝ) :
    v ∈ unstableUncontrollableSubspace (fromBlocks A₁ A₁₂ 0 A₂) (fromRows G₁ (0 : Matrix β κ ℝ))
      ↔ v ∘ Sum.inl = 0 := by
  -- `v` annihilates the first block of coordinates exactly when `v₁ = 0`
  change (∀ u ∈ stabilizableSubspace _ _, u ⬝ᵥ v = 0) ↔ _
  simp only [mem_stabilizableSubspace_fromBlocks_iff hstab hA₂]
  constructor
  · intro h
    funext i
    have hi := h (Sum.elim (Pi.single i 1) 0) (by funext j; simp)
    simpa [dotProduct, Fintype.sum_sum_type, Pi.single_apply] using hi
  · intro h u hu
    have hv : ∀ i, v (Sum.inl i) = 0 := fun i => congrFun h i
    have hu' : ∀ i, u (Sum.inr i) = 0 := fun i => congrFun hu i
    simp [dotProduct, Fintype.sum_sum_type, hv, hu']

end SubspaceForm

end LinearSystems
