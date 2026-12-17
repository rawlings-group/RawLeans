import RawLeans.LinearSystems.Stability.Schur
import RawLeans.LinearSystems.Detectability
import RawLeans.Matrix.Complexify
import RawLeans.Matrix.Recurrence

/-!
# Stabilizing feedback without the Riccati equation

If `(A, B)` is stabilizable, some feedback makes `A + BK` Schur. The
proof is the classical deadbeat construction, using only
Cayley–Hamilton and linear algebra.

* `Sⱼ` (`nullControllableSubspace`) is the subspace of states that can be steered to `0`
  in `j` steps: `S₀ = 0`, `S_{j+1} = {x : Ax ∈ Sⱼ + range B}`.
  Cayley–Hamilton puts `range B` inside `Sₙ`.
* On a basis adapted to the chain `S₀ ⊆ S₁ ⊆ ⋯`, a feedback `K` can be
  chosen with `(A + BK)S_{j+1} ⊆ Sⱼ`, so `(A + BK)ⁿ B = 0`.
* If `wᵀ(A + BK) = μwᵀ` with `|μ| ≥ 1`, then `μⁿ wᵀB = 0`, so `wᵀB = 0`
  and `wᵀA = μwᵀ`: stabilizability (in its eigenvector form) forces
  `w = 0`. Hence `A + BK` is Schur.

Output injection for a detectable pair follows by duality.
-/

namespace LinearSystems

section Deadbeat

open Module Polynomial

variable {K : Type*} [Field K]
  {V U : Type*} [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
  (A : V →ₗ[K] V) (B : U →ₗ[K] V)

/-- The states that can be steered to `0` in `j` steps:
`S₀ = 0`, `S_{j+1} = {x : Ax ∈ Sⱼ + range B}`. -/
def nullControllableSubspace : ℕ → Submodule K V
  | 0 => ⊥
  | j + 1 => (nullControllableSubspace j ⊔ LinearMap.range B).comap A

/-- No nonzero state is steered to `0` in zero steps: `S₀ = 0`. -/
lemma nullControllableSubspace_zero : nullControllableSubspace A B 0 = ⊥ := rfl

/-- The recursion `S_{j+1} = A⁻¹(Sⱼ + range B)`. -/
lemma nullControllableSubspace_succ (j : ℕ) :
    nullControllableSubspace A B (j + 1)
      = (nullControllableSubspace A B j ⊔ LinearMap.range B).comap A := rfl

/-- The null-controllable subspaces grow with the number of steps. -/
private lemma nullControllableSubspace_mono : Monotone (nullControllableSubspace A B) := by
  refine monotone_nat_of_le_succ fun j => ?_
  induction j with
  | zero => exact bot_le
  | succ j ih =>
    rw [nullControllableSubspace_succ A B (j + 1), nullControllableSubspace_succ A B j]
    exact Submodule.comap_mono (sup_le_sup_right ih _)

/-- A trajectory of `x(k+1) = A x(k) + B u(k)` that reaches `0` at step `j`
starts in `Sⱼ`: walking back from step `j`, `x(j - i) ∈ Sᵢ`. -/
private lemma mem_nullControllableSubspace_of_steer {x : ℕ → V} {u : ℕ → U}
    (hrec : ∀ k, x (k + 1) = A (x k) + B (u k)) {j : ℕ} (hj : x j = 0) :
    x 0 ∈ nullControllableSubspace A B j := by
  suffices hback : ∀ i ≤ j, x (j - i) ∈ nullControllableSubspace A B i by
    simpa using hback j le_rfl
  intro i
  induction i with
  | zero => intro _; simp [nullControllableSubspace_zero, hj]
  | succ i ih =>
    intro hi
    -- `A x(j-i-1) = x(j-i) − B u(j-i-1) ∈ Sᵢ + range B`
    have hstep : A (x (j - (i + 1))) = x (j - i) + B (-u (j - (i + 1))) := by
      rw [show j - i = j - (i + 1) + 1 by omega, hrec, map_neg]
      abel
    rw [nullControllableSubspace_succ, Submodule.mem_comap, hstep]
    exact Submodule.add_mem_sup (ih (by omega)) (LinearMap.mem_range_self B _)

/-- **Cayley–Hamilton**: every input direction can be steered to `0` in
`n = dim V` steps, i.e. `range B ⊆ Sₙ`. -/
private lemma range_le_nullControllableSubspace [FiniteDimensional K V] :
    LinearMap.range B ≤ nullControllableSubspace A B (finrank K V) := by
  rintro _ ⟨v, rfl⟩
  set n := finrank K V
  set c := A.charpoly
  -- Cayley–Hamilton, written out: `Aⁿ + Σ_{i<n} cᵢ Aⁱ = 0`
  have hCH : (A ^ n) + ∑ i ∈ Finset.range n, c.coeff i • A ^ i = 0 := by
    have h := LinearMap.aeval_self_charpoly A
    rw [(LinearMap.charpoly_monic A).as_sum,
      (LinearMap.charpoly_natDegree A : c.natDegree = n)] at h
    simpa [map_add, map_sum, map_pow, aeval_X, aeval_C, Algebra.smul_def] using h
  -- steer `B v` with the inputs `u k = c_{n-1-k} v`; after `n` steps the state is
  -- `Aⁿ B v + Σ_{i<n} cᵢ Aⁱ B v = 0` by variation of constants
  set u : ℕ → U := fun k => c.coeff (n - 1 - k) • v
  let x : ℕ → V := fun k => Nat.rec (motive := fun _ => V) (B v) (fun k xk => A xk + B (u k)) k
  have hrec : ∀ k, x (k + 1) = A (x k) + B (u k) := fun _ => rfl
  have hsum : ∑ k ∈ Finset.range n, (A ^ (n - 1 - k)) (B (u k))
      = ∑ i ∈ Finset.range n, (c.coeff i • A ^ i) (B v) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_smul, map_smul, LinearMap.smul_apply,
      show n - 1 - (n - 1 - i) = i by have := Finset.mem_range.mp hi; omega]
  have hx0 : x 0 = B v := rfl
  have hxn : x n = 0 := by
    rw [Module.End.rec_unroll A (u := fun k => B (u k)) hrec n, hx0, hsum,
      ← LinearMap.sum_apply, ← LinearMap.add_apply, hCH, LinearMap.zero_apply]
  exact mem_nullControllableSubspace_of_steer A B hrec hxn

/-- For every vector some input moves it one level down the chain, at
every level it belongs to. -/
private lemma exists_good_input (e : V) :
    ∃ u : U, ∀ j, e ∈ nullControllableSubspace A B (j + 1) →
      A e + B u ∈ nullControllableSubspace A B j := by
  classical
  by_cases hex : ∃ j, e ∈ nullControllableSubspace A B (j + 1)
  · set j₀ := Nat.find hex
    have hj₀ : e ∈ nullControllableSubspace A B (j₀ + 1) := Nat.find_spec hex
    rw [nullControllableSubspace_succ, Submodule.mem_comap, Submodule.mem_sup] at hj₀
    obtain ⟨s, hs, _, ⟨v, rfl⟩, hsv⟩ := hj₀
    refine ⟨-v, fun j hj => ?_⟩
    have hAe : A e + B (-v) = s := by rw [← hsv, map_neg]; abel
    rw [hAe]
    exact nullControllableSubspace_mono A B (Nat.find_min' hex hj) hs
  · exact ⟨0, fun j hj => absurd ⟨j, hj⟩ hex⟩

/-- An independent family whose span meets every level of the chain up to
`N` in a spanning set of that level. -/
private lemma exists_adapted_indep (N : ℕ) :
    ∃ I : Set V, I ⊆ nullControllableSubspace A B N ∧ LinearIndepOn K id I ∧
      ∀ j ≤ N, (nullControllableSubspace A B j : Set V)
        ⊆ Submodule.span K (I ∩ nullControllableSubspace A B j) := by
  induction N with
  | zero =>
    refine ⟨∅, by simp, linearIndepOn_empty K id, fun j hj => ?_⟩
    obtain rfl : j = 0 := Nat.le_zero.mp hj
    intro x hx
    rw [SetLike.mem_coe, nullControllableSubspace_zero, Submodule.mem_bot] at hx
    subst hx
    exact Submodule.zero_mem _
  | succ N ih =>
    obtain ⟨I, hIsub, hIind, hIspan⟩ := ih
    obtain ⟨J, hJsub, hIJ, hJspan, hJind⟩ := exists_linearIndepOn_extension hIind
      (hIsub.trans (nullControllableSubspace_mono A B (Nat.le_succ N)))
    refine ⟨J, hJsub, hJind, fun j hj => ?_⟩
    rcases Nat.lt_or_eq_of_le hj with hlt | rfl
    · refine (hIspan j (Nat.lt_succ_iff.mp hlt)).trans (Submodule.span_mono ?_)
      exact Set.inter_subset_inter_left _ hIJ
    · simp only [Set.image_id] at hJspan
      rwa [Set.inter_eq_left.mpr hJsub]

/-- **Deadbeat feedback**: some `K` makes `(A + BK)ⁿ B = 0`, `n = dim V`. -/
theorem exists_deadbeat [FiniteDimensional K V] :
    ∃ F : V →ₗ[K] U, ((A + B ∘ₗ F) ^ finrank K V) ∘ₗ B = 0 := by
  classical
  set n := finrank K V
  obtain ⟨I, -, hIind, hIspan⟩ := exists_adapted_indep A B n
  let b := Module.Basis.extend hIind
  let good : V → U := fun e => (exists_good_input A B e).choose
  have hgood : ∀ e j, e ∈ nullControllableSubspace A B (j + 1) →
      A e + B (good e) ∈ nullControllableSubspace A B j :=
    fun e => (exists_good_input A B e).choose_spec
  let F : V →ₗ[K] U := b.constr K fun e => good e
  have hF : ∀ e ∈ hIind.extend (Set.subset_univ I), F e = good e := by
    intro e he
    have h := b.constr_basis K (fun e => good e) ⟨e, he⟩
    rwa [show b ⟨e, he⟩ = e from Module.Basis.extend_apply_self hIind ⟨e, he⟩] at h
  set T := A + B ∘ₗ F
  -- one step down the chain, for every level below `n`
  have hstep : ∀ j, j + 1 ≤ n → ∀ x ∈ nullControllableSubspace A B (j + 1),
      T x ∈ nullControllableSubspace A B j := by
    intro j hj x hx
    have hspan := hIspan (j + 1) hj hx
    clear hx
    induction hspan using Submodule.span_induction with
    | mem e he =>
      have he' := Set.inter_subset_inter_left _ (hIind.subset_extend (Set.subset_univ I)) he
      change A e + B (F e) ∈ nullControllableSubspace A B j
      rw [hF e he'.1]
      exact hgood e j he'.2
    | zero => simp [T]
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx
  -- `Tʲ` kills `Sⱼ`
  have hkill : ∀ j, j ≤ n → ∀ x ∈ nullControllableSubspace A B j, (T ^ j) x = 0 := by
    intro j
    induction j with
    | zero =>
      intro _ x hx
      rw [nullControllableSubspace_zero, Submodule.mem_bot] at hx
      simp [hx]
    | succ j ih =>
      intro hj x hx
      rw [pow_succ, Module.End.mul_apply]
      exact ih (Nat.le_of_succ_le hj) (T x) (hstep j hj x hx)
  refine ⟨F, LinearMap.ext fun v => ?_⟩
  rw [LinearMap.comp_apply, LinearMap.zero_apply]
  exact hkill n le_rfl (B v) (range_le_nullControllableSubspace A B (LinearMap.mem_range_self B v))

end Deadbeat

section Matrices

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

open Matrix

/-- **Deadbeat feedback, in matrices**: some `K` makes `(A + BK)ⁿ B = 0`. -/
theorem exists_deadbeat_gain {𝕜 : Type*} [Field 𝕜] (A : Matrix ι ι 𝕜) (B : Matrix ι κ 𝕜) :
    ∃ K : Matrix κ ι 𝕜, (A + B * K) ^ Fintype.card ι * B = 0 := by
  classical
  obtain ⟨K, hK⟩ := LinearSystems.exists_deadbeat (Matrix.toLin' A) (Matrix.toLin' B)
  refine ⟨LinearMap.toMatrix' K, Matrix.toLin'.injective ?_⟩
  rw [Module.finrank_fintype_fun_eq_card] at hK
  rw [Matrix.toLin'_mul, Matrix.toLin'_pow, map_add, Matrix.toLin'_mul,
    Matrix.toLin'_toMatrix', map_zero]
  exact hK

/-- **A stabilizing feedback exists** (the classical fact, without the
Riccati equation): if `(A, B)` is stabilizable, some `K` makes `A + BK`
Schur.  The deadbeat gain of `exists_deadbeat_gain` does it: a left
eigenvector `w` of `A + BK` at `|μ| ≥ 1` has `μⁿ wᵀB = wᵀ(A + BK)ⁿB = 0`,
so `wᵀB = 0` and `wᵀA = μwᵀ`, which stabilizability forbids. -/
theorem exists_isSchurStable_add_mul (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (hstab : IsStabilizable (complexify A) (complexify B)) :
    ∃ K : Matrix κ ι ℝ, IsSchurStable (A + B * K) := by
  classical
  obtain ⟨K, hK⟩ := exists_deadbeat_gain A B
  refine ⟨K, ?_⟩
  set T := A + B * K with hT
  set n := Fintype.card ι
  -- it suffices that `Tᵀ` is Schur: its eigenvectors are `T`'s left eigenvectors
  suffices hTt : IsSchurStable Tᵀ by simpa using hTt.transpose
  intro μ hμ
  by_contra hge
  rw [not_lt] at hge
  -- a right eigenvector of `Tᵀ` (over ℂ) at `μ`
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hμ
  obtain ⟨w, hw⟩ := hμ.exists_hasEigenvector
  have hTw : (complexify T)ᵀ *ᵥ w = μ • w := by
    rw [← Matrix.toLin'_apply, ← Module.End.mem_eigenspace_iff, ← complexify_transpose]
    exact hw.1
  -- `(Tᵀ)ᵏ w = μᵏ w`
  have hpow : ∀ k : ℕ, ((complexify T)ᵀ ^ k) *ᵥ w = μ ^ k • w :=
    Matrix.pow_mulVec_eq_pow_smul_of_mulVec_eq_smul hTw
  -- `Bᵀ (Tᵀ)ⁿ = ((Tⁿ) B)ᵀ = 0`
  have hBT : (complexify B)ᵀ * ((complexify T)ᵀ ^ n) = 0 := by
    rw [← Matrix.transpose_pow, ← Matrix.transpose_mul, ← complexify_pow,
      ← complexify_mul, hK, complexify_zero, Matrix.transpose_zero]
  -- hence `wᵀB = 0`
  have hμ0 : μ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hge; exact absurd hge (by norm_num)
  have hBw : (complexify B)ᵀ *ᵥ w = 0 := by
    have h := congrArg (· *ᵥ w) hBT
    simp only [Matrix.zero_mulVec] at h
    rw [← Matrix.mulVec_mulVec, hpow, Matrix.mulVec_smul] at h
    exact (smul_eq_zero.mp h).resolve_left (pow_ne_zero n hμ0)
  -- and `wᵀA = μ wᵀ`
  have hAw : (complexify A)ᵀ *ᵥ w = μ • w := by
    have hsplit : (complexify T)ᵀ = (complexify A)ᵀ + (complexify K)ᵀ * (complexify B)ᵀ := by
      rw [hT, complexify_add, complexify_mul, Matrix.transpose_add, Matrix.transpose_mul]
    rw [hsplit, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hBw, Matrix.mulVec_zero,
      add_zero] at hTw
    exact hTw
  exact hw.2 (hstab μ w hge hAw hBw)

/-- **A stabilizing output injection exists** (the dual statement): if
`(A, C)` is detectable, some `L` makes `A − LC` Schur.  From
`exists_isSchurStable_add_mul` applied to `(Aᵀ, Cᵀ)`. -/
theorem exists_isSchurStable_sub_mul (A : Matrix ι ι ℝ) (C : Matrix κ ι ℝ)
    (hdet : IsDetectable (complexify A) (complexify C)) :
    ∃ L : Matrix ι κ ℝ, IsSchurStable (A - L * C) := by
  classical
  have hstab : IsStabilizable (complexify Aᵀ) (complexify Cᵀ) := by
    rw [IsStabilizable, complexify_transpose, complexify_transpose,
      Matrix.transpose_transpose, Matrix.transpose_transpose]
    exact hdet
  obtain ⟨K, hK⟩ := exists_isSchurStable_add_mul Aᵀ Cᵀ hstab
  refine ⟨-Kᵀ, ?_⟩
  have hdual : A - -Kᵀ * C = (Aᵀ + Cᵀ * K)ᵀ := by
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_transpose, Matrix.neg_mul, sub_neg_eq_add]
  rw [hdual]
  exact hK.transpose

end Matrices

end LinearSystems
