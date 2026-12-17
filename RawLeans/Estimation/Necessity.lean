import RawLeans.Estimation.Stability
import RawLeans.Estimation.StaircaseLQ
import RawLeans.LinearSystems.Gramian
import RawLeans.LinearSystems.Stability.IOSS
/-!
# Necessary conditions for stability of the optimal estimator

Two necessity arguments on a `GeneralSystem`:

* `isDetectable_of_isGAS`: if the optimal estimator is GAS then `(A, C)` is
  detectable. Along an unobservable direction the optimum is the free
  rollout of the prior mismatch, which cannot decay at an unstable
  unobservable eigenvalue.
* `priorKerDisjointUUC_of_isGAS`: if `(A, C)` is detectable and the
  optimal estimator is GAS then the
  kernel of `Σ₀` meets the unstable, uncontrollable subspace only at
  zero. A nonzero vector in the intersection pins the antistable
  coordinates of every optimizer; the IOSS Lyapunov summation along the
  optimal trajectories, dominated by the optimal cost, then grows
  linearly against the Gramian of the antistable block, contradicting
  the sublinear GAS bound.

`priorKerDisjointUUC_of_isGAS_of_gramian_growth` is the second argument
with the Gramian growth of the antistable block taken as a hypothesis.
-/

namespace Estimation

open Matrix LinearSystems Filter

open scoped Matrix.Norms.Operator

namespace GeneralSystem

variable {n m p : ℕ} (S : GeneralSystem n m p)

/-! ### Detectability is necessary -/

/-- Along an unobservable real direction, the optimal solution is the
free rollout of the prior mismatch. -/
theorem optTerm_eq_pow_of_unobservable (a : Fin n → ℝ)
    (hCa : ∀ k, S.C *ᵥ (S.A ^ k *ᵥ a) = 0) (T : ℕ) :
    S.optTerm a T = S.A ^ T *ᵥ a := by
  classical
  -- stage: the free trajectory from `a` with zero noise achieves zero cost
  have hfeas := S.feasible_self a
  have hcost0 : S.cost a a (fun _ => 0) T = 0 := by
    unfold cost priorPenalty
    rw [sub_self]
    have hcost : S.errLQ.cost a (fun _ => 0) T = 0 := by
      unfold LQSystem.cost
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [S.errLQ.traj_eq_pow_of_zero_inputs a (fun _ => 0) (fun _ _ => rfl)
        k (Finset.mem_range.mp hk).le, errLQ_A_eq]
      rw [S.quadForm_errLQ_Qs, hCa k]
      simp [quadForm]
    rw [hcost]
    simp [quadForm]
  -- stage: hence the optimal value is zero, and prior + running cost both vanish
  have hval0 : S.value a T = 0 :=
    le_antisymm
      (le_trans (S.value_le_cost hfeas _ T) (le_of_eq hcost0))
      (S.value_nonneg a T)
  have hattain : S.priorPenalty a (S.optInit a T)
      + (1 / 2) * S.errLQ.cost (S.optInit a T) (S.optNoise a T) T = 0 := by
    have hcost_opt := S.cost_optInit_optNoise a T
    unfold cost at hcost_opt
    rw [hval0] at hcost_opt
    exact hcost_opt
  have hprior_nn := S.priorPenalty_nonneg a (S.optInit a T)
  have hcost_nn : (0:ℝ)
      ≤ S.errLQ.cost (S.optInit a T) (S.optNoise a T) T :=
    Finset.sum_nonneg fun k _ => S.errLQ.stage_nonneg _ _
  have hprior0 : S.priorPenalty a (S.optInit a T) = 0 := by linarith
  have hrun0 : S.errLQ.cost (S.optInit a T) (S.optNoise a T) T = 0 := by
    linarith
  -- stage: prior penalty vanishes ⇒ optimal initial state equals `a`
  have hopt : S.optInit a T = a := by
    obtain ⟨z, hz⟩ := (S.feasible_iff_range a _).mp
      (S.optInit_feasible a T)
    have hpinv_zero : quadForm (symmPinv S.hSig0.1) (S.optInit a T - a) = 0 := by
      unfold priorPenalty at hprior0
      linarith
    rw [hz, quadForm_symmPinv_image S.hSig0.1] at hpinv_zero
    have hSig0_zero := (S.hSig0.dotProduct_mulVec_zero_iff z).mp hpinv_zero
    rw [← hz] at hSig0_zero
    simpa using (show S.optInit a T = a + 0 by rw [← hSig0_zero]; abel)
  -- stage: running cost vanishes ⇒ each optimal noise value is zero (via `Ru` PD)
  have hctrl0 : ∀ k < T, S.optNoise a T k = 0 := by
    intro k hk
    have hstage_nn : ∀ j ∈ Finset.range T, (0:ℝ)
        ≤ quadForm S.errLQ.Qs (S.errLQ.traj (S.optInit a T)
            (S.optNoise a T) j)
          + quadForm S.errLQ.Ru (S.optNoise a T j) :=
      fun j _ => S.errLQ.stage_nonneg _ _
    have hstage_zero := (Finset.sum_eq_zero_iff_of_nonneg hstage_nn).mp hrun0 k
      (Finset.mem_range.mpr hk)
    have hQs_nn := S.errLQ.hQs.quadForm_nonneg (S.errLQ.traj (S.optInit a T)
      (S.optNoise a T) k)
    have hRu_zero : quadForm S.errLQ.Ru (S.optNoise a T k) = 0 := by
      have hRu_nn := S.errLQ.hRu.posSemidef.quadForm_nonneg
        (S.optNoise a T k)
      linarith
    by_contra hne
    exact absurd hRu_zero (ne_of_gt (S.errLQ.hRu.quadForm_pos hne))
  -- stage: zero noise on the window pushes the trajectory back to `Aᵀ a`
  unfold optTerm
  rw [S.errLQ.traj_eq_pow_of_zero_inputs _ _ hctrl0 T le_rfl, errLQ_A_eq, hopt]

/-- **Detectability of `(A, C)` is necessary for GAS.** -/
theorem isDetectable_of_isGAS (hgas : S.IsGAS) : S.IsDetectable := by
  classical
  by_contra hnc1
  -- stage: failure of detectability exposes an antistable, unobservable
  -- complex mode `(μ, v)`
  have hnc1' : ¬ ∀ (μ : ℂ) (v : Fin n → ℂ), 1 ≤ ‖μ‖ →
      complexify S.A *ᵥ v = μ • v → complexify S.C *ᵥ v = 0 → v = 0 := hnc1
  push Not at hnc1'
  obtain ⟨μ, v, hμ, hveig, hvC, hvne⟩ := hnc1'
  rw [S.isGAS_iff_isGASsigma, S.isGASsigma_iff_isGASsup] at hgas
  obtain ⟨σ, hσ0, hσb⟩ := hgas
  -- stage: split `v = vr + i·vi` into real and imaginary parts
  set vr : Fin n → ℝ := fun i => (v i).re
  set vi : Fin n → ℝ := fun i => (v i).im
  have heig : ∀ k, (complexify S.A) ^ k *ᵥ v = μ ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
        hveig, smul_smul, ← pow_succ]
  have hre : ∀ k j, (((complexify S.A) ^ k *ᵥ v) j).re
      = (S.A ^ k *ᵥ vr) j := by
    intro k j
    rw [← complexify_pow]
    exact complexify_mulVec_re _ v j
  have him : ∀ k j, (((complexify S.A) ^ k *ᵥ v) j).im
      = (S.A ^ k *ᵥ vi) j := by
    intro k j
    rw [← complexify_pow]
    exact complexify_mulVec_im _ v j
  -- stage: both real parts `vr, vi` are unobservable (kernel of `C Aᵏ`)
  have hkerC : ∀ k, complexify S.C
      *ᵥ ((complexify S.A) ^ k *ᵥ v) = 0 := by
    intro k
    rw [heig k, Matrix.mulVec_smul, hvC, smul_zero]
  have hCr : ∀ k, S.C *ᵥ (S.A ^ k *ᵥ vr) = 0 := by
    intro k
    funext i
    have hre_zero : ((complexify S.C
        *ᵥ ((complexify S.A) ^ k *ᵥ v)) i).re = 0 := by
      rw [hkerC k]
      rfl
    rw [complexify_mulVec_re] at hre_zero
    have hcoord_vr : (fun j => (((complexify S.A) ^ k *ᵥ v) j).re)
        = S.A ^ k *ᵥ vr := funext fun j => hre k j
    rw [hcoord_vr] at hre_zero
    exact hre_zero
  have hCi : ∀ k, S.C *ᵥ (S.A ^ k *ᵥ vi) = 0 := by
    intro k
    funext i
    have him_zero : ((complexify S.C
        *ᵥ ((complexify S.A) ^ k *ᵥ v)) i).im = 0 := by
      rw [hkerC k]
      rfl
    rw [complexify_mulVec_im] at him_zero
    have hcoord_vi : (fun j => (((complexify S.A) ^ k *ᵥ v) j).im)
        = S.A ^ k *ᵥ vi := funext fun j => him k j
    rw [hcoord_vi] at him_zero
    exact him_zero
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hvne (funext hall)
  have hjpos : 0 < ‖v j‖ := norm_pos_iff.mpr hj
  -- stage: at coordinate `j`, `|μᵀ v_j| ≥ |v_j|` bounds `|Aᵀ vr|, |Aᵀ vi|` from above
  have hgrow : ∀ T, ‖v j‖ ≤ σ T * (‖vr‖ + ‖vi‖) := by
    intro T
    have hnorm_smul : ‖μ ^ T • v j‖ = ‖μ‖ ^ T * ‖v j‖ := by
      rw [norm_smul, norm_pow]
    have hlower : ‖v j‖ ≤ ‖μ ^ T • v j‖ := by
      rw [hnorm_smul]
      have hpow_ge_one : (1:ℝ) ≤ ‖μ‖ ^ T := one_le_pow₀ hμ
      nlinarith
    have hsmul_eq : μ ^ T • v j = ((complexify S.A) ^ T *ᵥ v) j := by
      rw [heig T]
      rfl
    -- coordinate bound: `|z| ≤ |Re z| + |Im z|`
    have hcoord_bound : ‖μ ^ T • v j‖
        ≤ |(S.A ^ T *ᵥ vr) j| + |(S.A ^ T *ᵥ vi) j| := by
      rw [hsmul_eq]
      have := Complex.norm_le_abs_re_add_abs_im
        (((complexify S.A) ^ T *ᵥ v) j)
      rw [hre T j, him T j] at this
      exact this
    have hvr_coord : |(S.A ^ T *ᵥ vr) j| ≤ ‖S.A ^ T *ᵥ vr‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_le_pi_norm _ j
    have hvi_coord : |(S.A ^ T *ᵥ vi) j| ≤ ‖S.A ^ T *ᵥ vi‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_le_pi_norm _ j
    -- unobservable ⇒ `optTerm = Aᵀ v_{r/i}`, so the GAS bound applies
    have hgas_vr : ‖S.A ^ T *ᵥ vr‖ ≤ σ T * ‖vr‖ := by
      have hbnd := hσb T vr
      rwa [S.optTerm_eq_pow_of_unobservable vr hCr T] at hbnd
    have hgas_vi : ‖S.A ^ T *ᵥ vi‖ ≤ σ T * ‖vi‖ := by
      have hbnd := hσb T vi
      rwa [S.optTerm_eq_pow_of_unobservable vi hCi T] at hbnd
    calc ‖v j‖ ≤ ‖μ ^ T • v j‖ := hlower
    _ ≤ |(S.A ^ T *ᵥ vr) j| + |(S.A ^ T *ᵥ vi) j| := hcoord_bound
    _ ≤ σ T * ‖vr‖ + σ T * ‖vi‖ := by linarith
    _ = σ T * (‖vr‖ + ‖vi‖) := by ring
  -- stage: `σ T → 0` collapses the bound below `|v_j|`, contradiction
  have hlim : Tendsto (fun T => σ T * (‖vr‖ + ‖vi‖)) atTop (nhds 0) := by
    have h := hσ0.mul_const (‖vr‖ + ‖vi‖)
    simpa using h
  have hev := hlim.eventually_lt_const hjpos
  obtain ⟨T, hT⟩ := hev.exists
  exact absurd (hgrow T) (not_le.mpr hT)

/-! ### The measured-energy cap -/

/-- The value is capped by the cumulative measured energy of the
terminal errors. -/
theorem value_le_sum_optTerm (a : Fin n → ℝ) : ∀ T : ℕ,
    S.value a T
      ≤ ∑ k ∈ Finset.range T, (1 / 2) * quadForm S.errLQ.Qs (S.optTerm a k)
  | 0 => by
    have value_zero : S.value a 0 = 0 := by
      refine le_antisymm ?_ (S.value_nonneg a 0)
      refine le_trans (S.value_le_cost (S.feasible_self a)
        (fun _ => 0) 0) ?_
      unfold cost priorPenalty
      rw [sub_self, LQSystem.cost_zero]
      simp [quadForm]
    rw [value_zero]
    simp
  | T + 1 => by
    have value_succ_le :
        S.value a (T + 1) ≤ S.value a T + (1 / 2) * quadForm S.errLQ.Qs (S.optTerm a T) := by
      classical
      -- stage: use the length-(T+1) plan that continues the T-optimum with zero noise
      set e₀ := S.optInit a T with he₀
      set u : ℕ → Fin m → ℝ := S.optNoise a T with hu
      set u' : ℕ → Fin m → ℝ := fun j => if j < T then u j else 0 with hu'
      have hval_le := S.value_le_cost (S.optInit_feasible a T) u' (T + 1)
      rw [← he₀] at hval_le
      -- stage: split the length-(T+1) LQ cost into its length-T prefix and the terminal stage
      have hcost_split : S.errLQ.cost e₀ u' (T + 1)
          = S.errLQ.cost e₀ u' T
            + (quadForm S.errLQ.Qs (S.errLQ.traj e₀ u' T)
              + quadForm S.errLQ.Ru (u' T)) := by
        unfold LQSystem.cost
        rw [Finset.sum_range_succ]
      have hagree : ∀ j < T, u' j = u j := by
        intro j hj
        rw [hu']
        simp [hj]
      -- on the length-T prefix, `u'` agrees with the optimum
      have hcost_prefix : S.errLQ.cost e₀ u' T = S.errLQ.cost e₀ u T := by
        unfold LQSystem.cost
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [S.errLQ.traj_congr e₀ fun j hj =>
            hagree j (lt_of_lt_of_le hj (Finset.mem_range.mp hk).le),
          hagree k (Finset.mem_range.mp hk)]
      have hu'T_zero : u' T = 0 := by
        rw [hu']
        simp
      have hterminal : S.errLQ.traj e₀ u' T = S.optTerm a T := by
        rw [S.errLQ.traj_congr e₀ fun j hj => hagree j hj]
        rfl
      -- optimality: prior + prefix cost is exactly `value a T`
      have hopt_split : S.priorPenalty a e₀ + (1 / 2) * S.errLQ.cost e₀ u T = S.value a T := by
        have hcost_opt := S.cost_optInit_optNoise a T
        unfold cost at hcost_opt
        exact hcost_opt
      -- stage: adding the terminal quadratic form gives the claimed increment
      have hcost_succ : S.cost a e₀ u' (T + 1)
          = S.value a T + (1 / 2) * quadForm S.errLQ.Qs (S.optTerm a T) := by
        unfold cost
        rw [hcost_split, hcost_prefix, hu'T_zero, hterminal]
        have hRu_zero : quadForm S.errLQ.Ru (0 : Fin m → ℝ) = 0 := by
          simp [quadForm]
        rw [hRu_zero]
        linarith
      linarith [hcost_succ ▸ hval_le]
    rw [Finset.sum_range_succ]
    have hIH := value_le_sum_optTerm a T
    linarith

/-! ### The prior condition is necessary -/

/-- Detectability and the failure of `PriorKerDisjointUUC` force `C ≠ 0`.
The failure makes the antistable block `A₂` nonempty; `C = 0` would leave
every mode of it unobservable, contradicting detectability. -/
theorem C_ne_zero_of_isDetectable_of_not_priorKerDisjointUUC (hC1 : S.IsDetectable)
    (hnc2 : ¬ S.PriorKerDisjointUUC) : S.C ≠ 0 := by
  classical
  intro hC0
  -- stage: the failure hands over ξ ≠ 0 in ker Σ₀ ∩ uuc, hence a nonempty
  -- antistable block
  have hnc2' : ¬ ∀ v : Fin n → ℝ, S.Sig0 *ᵥ v = 0 →
      v ∈ S.unstableUncontrollableSubspace → v = 0 := hnc2
  push Not at hnc2'
  obtain ⟨ξ, _hξker, hξuuc, hξne⟩ := hnc2'
  have hne2 : Nonempty (Fin S.uucDim) := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have hξstab : ξ ∈ S.stabilizableSubspace :=
      (S.mem_stabilizableSubspace_iff_inr ξ).mpr fun i => (hemp.false i).elim
    have hξ_self := hξuuc ξ hξstab
    exact hξne (dotProduct_self_eq_zero.mp hξ_self)
  have := hne2
  have : Nontrivial (Matrix (Fin S.uucDim) (Fin S.uucDim) ℂ) := by
    refine ⟨0, 1, fun h => ?_⟩
    obtain ⟨i⟩ := hne2
    have := congrFun (congrFun h i) i
    simp at this
  -- stage: pick an antistable eigenvalue μ of A₂
  obtain ⟨μ, hμroot⟩ := IsAlgClosed.exists_root
    (complexify S.stairA.toBlocks₂₂).charpoly (by
      rw [Matrix.charpoly_degree_eq_dim]
      exact_mod_cast (Fintype.card_pos (α := Fin S.uucDim)).ne')
  have hμspec : μ ∈ spectrum ℂ (complexify S.stairA.toBlocks₂₂) :=
    Matrix.mem_spectrum_of_isRoot_charpoly hμroot
  have hμ1 : 1 ≤ ‖μ‖ := S.stairA₂_antistable μ hμspec
  -- stage: an eigenvector `u` of A₂ᵀ, lifted through the staircase to an eigenvector of Aᵀ
  have hμT : μ ∈ spectrum ℂ (complexify S.stairA.toBlocks₂₂)ᵀ := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_transpose]
    exact hμroot
  have hμT' : μ ∈ spectrum ℂ (Matrix.toLin' (complexify S.stairA.toBlocks₂₂)ᵀ) := by
    rw [Matrix.spectrum_toLin']
    exact hμT
  obtain ⟨u, hu⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hμT').exists_hasEigenvector
  have hAu : (complexify S.stairA.toBlocks₂₂)ᵀ *ᵥ u = μ • u := by
    have h := hu.apply_eq_smul
    rwa [Matrix.toLin'_apply] at h
  have hune : u ≠ 0 := hu.2
  set z : (Fin S.stabDim ⊕ Fin S.uucDim) → ℂ := Sum.elim 0 u with hz
  -- the (2,1) block of `stairA` vanishes, so `stairAᵀ` sends `(0, u)` to `μ · (0, u)`
  have hstair21_zero : ∀ (i : Fin S.uucDim) (j : Fin S.stabDim),
      S.stairA (Sum.inr i) (Sum.inl j) = 0 :=
    fun i j => S.stairA_inr_inl i j
  have hSz : (complexify S.stairA)ᵀ *ᵥ z = μ • z := by
    funext i
    cases i with
    | inl i =>
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hz,
        Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, Pi.zero_apply,
        smul_zero, complexify_apply, mul_zero, Finset.sum_const_zero, add_zero,
        hstair21_zero, Complex.ofReal_zero, zero_mul]
    | inr i =>
      have h := congrFun hAu i
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.toBlocks₂₂,
        Matrix.of_apply, complexify_apply, Pi.smul_apply] at h
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hz,
        Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, Pi.zero_apply,
        complexify_apply, mul_zero, Finset.sum_const_zero, zero_add]
      exact h
  set x : Fin n → ℂ := (complexify S.stairW)ᵀ *ᵥ z with hx
  have hAx : (complexify S.A)ᵀ *ᵥ x = μ • x := by
    rw [hx, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, ← S.stairA_c_comm,
      Matrix.transpose_mul, ← Matrix.mulVec_mulVec, hSz, Matrix.mulVec_smul]
  have hxne : x ≠ 0 := by
    intro hx_zero
    have hWx_zero : complexify S.stairW *ᵥ x = 0 := by
      rw [hx_zero, Matrix.mulVec_zero]
    rw [hx, Matrix.mulVec_mulVec, ← complexify_transpose, ← complexify_mul,
      S.stairW_mul_transpose, complexify_one, Matrix.one_mulVec] at hWx_zero
    exact hune (funext fun i => by
      have := congrFun hWx_zero (Sum.inr i)
      simpa [hz] using this)
  -- stage: μ ∈ spec(Aᵀ) = spec(A); take an eigenvector `v` of A itself
  have hμA : μ ∈ spectrum ℂ (complexify S.A) := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, ← Matrix.charpoly_transpose,
      ← Matrix.mem_spectrum_iff_isRoot_charpoly]
    exact mem_spectrum_of_mulVec_eq_smul hxne hAx
  have hμA' : μ ∈ spectrum ℂ (Matrix.toLin' (complexify S.A)) := by
    rw [Matrix.spectrum_toLin']
    exact hμA
  obtain ⟨v, hv⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hμA').exists_hasEigenvector
  have hAv : complexify S.A *ᵥ v = μ • v := by
    have h := hv.apply_eq_smul
    rwa [Matrix.toLin'_apply] at h
  -- stage: `C = 0` would make the mode unobservable, which detectability forbids
  have hCv : complexify S.C *ᵥ v = 0 := by
    rw [hC0, complexify_zero, Matrix.zero_mulVec]
  exact hv.2 (hC1 μ v hμ1 hAv hCv)

/-- **The bound on the IOSS right side.** Given the constants
`P` (IOSS Lyapunov), `c₁`, `c₂` (IOSS coefficients), `αQ`, `αR` (input/output
cost lower spectral bounds), `cr` (prior upper spectral bound), `lP` (`P` upper
spectral bound), and their aggregate `cV = max(2·lP·cr, c₁/αQ, c₂/αR)`, the
initial / input / measured-output energies along the optimum are dominated by
`2·lP·‖ξ‖² + 2·cV·S.value ξ T`: each of the three ratios is bounded by `cV`, and
the `cV`-scaled envelope reassembles as `2·cV · value` through the value split.
-/
private lemma rhs_bound (ξ : Fin n → ℝ)
    {P : Matrix (Fin n) (Fin n) ℝ}
    {c₁ c₂ αQ αR cr lP cV : ℝ}
    (hlP : 0 ≤ lP) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hαQ : 0 < αQ) (hαR : 0 < αR)
    (hbP : ∀ x, quadForm P x ≤ lP * (x ⬝ᵥ x))
    (hbQ : ∀ w, αQ * (w ⬝ᵥ w) ≤ quadForm S.Qi w)
    (hbR : ∀ w, αR * (w ⬝ᵥ w) ≤ quadForm S.Ri w)
    (hbr : ∀ z, (S.Sig0 *ᵥ z) ⬝ᵥ (S.Sig0 *ᵥ z) ≤ cr * quadForm S.Sig0 z)
    (hcV : cV = max (2 * lP * cr) (max (c₁ / αQ) (c₂ / αR)))
    (eT : ℕ → ℕ → Fin n → ℝ)
    (heT : ∀ T k, eT T k
      = S.errLQ.traj (S.optInit ξ T) (S.optNoise ξ T) k)
    (T : ℕ) :
    quadForm P (eT T 0)
      + c₁ * ∑ k ∈ Finset.range T,
          (S.optNoise ξ T k ⬝ᵥ S.optNoise ξ T k)
      + c₂ * ∑ k ∈ Finset.range T,
          ((S.C *ᵥ eT T k) ⬝ᵥ (S.C *ᵥ eT T k))
      ≤ (2 * lP) * (ξ ⬝ᵥ ξ) + 2 * cV * S.value ξ T := by
  classical
  -- stage: initial-state energy: the eigenvalue bound on `V_io`,
  -- `‖x+y‖² ≤ 2(‖x‖²+‖y‖²)`, and the range bound against the prior term
  -- `½‖·‖²_{Σ₀†}`
  have heT0 : eT T 0 = S.optInit ξ T := heT T 0
  have hinit : quadForm P (eT T 0)
      ≤ 2 * (2 * lP * cr) * S.priorPenalty ξ (S.optInit ξ T)
        + (2 * lP) * (ξ ⬝ᵥ ξ) := by
    rw [heT0]
    have hP_bound := hbP (S.optInit ξ T)
    have hsplit : S.optInit ξ T ⬝ᵥ S.optInit ξ T
        ≤ 2 * ((S.optInit ξ T - ξ) ⬝ᵥ (S.optInit ξ T - ξ))
          + 2 * (ξ ⬝ᵥ ξ) := by
      have := dotProduct_add_self_le (S.optInit ξ T - ξ) ξ
      rw [sub_add_cancel] at this
      exact this
    have hprior_bound : (S.optInit ξ T - ξ) ⬝ᵥ (S.optInit ξ T - ξ)
        ≤ cr * (2 * S.priorPenalty ξ (S.optInit ξ T)) := by
      obtain ⟨z, hz⟩ := (S.feasible_iff_range ξ _).mp
        (S.optInit_feasible ξ T)
      unfold priorPenalty
      rw [hz, quadForm_symmPinv_image S.hSig0.1]
      linarith [hbr z]
    have hlP_split := mul_le_mul_of_nonneg_left hsplit hlP
    have hlP_prior := mul_le_mul_of_nonneg_left hprior_bound hlP
    nlinarith
  -- stage: input energy against the input cost — `c₁ ⟨u,u⟩ ≤ (c₁/α_Q) · qF Qi u`
  have hin : c₁ * ∑ k ∈ Finset.range T,
      (S.optNoise ξ T k ⬝ᵥ S.optNoise ξ T k)
      ≤ (c₁ / αQ) * ∑ k ∈ Finset.range T,
          quadForm S.Qi (S.optNoise ξ T k) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hQ_stage := hbQ (S.optNoise ξ T k)
    rw [div_mul_eq_mul_div, le_div_iff₀ hαQ]
    nlinarith [(show 0 ≤ S.optNoise ξ T k ⬝ᵥ S.optNoise ξ T k from
      dotProduct_self_star_nonneg _)]
  -- stage: measured-output energy against the measurement cost
  have hout : c₂ * ∑ k ∈ Finset.range T,
      ((S.C *ᵥ eT T k) ⬝ᵥ (S.C *ᵥ eT T k))
      ≤ (c₂ / αR) * ∑ k ∈ Finset.range T,
          quadForm S.Ri (S.C *ᵥ eT T k) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hR_stage := hbR (S.C *ᵥ eT T k)
    rw [div_mul_eq_mul_div, le_div_iff₀ hαR]
    nlinarith [(show 0 ≤ (S.C *ᵥ eT T k) ⬝ᵥ (S.C *ᵥ eT T k) from
      dotProduct_self_star_nonneg _)]
  -- stage: the optimal cost splits into exactly these prior + stage costs
  have hvalue_split : S.priorPenalty ξ (S.optInit ξ T)
      + (1 / 2) * ∑ k ∈ Finset.range T,
          (quadForm S.Qi (S.optNoise ξ T k)
            + quadForm S.Ri (S.C *ᵥ eT T k))
      = S.value ξ T := by
    have hcost_opt := S.cost_optInit_optNoise ξ T
    unfold cost at hcost_opt
    rw [← hcost_opt]
    congr 2
    unfold LQSystem.cost
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [S.quadForm_errLQ_Qs]
    have hRu_eq : quadForm S.errLQ.Ru (S.optNoise ξ T k)
        = quadForm S.Qi (S.optNoise ξ T k) := rfl
    rw [hRu_eq, heT T k, add_comm]
  have hprior_nn : (0:ℝ) ≤ S.priorPenalty ξ (S.optInit ξ T) :=
    S.priorPenalty_nonneg _ _
  have hQi_stage_nn : ∀ k ∈ Finset.range T, (0:ℝ)
      ≤ quadForm S.Qi (S.optNoise ξ T k) :=
    fun k _ => S.hQi.posSemidef.quadForm_nonneg _
  have hRi_stage_nn : ∀ k ∈ Finset.range T, (0:ℝ)
      ≤ quadForm S.Ri (S.C *ᵥ eT T k) :=
    fun k _ => S.hRi.posSemidef.quadForm_nonneg _
  -- stage: **cV dominates all three ratios** (`2·lP·cr`, `c₁/αQ`, `c₂/αR`), so
  -- each ratio·energy piece sits below the matching `cV`-scaled component of
  -- the value split, and the three combine into `2·cV·value`
  have hprior_le_cV : 2 * lP * cr ≤ cV := by
    rw [hcV]; exact le_max_left _ _
  have hQ_le_cV : c₁ / αQ ≤ cV := by
    rw [hcV]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hR_le_cV : c₂ / αR ≤ cV := by
    rw [hcV]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hvalue_cV : 2 * cV * S.priorPenalty ξ (S.optInit ξ T)
      + cV * ∑ k ∈ Finset.range T,
          quadForm S.Qi (S.optNoise ξ T k)
      + cV * ∑ k ∈ Finset.range T,
          quadForm S.Ri (S.C *ᵥ eT T k)
      = 2 * cV * S.value ξ T := by
    rw [← hvalue_split, Finset.sum_add_distrib]
    ring
  have hfold : 2 * (2 * lP * cr) * S.priorPenalty ξ (S.optInit ξ T)
      + (c₁ / αQ) * ∑ k ∈ Finset.range T,
          quadForm S.Qi (S.optNoise ξ T k)
      + (c₂ / αR) * ∑ k ∈ Finset.range T,
          quadForm S.Ri (S.C *ᵥ eT T k)
      ≤ 2 * cV * S.value ξ T := by
    nlinarith [mul_le_mul_of_nonneg_right hprior_le_cV hprior_nn,
               mul_le_mul_of_nonneg_right hQ_le_cV
                 (Finset.sum_nonneg hQi_stage_nn),
               mul_le_mul_of_nonneg_right hR_le_cV
                 (Finset.sum_nonneg hRi_stage_nn),
               hvalue_cV]
  linarith

set_option maxHeartbeats 1600000 in
-- the spectral constants and the long Cesàro endgame make defeq checks pricier
/-- **The prior condition is necessary for GAS given detectability**, from
any proof of Gramian growth.
The argument uses Gramian growth only for the antistable block `A₂` of
the orthonormal staircase: a matrix `B` with every eigenvalue satisfying
`|λ| ≥ 1` has `c·T·‖v‖₂² ≤ Σ_{k<T} ‖Bᵏv‖₂²` for some `c > 0`. The fact is
taken as the hypothesis `hgrowth`, so that a caller can supply the proof
of it that it follows; `priorKerDisjointUUC_of_isGAS` supplies the library's. -/
theorem priorKerDisjointUUC_of_isGAS_of_gramian_growth
    (hgrowth : ∀ {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ),
      (∀ μ ∈ spectrum ℂ (complexify B), 1 ≤ ‖μ‖) →
      ∃ c : ℝ, 0 < c ∧ ∀ (v : Fin k → ℝ) (T : ℕ), 1 ≤ T →
        c * T * norm₂ v ^ 2 ≤ ∑ j ∈ Finset.range T, norm₂ (B ^ j *ᵥ v) ^ 2)
    (hC1 : S.IsDetectable) (hgas : S.IsGAS) : S.PriorKerDisjointUUC := by
  classical
  by_contra hnc2
  -- the witness: the failure hands over ξ ≠ 0 in ker Σ₀ ∩ uuc directly
  obtain ⟨ξ, hξker, hξuuc, hξne⟩ : ∃ ξ : Fin n → ℝ,
      S.Sig0 *ᵥ ξ = 0 ∧ ξ ∈ S.unstableUncontrollableSubspace ∧ ξ ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hnc2 fun v hv hvu => hno v hv hvu
  -- stage: read ξ in the orthonormal staircase frame as `ξ = Wᵀ(0, w)`,
  -- because ξ annihilates the stabilizable subspace, i.e. its stabilizable
  -- (inl) block vanishes; orthonormality gives |ξ|² = |w|²
  set w : Fin S.uucDim → ℝ := Matrix.blk₂ (S.stairWinvᵀ *ᵥ ξ)
  have hξ : ξ = S.stairWᵀ *ᵥ Sum.elim (0 : Fin S.stabDim → ℝ) w := by
    have hinl : ∀ i, (S.stairWinvᵀ *ᵥ ξ) (Sum.inl i) = 0 := by
      intro i
      have hstab_basis :
          S.stairWinv *ᵥ Sum.elim (Pi.single i 1) (0 : Fin S.uucDim → ℝ)
            ∈ S.stabilizableSubspace := by
        rw [S.mem_stabilizableSubspace_iff_inr]
        intro j
        rw [Matrix.mulVec_mulVec, S.stairW_mul_stairWinv, Matrix.one_mulVec]
        rfl
      have hξ_annihilates := hξuuc _ hstab_basis
      rw [mulVec_dotProduct_eq] at hξ_annihilates
      simpa [dotProduct, Fintype.sum_sum_type, Pi.single_apply] using hξ_annihilates
    have hWinvT_ξ : S.stairWinvᵀ *ᵥ ξ = Sum.elim (0 : Fin S.stabDim → ℝ) w := by
      funext i
      cases i with
      | inl i => exact hinl i
      | inr i => rfl
    calc ξ = S.stairWᵀ *ᵥ (S.stairWinvᵀ *ᵥ ξ) := by
          rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
            S.stairWinv_mul_stairW, Matrix.transpose_one, Matrix.one_mulVec]
      _ = S.stairWᵀ *ᵥ Sum.elim 0 w := by rw [hWinvT_ξ]
  have hwne : w ≠ 0 := by
    intro hw_zero
    apply hξne
    rw [hξ, hw_zero]
    simp
  -- pairing: `⟨w, (Wx)₂⟩ = ⟨ξ, x⟩` for every `x` (Wᵀ pushes the second block out)
  have hpair : ∀ x : Fin n → ℝ,
      w ⬝ᵥ (fun i => (S.stairW *ᵥ x) (Sum.inr i)) = ξ ⬝ᵥ x := by
    intro x
    rw [hξ, mulVec_dotProduct_eq, Matrix.transpose_transpose]
    simp [dotProduct, Fintype.sum_sum_type]
  -- feasibility ⇒ ξ ⋅ (x̂(0|T) − ξ) = 0, so ξ ⋅ x̂(0|T) = |ξ|²
  have hpin : ∀ T, ξ ⬝ᵥ S.optInit ξ T = ξ ⬝ᵥ ξ := by
    intro T
    have hξ_feas : ξ ⬝ᵥ (S.optInit ξ T - ξ) = 0 :=
      S.optInit_feasible ξ T ξ hξker
    rw [dotProduct_sub] at hξ_feas
    linarith
  -- `⟨v, v⟩ > 0` whenever `v ≠ 0`, via `dotProduct_self_eq_zero`
  have hξξ : 0 < ξ ⬝ᵥ ξ :=
    (show 0 ≤ ξ ⬝ᵥ ξ from dotProduct_self_star_nonneg ξ).lt_of_ne
      (fun hzero => hξne (dotProduct_self_eq_zero.mp hzero.symm))
  have hww : 0 < w ⬝ᵥ w :=
    (show 0 ≤ w ⬝ᵥ w from dotProduct_self_star_nonneg w).lt_of_ne
      (fun hzero => hwne (dotProduct_self_eq_zero.mp hzero.symm))
  -- the rows of `W` are orthonormal, so `|ξ|² = |w|²`
  have hξw : ξ ⬝ᵥ ξ = w ⬝ᵥ w := by
    have h := S.transposeW_elim_dot_self w
    rwa [← hξ] at h
  -- the pin: the antistable coordinates of every optimizer satisfy
  -- `|x̂₂(0|T)|₂ ≥ |ξ|₂`
  set c₀ := ξ ⬝ᵥ ξ with hc₀
  have hc₀pos : 0 < c₀ := hξξ
  have hlow : ∀ T, c₀
      ≤ norm₂ (Matrix.blk₂ (S.stairW *ᵥ S.optInit ξ T)) ^ 2 := by
    intro T
    set x : Fin S.uucDim → ℝ :=
      Matrix.blk₂ (S.stairW *ᵥ S.optInit ξ T) with hx
    have hx_coord : x = fun i => (S.stairW *ᵥ S.optInit ξ T) (Sum.inr i) := by
      funext i
      rw [hx]
      rfl
    -- pairing + pinning: `⟨w, x⟩ = ⟨ξ, x̂(0|T)⟩ = |ξ|²`
    have hwx : w ⬝ᵥ x = ξ ⬝ᵥ ξ := by
      rw [hx_coord, hpair, hpin]
    have hCS : (w ⬝ᵥ x) ^ 2 ≤ (w ⬝ᵥ w) * (x ⬝ᵥ x) := by
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w x
      simpa [dotProduct, sq] using this
    rw [hwx, ← hξw] at hCS
    -- Cauchy–Schwarz with `|w| = |ξ|` gives `|ξ|² ≤ |x|²`
    have hξ_le_x : ξ ⬝ᵥ ξ ≤ x ⬝ᵥ x :=
      le_of_mul_le_mul_left (by rw [← sq]; exact hCS) hξξ
    rw [hc₀, norm₂_sq]
    exact hξ_le_x
  -- linear growth of the value along full windows
  -- IOSS data along the optimal trajectories
  obtain ⟨P, a₁, a₂, a₃, c₁, c₂, hPD, ha₁, ha₂, ha₃, hc₁, hc₂,
    hbounds, hdiss⟩ := IsDetectable.exists_ioss_lyapunov_dotProduct S.A S.C (-S.G) hC1
  -- the constants `λ̲(Q⁻¹)`, `λ̲(R⁻¹)`, `λ̄(Σ₀)`, `λ̄(P)`
  set αQ : ℝ := eigMinPos S.hQi
  have hαQ : 0 < αQ := eigMinPos_pos S.hQi
  have hbQ : ∀ w, αQ * (w ⬝ᵥ w) ≤ quadForm S.Qi w :=
    fun w => eigMinPos_mul_dotProduct_le_quadForm S.hQi w
  set αR : ℝ := eigMinPos S.hRi
  have hαR : 0 < αR := eigMinPos_pos S.hRi
  have hbR : ∀ w, αR * (w ⬝ᵥ w) ≤ quadForm S.Ri w :=
    fun w => eigMinPos_mul_dotProduct_le_quadForm S.hRi w
  set cr : ℝ := eigMax S.hSig0.1
  have hcr : 0 ≤ cr := PosSemidef.eigMax_nonneg S.hSig0
  have hbr : ∀ z, (S.Sig0 *ᵥ z) ⬝ᵥ (S.Sig0 *ᵥ z) ≤ cr * quadForm S.Sig0 z :=
    fun z => dotProduct_mulVec_le_eigMax_mul_quadForm S.hSig0 z
  set lP : ℝ := eigMax hPD.1
  have hlP : 0 ≤ lP := PosSemidef.eigMax_nonneg hPD.posSemidef
  have hbP : ∀ x, quadForm P x ≤ lP * (x ⬝ᵥ x) :=
    fun x => quadForm_le_eigMax_dotProduct hPD.1 x
  -- the constants are now opaque to `isDefEq` (their spectral definitions
  -- are recorded in the `set` equations)
  clear_value αQ αR cr lP
  -- Gramian growth of the antistable block `A₂` of the orthonormal staircase,
  -- in the Euclidean norm
  obtain ⟨cB, hcB, hgram⟩ :=
    hgrowth S.stairA.toBlocks₂₂ S.stairA₂_antistable
  set eT : ℕ → ℕ → Fin n → ℝ := fun T k =>
    S.errLQ.traj (S.optInit ξ T) (S.optNoise ξ T) k
    with heT
  have hrec : ∀ T k, eT T (k + 1)
      = S.A *ᵥ eT T k + (-S.G) *ᵥ S.optNoise ξ T k := by
    intro T k
    rw [heT]
    simp only
    rw [LQSystem.traj_succ]
    rfl
  -- the IOSS summation along the optimum, in the Euclidean norm
  have hsum : ∀ T, a₃ * ∑ k ∈ Finset.range T, (eT T k ⬝ᵥ eT T k)
      ≤ quadForm P (eT T 0)
        + c₁ * ∑ k ∈ Finset.range T,
            (S.optNoise ξ T k ⬝ᵥ S.optNoise ξ T k)
        + c₂ * ∑ k ∈ Finset.range T,
            ((S.C *ᵥ eT T k) ⬝ᵥ (S.C *ᵥ eT T k)) :=
    fun T => sum_dot_bound_of_ioss (V := fun x => quadForm P x)
      (fun x => hPD.posSemidef.quadForm_nonneg x) hdiss
      (eT T) (S.optNoise ξ T) (hrec T) T
  -- the right side is dominated by the optimal cost, with
  -- `c_ℓ = max{λ̄(P)λ̄(Σ₀), c₁/λ̲(Q⁻¹), c₂/λ̲(R⁻¹)}` (positive
  -- through its second entry)
  set cV : ℝ := max (2 * lP * cr) (max (c₁ / αQ) (c₂ / αR)) with hcV
  have hcV0 : 0 < cV := by
    have hQ_ratio_pos : (0:ℝ) < c₁ / αQ := by positivity
    have hQ_ratio_le_cV := (le_max_left (c₁ / αQ) (c₂ / αR)).trans
      (le_max_right (2 * lP * cr) (max (c₁ / αQ) (c₂ / αR)))
    rw [hcV]
    linarith
  have hrhs : ∀ T, quadForm P (eT T 0)
      + c₁ * ∑ k ∈ Finset.range T,
          (S.optNoise ξ T k ⬝ᵥ S.optNoise ξ T k)
      + c₂ * ∑ k ∈ Finset.range T, ((S.C *ᵥ eT T k) ⬝ᵥ (S.C *ᵥ eT T k))
      ≤ (2 * lP) * (ξ ⬝ᵥ ξ) + 2 * cV * S.value ξ T := fun T =>
    S.rhs_bound ξ hlP hc₁ hc₂ hαQ hαR hbP hbQ hbR hbr hcV eT
      (fun _ _ => rfl) T
  -- the antistable coordinates force linear growth. With the orthonormal
  -- staircase, Parseval gives `|e|₂² ≥ ‖e₂‖∞²` directly.
  have hcoords : ∀ T k, Matrix.blk₂ (S.stairW *ᵥ eT T k)
      = S.stairA.toBlocks₂₂ ^ k
        *ᵥ Matrix.blk₂ (S.stairW *ᵥ S.optInit ξ T) := by
    intro T k
    rw [heT]
    simp only
    exact S.stairW_traj_inr _ _ k
  have hlhs : ∀ T : ℕ, 1 ≤ T →
      cB * T * c₀ ≤ ∑ k ∈ Finset.range T, (eT T k ⬝ᵥ eT T k) := by
    intro T hT
    have hgram_bound := hgram (Matrix.blk₂ (S.stairW *ᵥ S.optInit ξ T)) T hT
    have hpin_bound := hlow T
    -- Parseval: `‖e₂(k)‖² ≤ ⟨e(k), e(k)⟩` for every stage
    have hstage_le : ∀ k, norm₂ (Matrix.blk₂ (S.stairW *ᵥ eT T k)) ^ 2 ≤ eT T k ⬝ᵥ eT T k := by
      intro k
      rw [norm₂_sq, ← S.stairW_mulVec_dot_self (eT T k)]
      exact Matrix.blk₂_dotProduct_self_le _
    have hsum_stage_le : ∑ k ∈ Finset.range T,
        norm₂ (S.stairA.toBlocks₂₂ ^ k
          *ᵥ Matrix.blk₂ (S.stairW *ᵥ S.optInit ξ T)) ^ 2
        ≤ ∑ k ∈ Finset.range T, (eT T k ⬝ᵥ eT T k) := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [← hcoords T k]
      exact hstage_le k
    -- amplify by the pinned lower bound `c₀ ≤ ‖e₂(0|T)‖²`
    have hamp : cB * T * c₀
        ≤ cB * T * norm₂ (Matrix.blk₂ (S.stairW *ᵥ S.optInit ξ T)) ^ 2 := by
      have : (0:ℝ) ≤ cB * T := by positivity
      exact mul_le_mul_of_nonneg_left hpin_bound this
    linarith
  -- the value grows at least linearly
  set β : ℝ := a₃ * cB * c₀ with hβ
  have hβ0 : 0 < β := by
    rw [hβ]
    positivity
  have hVlin : ∀ T : ℕ, 1 ≤ T →
      β * T ≤ (2 * lP) * (ξ ⬝ᵥ ξ) + 2 * cV * S.value ξ T := by
    intro T hT
    have hIOSS := hsum T
    have hRHS := hrhs T
    have hLHS := hlhs T hT
    have hamp : a₃ * (cB * T * c₀)
        ≤ a₃ * ∑ k ∈ Finset.range T, (eT T k ⬝ᵥ eT T k) :=
      mul_le_mul_of_nonneg_left hLHS ha₃.le
    have hβT_eq : β * T = a₃ * (cB * T * c₀) := by
      rw [hβ]
      ring
    rw [hβT_eq]
    linarith
  -- the measured-energy cap and the Cesàro contradiction on the Euclidean
  -- energies `‖x(k) − x̂(k)‖₂²`, which vanish termwise (GAS)
  obtain ⟨βKL, hβKL⟩ := hgas
  -- `c_y = ‖C‖²/(2λ̲(R))`, with `R = (R⁻¹)⁻¹` and `‖C‖` the Euclidean
  -- operator norm; positive because `C ≠ 0`
  have hC : S.C ≠ 0 := S.C_ne_zero_of_isDetectable_of_not_priorKerDisjointUUC hC1 hnc2
  have hp : Nonempty (Fin p) := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    exact hC (Matrix.ext fun i _ => (hemp.false i).elim)
  have := hp
  set cy : ℝ := opNorm₂ S.C ^ 2 / (2 * eigMin (S.hRi.inv).1) with hcydef
  have hRmin : eigMin (S.hRi.inv).1 = (eigMax S.hRi.1)⁻¹ := eigMin_inv S.hRi
  have hRmax : 0 < eigMax S.hRi.1 := by
    obtain ⟨i⟩ := hp
    exact lt_of_lt_of_le (S.hRi.eigenvalues_pos i) (eigenvalue_le_eigMax S.hRi.1 i)
  have hcy : 0 < cy := by
    rw [hcydef, hRmin]
    exact div_pos (pow_pos (opNorm₂_pos_of_ne_zero hC) 2) (by positivity)
  have hyb : ∀ x, (1 / 2) * quadForm S.errLQ.Qs x ≤ cy * (x ⬝ᵥ x) := by
    intro x
    rw [S.quadForm_errLQ_Qs]
    have hR_bound := quadForm_le_eigMax_dotProduct S.hRi.1 (S.C *ᵥ x)
    have hC_bound := dotProduct_mulVec_self_le S.C x
    have hcy_rewrite : cy = (1 / 2) * eigMax S.hRi.1 * opNorm₂ S.C ^ 2 := by
      rw [hcydef, hRmin]
      field_simp
    rw [hcy_rewrite]
    nlinarith [hRmax.le]
  clear_value cy
  set F : ℕ → ℝ := fun k => S.optTerm ξ k ⬝ᵥ S.optTerm ξ k with hF
  have hF0 : Tendsto F atTop (nhds 0) := by
    -- GAS forces the terminal errors to zero in norm, hence in squared norm
    have hnorm_to_zero : Tendsto (fun k => norm₂ (S.optTerm ξ k)) atTop (nhds 0) :=
      squeeze_zero (fun k => norm₂_nonneg _) (fun k => hβKL k ξ)
        (βKL.tendsto_zero' (norm₂ ξ) (norm₂_nonneg _))
    have hsq_to_zero := hnorm_to_zero.pow 2
    simp only [norm₂_sq] at hsq_to_zero
    simpa [hF] using hsq_to_zero
  have hup : ∀ T, S.value ξ T ≤ cy * ∑ k ∈ Finset.range T, F k := by
    intro T
    refine le_trans (S.value_le_sum_optTerm ξ T) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    exact hyb (S.optTerm ξ k)
  have hces := hF0.cesaro
  set δ : ℝ := β / (2 * cV * cy) with hδ
  have hδ0 : 0 < δ := by
    rw [hδ]
    positivity
  have hξξ0 : (0:ℝ) ≤ ξ ⬝ᵥ ξ := dotProduct_self_star_nonneg ξ
  set cA : ℝ := (2 * lP) * (ξ ⬝ᵥ ξ) / (2 * cV * cy) with hcA
  have hcA0 : 0 ≤ cA := by
    rw [hcA]
    exact div_nonneg (mul_nonneg (by positivity) hξξ0) (by positivity)
  have hδle : ∀ T : ℕ, 1 ≤ T →
      δ - cA / T ≤ (T:ℝ)⁻¹ • ∑ k ∈ Finset.range T, F k := by
    intro T hT
    have hTpos : (0:ℝ) < (T:ℝ) := by exact_mod_cast hT
    have hVlinT := hVlin T hT
    have hupT := hup T
    have hden : (0:ℝ) < 2 * cV * cy := by positivity
    -- combine the linear growth of the value with the measured-energy cap
    have hcombined : β * T ≤ (2 * lP) * (ξ ⬝ᵥ ξ)
        + 2 * cV * (cy * ∑ k ∈ Finset.range T, F k) := by
      have := mul_le_mul_of_nonneg_left hupT (by positivity : (0:ℝ) ≤ 2 * cV)
      linarith
    rw [smul_eq_mul, hδ, hcA, inv_mul_eq_div, le_div_iff₀ hTpos]
    have hexp : (β / (2 * cV * cy) - (2 * lP) * (ξ ⬝ᵥ ξ) / (2 * cV * cy) / T) * T
        = (β * T - (2 * lP) * (ξ ⬝ᵥ ξ)) / (2 * cV * cy) := by
      field_simp
    rw [hexp, div_le_iff₀ hden]
    calc β * T - (2 * lP) * (ξ ⬝ᵥ ξ)
        ≤ 2 * cV * (cy * ∑ k ∈ Finset.range T, F k) := by
          linarith
      _ = (∑ k ∈ Finset.range T, F k) * (2 * cV * cy) := by
          ring
  -- stage: the Cesàro average sits below `δ/2` while `δ - cA/T` sits above it
  have hces_small := hces.eventually_lt_const (by linarith : (0:ℝ) < δ / 2)
  have hcA_small : ∀ᶠ T : ℕ in atTop, cA / T < δ / 2 := by
    have hcA_to_zero : Tendsto (fun T : ℕ => cA / (T:ℝ)) atTop (nhds 0) :=
      Tendsto.div_atTop tendsto_const_nhds (tendsto_natCast_atTop_atTop (R := ℝ))
    exact hcA_to_zero.eventually_lt_const (by linarith)
  obtain ⟨T, hT⟩ := ((hces_small.and hcA_small).and (eventually_ge_atTop 1)).exists
  obtain ⟨⟨hces_lt, hcA_lt⟩, hT1⟩ := hT
  have hlower := hδle T hT1
  have hgap : δ - cA / T > δ / 2 := by linarith
  have hces_lt' : ((T:ℝ)⁻¹ • ∑ k ∈ Finset.range T, F k) < δ / 2 := hces_lt
  linarith

/-- **The prior condition is necessary for GAS given detectability**, with
the library's Gramian growth `LinearSystems.gramian_growth`. -/
theorem priorKerDisjointUUC_of_isGAS (hC1 : S.IsDetectable) (hgas : S.IsGAS) :
    S.PriorKerDisjointUUC :=
  S.priorKerDisjointUUC_of_isGAS_of_gramian_growth (fun B hB => gramian_growth B hB) hC1
    hgas

end GeneralSystem

end Estimation
