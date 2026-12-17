/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/
import RawLeans.Matrix.QuadFormBounds
import RawLeans.Matrix.Spectral
import RawLeans.Matrix.Pseudoinverse

/-!
# Quadratic forms in the Löwner order

* Löwner comparison of quadratic forms, and pointwise domination of
  quadratic forms as the Löwner order;
* `Matrix.PosSemidef.exists_mulVec_eq`: a bounded-below PSD quadratic has a
  solvable stationarity equation;
* the image-norm bound `‖Wz‖² ≤ C·z'Wz` and Cauchy–Schwarz for PSD forms;
* Löwner inversion is antitone;
* `Matrix.exists_tendsto_of_loewner_monotone`: a Löwner-nondecreasing
  sequence of PSD matrices with uniformly bounded quadratic forms converges,
  and its limit is PSD and dominates every term (the matrix monotone
  convergence theorem);
* `Matrix.PosSemidef.of_tendsto`: a limit of PSD matrices is PSD;
* `Matrix.PosSemidef.range_mulVecLin_le_of_sub`: a smaller PSD matrix has the
  smaller image, `0 ⪯ X ⪯ Y ⇒ im X ⊆ im Y`, and
  `Matrix.IsHermitian.mulVec_eq_zero_of_forall_range`: a vector orthogonal to
  the image of a symmetric matrix lies in its kernel.
-/

namespace Matrix

variable {ι : Type*} [Fintype ι] {κ : Type*} [Fintype κ]

/-- The quadratic form is linear in the matrix: `x'(M - N)x = x'Mx - x'Nx`. -/
lemma quadForm_sub_left (M N : Matrix ι ι ℝ) (x : ι → ℝ) :
    quadForm (M - N) x = quadForm M x - quadForm N x := by
  simp [quadForm, Matrix.sub_mulVec, dotProduct_sub]

/-- Loewner comparison of quadratic forms. -/
lemma quadForm_le_quadForm_of_posSemidef_sub {M N : Matrix ι ι ℝ}
    (h : (N - M).PosSemidef) (x : ι → ℝ) : quadForm M x ≤ quadForm N x := by
  have h1 := h.quadForm_nonneg x
  rw [quadForm_sub_left] at h1
  linarith

/-- Pointwise domination of quadratic forms between symmetric matrices is
the Loewner order. -/
lemma posSemidef_sub_of_quadForm_le {M N : Matrix ι ι ℝ}
    (hM : M.IsHermitian) (hN : N.IsHermitian)
    (h : ∀ x, quadForm M x ≤ quadForm N x) : (N - M).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hN.sub hM) fun x => ?_
  have h1 := h x
  rw [← sub_nonneg, ← quadForm_sub_left] at h1
  simpa [quadForm] using h1

/-- **Solvability from bounded-below quadratics**: if `L ⪰ 0` and the
quadratic `v ↦ v'Lv - 2 r⬝v` is bounded below, then `r ∈ range L`. This is
the existence half of every KKT system in the estimation layer: costs are
nonnegative, so their stationarity equations are solvable. -/
lemma PosSemidef.exists_mulVec_eq {L : Matrix ι ι ℝ}
    (hL : L.PosSemidef) {r : ι → ℝ} {c : ℝ}
    (hbdd : ∀ v : ι → ℝ, 2 * (r ⬝ᵥ v) ≤ quadForm L v + c) :
    ∃ v : ι → ℝ, L *ᵥ v = r := by
  classical
  -- Work in the spectral coordinates of `L = U diag(λ) U*`.
  set U : Matrix ι ι ℝ := (hL.1.eigenvectorUnitary : Matrix ι ι ℝ) with hU
  set lam : ι → ℝ := hL.1.eigenvalues with hlam
  set rt : ι → ℝ := star U *ᵥ r with hrt
  -- Zero eigenvalues force the corresponding spectral coordinates of `r`
  -- to vanish: along the eigenvector `U eᵢ` the quadratic is linear in `t`.
  have hzero : ∀ i, lam i = 0 → rt i = 0 := by
    intro i hi
    by_contra hne
    have htest : ∀ t : ℝ, 2 * (t * rt i) ≤ c := by
      intro t
      have hbdd_t := hbdd (t • (U *ᵥ Pi.single i 1))
      have hquad_zero : quadForm L (t • (U *ᵥ Pi.single i 1)) = 0 := by
        rw [quadForm_smul_right, quadForm, hL.1.dotProduct_mulVec_eq_sum_eigenvalues,
          hL.1.star_eigenvectorUnitary_mulVec_mulVec]
        simp [Pi.single_apply, ← hlam, hi]
      have hlin : r ⬝ᵥ (t • (U *ᵥ Pi.single i 1)) = t * rt i := by
        rw [dotProduct_smul, smul_eq_mul, dotProduct_mulVec_eq,
          ← hL.1.star_eigenvectorUnitary_eq_transpose, ← hU, ← hrt]
        simp [dotProduct, Pi.single_apply]
      rw [hquad_zero, hlin] at hbdd_t
      linarith
    have hcontr := htest ((c + 1) / (2 * rt i))
    have heq : 2 * ((c + 1) / (2 * rt i) * rt i) = c + 1 := by
      field_simp
    rw [heq] at hcontr
    linarith
  -- Solve in the eigenbasis, killing the zero directions.
  refine ⟨U *ᵥ (fun i => rt i * (lam i)⁻¹), ?_⟩
  have hDv : diagonal lam *ᵥ (fun i => rt i * (lam i)⁻¹) = rt := by
    funext i
    rw [mulVec_diagonal]
    rcases eq_or_ne (lam i) 0 with h | h
    · rw [hzero i h, h]
      ring
    · field_simp
  rw [hL.1.mulVec_eq_eigenvectorUnitary_mulVec, hL.1.star_eigenvectorUnitary_mulVec_mulVec,
    ← hlam, hDv, hrt, hL.1.eigenvectorUnitary_mulVec_star_mulVec]

section QuadSolve

variable [DecidableEq ι]

omit [DecidableEq ι] in
/-- `‖Wz‖² ≤ C·(z'Wz)` for PSD `W`: the image norm is controlled by the
quadratic form. -/
lemma PosSemidef.exists_sq_norm_mulVec_le {W : Matrix ι ι ℝ}
    (hW : W.PosSemidef) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ι → ℝ, ‖W *ᵥ z‖ ^ 2 ≤ C * quadForm W z := by
  classical
  set lam : ι → ℝ := hW.1.eigenvalues with hlam
  refine ⟨1 + ∑ i, lam i, ?_, fun z => ?_⟩
  · have htrace_nonneg : (0 : ℝ) ≤ ∑ i, lam i :=
      Finset.sum_nonneg fun i _ => hW.eigenvalues_nonneg i
    linarith
  · -- in the spectral coordinates `c = U*z`:
    -- `|Wz|² = ∑ λᵢ² cᵢ²` and `z'Wz = ∑ λᵢ cᵢ²`
    set c : ι → ℝ := star (hW.1.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ z with hc
    have himage : (W *ᵥ z) ⬝ᵥ (W *ᵥ z) = ∑ i, lam i ^ 2 * c i ^ 2 := by
      rw [hW.1.dotProduct_self_eq_sum_sq, hW.1.mulVec_eq_eigenvectorUnitary_mulVec,
        hW.1.star_eigenvectorUnitary_mulVec_mulVec, ← hc, ← hlam]
      simp only [mulVec_diagonal, mul_pow]
    have hquad : quadForm W z = ∑ i, lam i * c i ^ 2 :=
      hW.1.dotProduct_mulVec_eq_sum_eigenvalues z
    have hnorm_le : ‖W *ᵥ z‖ ^ 2 ≤ (W *ᵥ z) ⬝ᵥ (W *ᵥ z) := sq_norm_le_dotProduct_self _
    have hterm_le : ∑ i, lam i ^ 2 * c i ^ 2
        ≤ (1 + ∑ i, lam i) * ∑ i, lam i * c i ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hlam_le : lam i ≤ 1 + ∑ i', lam i' := by
        have hsingle : lam i ≤ ∑ i', lam i' :=
          Finset.single_le_sum (f := fun i' => lam i')
            (fun i' _ => hW.eigenvalues_nonneg i') (Finset.mem_univ i)
        linarith
      have hterm_nonneg : (0 : ℝ) ≤ lam i * c i ^ 2 :=
        mul_nonneg (hW.eigenvalues_nonneg i) (sq_nonneg _)
      calc lam i ^ 2 * c i ^ 2 = lam i * (lam i * c i ^ 2) := by ring
      _ ≤ (1 + ∑ i', lam i') * (lam i * c i ^ 2) :=
          mul_le_mul_of_nonneg_right hlam_le hterm_nonneg
    rw [himage] at hnorm_le
    rw [hquad]
    linarith

end QuadSolve

/-- **Cauchy–Schwarz for PSD forms**: `(yᵀDx)² ≤ (yᵀDy)(xᵀDx)`. -/
lemma PosSemidef.sq_dotProduct_mulVec_le {D : Matrix ι ι ℝ} (hD : D.PosSemidef)
    (x y : ι → ℝ) :
    (y ⬝ᵥ (D *ᵥ x)) ^ 2 ≤ quadForm D y * quadForm D x := by
  have hquad : ∀ t : ℝ,
      0 ≤ quadForm D x * (t * t) + (2 * (y ⬝ᵥ (D *ᵥ x))) * t
        + quadForm D y := by
    intro t
    have h := hD.quadForm_nonneg (y + t • x)
    rw [IsHermitian.quadForm_add hD.1, quadForm_smul_right,
      Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul] at h
    nlinarith [h]
  have hdisc := discrim_le_zero hquad
  rw [discrim] at hdisc
  nlinarith [hdisc]

section LoewnerInverse

variable [DecidableEq ι]

/-- **Löwner inversion is antitone**: `0 ≺ A ⪯ B ⇒ B⁻¹ ⪯ A⁻¹`.
Proof by one completed square — no spectral theorem: with `u = A⁻¹v`,
`w = B⁻¹v`,
`0 ≤ (u−w)ᵀA(u−w) = vᵀA⁻¹v − 2vᵀw + wᵀAw ≤ vᵀA⁻¹v − vᵀB⁻¹v`. -/
lemma PosDef.posSemidef_inv_sub_inv {A B : Matrix ι ι ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (hAB : (B - A).PosSemidef) :
    (A⁻¹ - B⁻¹).PosSemidef := by
  refine posSemidef_sub_of_quadForm_le hB.inv.1 hA.inv.1 fun v => ?_
  set u : ι → ℝ := A⁻¹ *ᵥ v with hu
  set w : ι → ℝ := B⁻¹ *ᵥ v with hw
  have hAu : A *ᵥ u = v := by
    rw [hu, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit), Matrix.one_mulVec]
  have hBw : B *ᵥ w = v := by
    rw [hw, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp hB.isUnit), Matrix.one_mulVec]
  have hqA : quadForm A⁻¹ v = v ⬝ᵥ u := by rw [quadForm, ← hu]
  have hqB : quadForm B⁻¹ v = v ⬝ᵥ w := by rw [quadForm, ← hw]
  have hqAu : quadForm A u = v ⬝ᵥ u := by
    rw [quadForm]
    conv_lhs => rw [hAu]
    rw [dotProduct_comm]
  have hqBw : quadForm B w = v ⬝ᵥ w := by
    rw [quadForm]
    conv_lhs => rw [hBw]
    rw [dotProduct_comm]
  have hcrossAw : u ⬝ᵥ (A *ᵥ w) = v ⬝ᵥ w := by
    rw [dotProduct_mulVec_eq, (Matrix.isHermitian_iff_isSymm.mp hA.1).eq, hAu]
  have hexp : quadForm A (u - w)
      = quadForm A u - 2 * (v ⬝ᵥ w) + quadForm A w := by
    have h1 : u - w = u + (-1 : ℝ) • w := by module
    rw [h1, IsHermitian.quadForm_add hA.1, quadForm_smul_right,
      Matrix.mulVec_smul, dotProduct_smul, hcrossAw]
    ring
  have hAwB : quadForm A w ≤ quadForm B w :=
    quadForm_le_quadForm_of_posSemidef_sub hAB w
  have hsq : 0 ≤ quadForm A (u - w) := hA.posSemidef.quadForm_nonneg _
  rw [hqA, hqB]
  rw [hqBw] at hAwB
  rw [hexp, hqAu] at hsq
  linarith

end LoewnerInverse

section Limits

open Filter Topology

/-- **Monotone bounded PSD convergence**: a Löwner-nondecreasing,
quadratically bounded sequence of PSD matrices converges to a PSD limit
dominating every term. The quadratic forms are monotone and bounded, hence
convergent; polarization recovers the entries. -/
theorem exists_tendsto_of_loewner_monotone {M : ℕ → Matrix ι ι ℝ}
    (hpsd : ∀ T, (M T).PosSemidef)
    (hmono : ∀ T, (M (T + 1) - M T).PosSemidef)
    {b : ℝ} (hbdd : ∀ (T : ℕ) (x : ι → ℝ),
      quadForm (M T) x ≤ b * ‖x‖ ^ 2) :
    ∃ Minf : Matrix ι ι ℝ, Minf.PosSemidef
      ∧ (∀ T, (Minf - M T).PosSemidef)
      ∧ Tendsto M atTop (𝓝 Minf) := by
  classical
  have hqmono : ∀ x : ι → ℝ, Monotone fun T => quadForm (M T) x := by
    intro x
    exact monotone_nat_of_le_succ fun T =>
      quadForm_le_quadForm_of_posSemidef_sub (hmono T) x
  have hqbdd : ∀ x : ι → ℝ,
      BddAbove (Set.range fun T => quadForm (M T) x) := by
    intro x
    refine ⟨b * ‖x‖ ^ 2, ?_⟩
    rintro y ⟨T, rfl⟩
    exact hbdd T x
  have hqlim : ∀ x : ι → ℝ, Tendsto (fun T => quadForm (M T) x)
      atTop (nhds (⨆ T, quadForm (M T) x)) :=
    fun x => tendsto_atTop_ciSup (hqmono x) (hqbdd x)
  -- polarization: entries from quadratic forms
  have hpolar : ∀ (T : ℕ) (i j : ι), M T i j
      = (quadForm (M T) (Pi.single i 1 + Pi.single j 1)
        - quadForm (M T) (Pi.single i 1 - Pi.single j 1)) / 4 := by
    intro T i j
    have hsym := (hpsd T).1
    have hsub : (Pi.single i 1 : ι → ℝ) - Pi.single j 1
        = (Pi.single i 1 : ι → ℝ)
          + (-1 : ℝ) • (Pi.single j 1 : ι → ℝ) := by module
    have hentry : (Pi.single i 1 : ι → ℝ)
        ⬝ᵥ (M T *ᵥ Pi.single j 1) = M T i j := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hsub, IsHermitian.quadForm_add hsym,
      IsHermitian.quadForm_add hsym, quadForm_smul_right,
      Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, hentry]
    ring
  set Minf : Matrix ι ι ℝ := Matrix.of fun i j =>
    ((⨆ T, quadForm (M T) (Pi.single i 1 + Pi.single j 1))
      - (⨆ T, quadForm (M T) (Pi.single i 1 - Pi.single j 1))) / 4
    with hMdef
  have hentry_lim : ∀ i j,
      Tendsto (fun T => M T i j) atTop (nhds (Minf i j)) := by
    intro i j
    have h1 := ((hqlim (Pi.single i 1 + Pi.single j 1)).sub
      (hqlim (Pi.single i 1 - Pi.single j 1))).div_const 4
    have h2 : (fun T =>
        (quadForm (M T) (Pi.single i 1 + Pi.single j 1)
          - quadForm (M T) (Pi.single i 1 - Pi.single j 1)) / 4)
        = fun T => M T i j :=
      funext fun T => (hpolar T i j).symm
    rw [h2] at h1
    exact h1
  -- the quadratic form of the limit is the limit of the forms
  have hquad_lim : ∀ x : ι → ℝ,
      Tendsto (fun T => quadForm (M T) x) atTop
        (nhds (quadForm Minf x)) := by
    intro x
    have hrepr : ∀ N : Matrix ι ι ℝ,
        quadForm N x = ∑ i, ∑ j, x i * (N i j * x j) := by
      intro N
      simp [quadForm, dotProduct, Matrix.mulVec, Finset.mul_sum]
    have h1 : Tendsto (fun T => ∑ i, ∑ j, x i * (M T i j * x j))
        atTop (nhds (∑ i, ∑ j, x i * (Minf i j * x j))) := by
      refine tendsto_finsetSum _ fun i _ => ?_
      refine tendsto_finsetSum _ fun j _ => ?_
      exact (((hentry_lim i j).mul_const (x j)).const_mul (x i))
    have h2 : (fun T => quadForm (M T) x)
        = fun T => ∑ i, ∑ j, x i * (M T i j * x j) :=
      funext fun T => hrepr (M T)
    rw [h2, hrepr Minf]
    exact h1
  have hqeq : ∀ x : ι → ℝ,
      quadForm Minf x = ⨆ T, quadForm (M T) x := fun x =>
    tendsto_nhds_unique (hquad_lim x) (hqlim x)
  -- symmetry of the limit
  have hherm : Minf.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    have h1 : (Pi.single j 1 : ι → ℝ) + Pi.single i 1
        = Pi.single i 1 + Pi.single j 1 := by
      rw [add_comm]
    have h2 : ∀ T, quadForm (M T) (Pi.single j 1 - Pi.single i 1)
        = quadForm (M T) (Pi.single i 1 - Pi.single j 1) := by
      intro T
      have h3 : (Pi.single j 1 : ι → ℝ) - Pi.single i 1
          = -(Pi.single i 1 - Pi.single j 1) := by module
      rw [h3, quadForm_neg]
    simp only [Matrix.transpose_apply, hMdef, Matrix.of_apply, h1]
    congr 1
    congr 1
    exact iSup_congr h2
  refine ⟨Minf, ?_, ?_,
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hentry_lim i j⟩
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm
      fun x => ?_
    rw [star_trivial]
    have h1 : (0 : ℝ) ≤ quadForm Minf x := by
      rw [hqeq]
      exact le_ciSup_of_le (hqbdd x) 0 ((hpsd 0).quadForm_nonneg x)
    exact h1
  · intro T
    refine posSemidef_sub_of_quadForm_le (hpsd T).1 hherm fun x => ?_
    rw [hqeq]
    exact le_ciSup (hqbdd x) T

omit [Fintype ι] in
/-- A limit of PSD matrices is PSD: the set of PSD matrices is closed. -/
lemma PosSemidef.of_tendsto [Finite ι] {M : ℕ → Matrix ι ι ℝ} {Minf : Matrix ι ι ℝ}
    (hpsd : ∀ n, (M n).PosSemidef) (h : Tendsto M atTop (𝓝 Minf)) :
    Minf.PosSemidef := by
  have := Fintype.ofFinite ι
  have hherm : Minf.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    have ht : Tendsto (fun n => (M n)ᵀ) atTop (𝓝 Minfᵀ) :=
      (continuous_id.matrix_transpose.tendsto Minf).comp h
    refine tendsto_nhds_unique ht ?_
    simpa only [(isHermitian_iff_isSymm.mp (hpsd _).1).eq] using h
  refine PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x => ?_
  rw [star_trivial]
  have hq : Tendsto (fun n => x ⬝ᵥ (M n *ᵥ x)) atTop (𝓝 (x ⬝ᵥ (Minf *ᵥ x))) :=
    ((continuous_const.dotProduct
      (continuous_id.matrix_mulVec continuous_const)).tendsto Minf).comp h
  exact ge_of_tendsto hq (Eventually.of_forall fun n => (hpsd n).quadForm_nonneg x)

end Limits

end Matrix

namespace Matrix

variable {ι : Type*} [Fintype ι]

/-- **A vector orthogonal to the image of a symmetric matrix lies in its
kernel**: if `w ⬝ᵥ P z = 0` for every `z`, then `P w = 0`. Test against the
image vector `P w` itself: `‖P w‖² = w ⬝ᵥ P (P w) = 0`. -/
theorem IsHermitian.mulVec_eq_zero_of_forall_range {P : Matrix ι ι ℝ} (hP : P.IsHermitian)
    {w : ι → ℝ} (hw : ∀ z, w ⬝ᵥ (P *ᵥ z) = 0) : P *ᵥ w = 0 := by
  have hPt : Pᵀ = P := (isHermitian_iff_isSymm.mp hP).eq
  have hself := hw (P *ᵥ w)
  rw [dotProduct_mulVec, ← mulVec_transpose, hPt] at hself
  exact dotProduct_self_eq_zero.mp hself

/-- The identity is symmetric, and orthogonality to its image is only met by `0`. -/
example : ∀ w : Fin 2 → ℝ, (∀ z, w ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ z) = 0) →
    (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w = 0 :=
  fun _ hw => isHermitian_one.mulVec_eq_zero_of_forall_range hw

/-- **A smaller positive semidefinite matrix has the smaller image**: if `X ⪰ 0`
and `Y − X ⪰ 0`, then `im X ⊆ im Y`. A vector `u` with `Y u = 0` has
`0 ≤ u'Xu ≤ u'Yu = 0`, so `X u = 0`; hence `X z` is orthogonal to `ker Y`, which
is the image of the symmetric `Y` (`IsHermitian.mem_range_iff_forall_ker`). -/
theorem PosSemidef.range_mulVecLin_le_of_sub {X Y : Matrix ι ι ℝ} (hX : X.PosSemidef)
    (hYX : (Y - X).PosSemidef) :
    LinearMap.range X.mulVecLin ≤ LinearMap.range Y.mulVecLin := by
  have hY : Y.PosSemidef := by simpa using hYX.add hX
  have hXt : Xᵀ = X := (isHermitian_iff_isSymm.mp hX.1).eq
  rintro v ⟨z, rfl⟩
  -- the kernel of `Y` lies in the kernel of `X`
  have hker : ∀ u, Y *ᵥ u = 0 → X *ᵥ u = 0 := fun u hu => by
    have hle := quadForm_le_quadForm_of_posSemidef_sub hYX u
    have h0 : quadForm Y u = 0 := by simp [quadForm, hu]
    refine (hX.dotProduct_mulVec_zero_iff u).mp ?_
    have := hX.quadForm_nonneg u
    simp only [quadForm, star_trivial] at hle h0 this ⊢
    linarith
  obtain ⟨w, hw⟩ := (hY.1.mem_range_iff_forall_ker (X *ᵥ z)).mpr fun u hu => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hXt, hker u hu, zero_dotProduct]
  exact ⟨w, hw.symm⟩

/-- The hypotheses are satisfiable: `0 ⪯ 0 ⪯ 1`. -/
example : LinearMap.range (0 : Matrix (Fin 2) (Fin 2) ℝ).mulVecLin
    ≤ LinearMap.range (1 : Matrix (Fin 2) (Fin 2) ℝ).mulVecLin :=
  PosSemidef.zero.range_mulVecLin_le_of_sub (by simpa using PosSemidef.one)

end Matrix
