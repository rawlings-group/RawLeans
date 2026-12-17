import RawLeans.LinearSystems.Stability.Lyapunov
import RawLeans.Matrix.Loewner
import RawLeans.Matrix.EuclideanNorm
import RawLeans.LinearSystems.Stabilization

/-!
# A quadratic IOSS-Lyapunov function from detectability

The quadratic case of an input/output-to-state-stability (IOSS) Lyapunov
function (Cai–Teel): for a detectable pair `(A, C)` and the system
`x⁺ = Ax + Gw`, `y = Cx`, there is `P > 0` with

* `a₁‖x‖² ≤ x'Px ≤ a₂‖x‖²`, and
* `V(Ax + Gw) − V(x) ≤ −a₃‖x‖² + c₁‖w‖² + c₂‖y‖²`.

Construction: `L` from `exists_isSchurStable_sub_mul` makes `F := A − LC` Schur, and
`P := ∑ₖ (Fᵏ)'(Fᵏ)` (`lyapunovSum F 1`) solves the discrete Lyapunov equation
`F'PF − P = −I`; the dissipation follows from Young's inequality on the
cross terms of `Ax + Gw = Fx + (L y + G w)`. Every inequality is homogeneous
in `P`, so `P` may be rescaled freely.
-/

namespace LinearSystems

open Matrix Filter

open scoped Matrix.Norms.Operator

variable {ι κ σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [Fintype σ]

/-- The Lyapunov identity of `P = ∑ₖ (Fᵏ)ᵀFᵏ`: `V(Fx) = V(x) − x⬝x`, the
quadratic form of `P − FᵀPF = 1`. -/
private lemma quadForm_lyapunovSum_one_mulVec {F : Matrix ι ι ℝ} (hF : IsSchurStable F)
    (x : ι → ℝ) :
    quadForm (lyapunovSum F 1) (F *ᵥ x) = quadForm (lyapunovSum F 1) x - x ⬝ᵥ x := by
  have hlyap := congrArg (fun M => quadForm M x) (lyapunovSum_sub_transpose_mul_mul hF 1)
  simp only [quadForm_sub_left, ← quadForm_mulVec] at hlyap
  have hone : quadForm 1 x = x ⬝ᵥ x := by rw [quadForm, Matrix.one_mulVec]
  linarith

omit [DecidableEq ι] in
/-- **The quadratic IOSS-Lyapunov function**: detectability yields `P > 0` whose quadratic form
dissipates along `x⁺ = Ax + Gw` up to input and output energies. -/
theorem IsDetectable.exists_ioss_lyapunov (A : Matrix ι ι ℝ) (C : Matrix κ ι ℝ)
    (G : Matrix ι σ ℝ)
    (hdet : IsDetectable (complexify A) (complexify C)) :
    ∃ (P : Matrix ι ι ℝ) (a₁ a₂ a₃ c₁ c₂ : ℝ),
      P.PosDef ∧ 0 < a₁ ∧ 0 < a₂ ∧ 0 < a₃ ∧ 0 < c₁ ∧ 0 < c₂ ∧
      (∀ x, a₁ * ‖x‖ ^ 2 ≤ quadForm P x
        ∧ quadForm P x ≤ a₂ * ‖x‖ ^ 2) ∧
      (∀ x w, quadForm P (A *ᵥ x + G *ᵥ w) - quadForm P x
        ≤ -a₃ * ‖x‖ ^ 2 + c₁ * ‖w‖ ^ 2 + c₂ * ‖C *ᵥ x‖ ^ 2) := by
  classical
  obtain ⟨L, hL⟩ := exists_isSchurStable_sub_mul A C hdet
  set F := A - L * C with hFdef
  set P := lyapunovSum F 1 with hPdef
  have hherm : P.IsHermitian := isHermitian_lyapunovSum hL isHermitian_one
  -- coarse data
  obtain ⟨cq, hcq, hbq⟩ := exists_quadForm_le P
  set n₀ : ℝ := (Fintype.card ι : ℝ)
  -- trivial index type: everything degenerates
  rcases isEmpty_or_nonempty ι with hemp | hne
  · refine ⟨1, 1, 1, 1, 1, 1, Matrix.PosDef.one, one_pos, one_pos,
      one_pos, one_pos, one_pos, ?_, ?_⟩
    · intro x
      have hx0 : x = 0 := Subsingleton.elim x 0
      simp [hx0, quadForm]
    · intro x w
      have hAx : A *ᵥ x + G *ᵥ w = 0 :=
        Subsingleton.elim (A *ᵥ x + G *ᵥ w) 0
      have hx0 : x = 0 := Subsingleton.elim x 0
      rw [hAx, hx0]
      simp [quadForm]
  -- the real case
  have hn₀pos : (0:ℝ) < n₀ := by
    change (0:ℝ) < (Fintype.card ι : ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
  -- lower bound: `V(x) = x⬝x + V(Fx)` with `V(Fx) ≥ 0`
  have hlow : ∀ x : ι → ℝ, ‖x‖ ^ 2 ≤ quadForm P x := by
    intro x
    have hshift := quadForm_lyapunovSum_one_mulVec hL x
    have hFx_nonneg := (posSemidef_lyapunovSum hL PosSemidef.one).quadForm_nonneg (F *ᵥ x)
    rw [← hPdef] at hshift hFx_nonneg
    have hsq_norm := sq_norm_le_dotProduct_self x
    linarith
  -- positive-definiteness from the lower bound
  have hPD : P.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm ?_
    intro x hx
    rw [star_trivial]
    have hlow_x := hlow x
    have hnorm_pos : (0:ℝ) < ‖x‖ ^ 2 := by
      have := norm_pos_iff.mpr hx
      positivity
    change 0 < x ⬝ᵥ (P *ᵥ x)
    unfold quadForm at hlow_x
    linarith
  -- dissipation constants
  set cP : ℝ := ‖P‖ with hcP
  set cF : ℝ := ‖F‖ with hcF
  set K : ℝ := n₀ * cP * cF with hK
  refine ⟨P, 1, cq, 1 / 2,
    2 * (2 * K ^ 2 + cq) * (‖G‖ + 1) ^ 2 + 1,
    2 * (2 * K ^ 2 + cq) * (‖L‖ + 1) ^ 2 + 1,
    hPD, one_pos, hcq, by norm_num, by positivity, by positivity,
    fun x => ⟨by rw [one_mul]; exact hlow x, hbq x⟩, ?_⟩
  intro x w
  set s : ι → ℝ := L *ᵥ (C *ᵥ x) + G *ᵥ w with hs
  have hsplit : A *ᵥ x + G *ᵥ w = F *ᵥ x + s := by
    rw [hFdef, hs, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec]
    module
  rw [hsplit]
  have hexp : quadForm P (F *ᵥ x + s)
      = quadForm P (F *ᵥ x) + 2 * ((F *ᵥ x) ⬝ᵥ (P *ᵥ s))
        + quadForm P s :=
    IsHermitian.quadForm_add hherm _ _
  have hshift := quadForm_lyapunovSum_one_mulVec hL x
  rw [← hPdef] at hshift
  -- the shifted term drops by the full dot square
  have hdrop : quadForm P (F *ᵥ x) ≤ quadForm P x - ‖x‖ ^ 2 := by
    have hsq_norm := sq_norm_le_dotProduct_self x
    linarith
  -- cross-term bound and Young's inequality
  have hcross : |(F *ᵥ x) ⬝ᵥ (P *ᵥ s)| ≤ K * ‖x‖ * ‖s‖ := by
    calc |(F *ᵥ x) ⬝ᵥ (P *ᵥ s)|
        ≤ n₀ * ‖F *ᵥ x‖ * ‖P *ᵥ s‖ := abs_dotProduct_le_card_mul_norm_mul_norm _ _
      _ ≤ n₀ * (cF * ‖x‖) * (cP * ‖s‖) := by
          have hFx_le := Matrix.linfty_opNorm_mulVec F x
          have hPs_le := Matrix.linfty_opNorm_mulVec P s
          rw [← hcF] at hFx_le
          rw [← hcP] at hPs_le
          have hFx_nonneg : (0:ℝ) ≤ ‖F *ᵥ x‖ := norm_nonneg _
          have hn₀_nonneg : (0:ℝ) ≤ n₀ := hn₀pos.le
          have hcFx_nonneg : (0:ℝ) ≤ cF * ‖x‖ := by
            rw [hcF]
            positivity
          nlinarith [norm_nonneg (P *ᵥ s), norm_nonneg s,
            mul_le_mul hFx_le hPs_le (norm_nonneg _) hcFx_nonneg]
      _ = K * ‖x‖ * ‖s‖ := by
          rw [hK]
          ring
  have hyoung : 2 * ((F *ᵥ x) ⬝ᵥ (P *ᵥ s))
      ≤ (1 / 2) * ‖x‖ ^ 2 + 2 * K ^ 2 * ‖s‖ ^ 2 := by
    have hcross_upper : (F *ᵥ x) ⬝ᵥ (P *ᵥ s) ≤ K * ‖x‖ * ‖s‖ :=
      le_trans (le_abs_self _) hcross
    nlinarith [sq_nonneg (‖x‖ - 2 * K * ‖s‖), norm_nonneg x,
      norm_nonneg s]
  have hVs : quadForm P s ≤ cq * ‖s‖ ^ 2 := hbq s
  -- the driving term
  have hsbound : ‖s‖ ^ 2 ≤ 2 * (‖L‖ + 1) ^ 2 * ‖C *ᵥ x‖ ^ 2
      + 2 * (‖G‖ + 1) ^ 2 * ‖w‖ ^ 2 := by
    have hs_le : ‖s‖ ≤ ‖L‖ * ‖C *ᵥ x‖ + ‖G‖ * ‖w‖ := by
      rw [hs]
      refine (norm_add_le _ _).trans ?_
      have hLCx := Matrix.linfty_opNorm_mulVec L (C *ᵥ x)
      have hGw := Matrix.linfty_opNorm_mulVec G w
      linarith
    have hs_nonneg : (0:ℝ) ≤ ‖s‖ := norm_nonneg _
    have hsum_nonneg : (0:ℝ) ≤ ‖L‖ * ‖C *ᵥ x‖ + ‖G‖ * ‖w‖ := by positivity
    nlinarith [sq_nonneg (‖L‖ * ‖C *ᵥ x‖ - ‖G‖ * ‖w‖), hs_le,
      norm_nonneg (C *ᵥ x), norm_nonneg w, norm_nonneg L, norm_nonneg G,
      sq_nonneg ‖C *ᵥ x‖, sq_nonneg ‖w‖,
      mul_nonneg (norm_nonneg L) (norm_nonneg (C *ᵥ x)),
      mul_nonneg (norm_nonneg G) (norm_nonneg w)]
  -- assemble
  have hfinal : quadForm P (F *ᵥ x + s) - quadForm P x
      ≤ -(1 / 2) * ‖x‖ ^ 2 + (2 * K ^ 2 + cq) * ‖s‖ ^ 2 := by
    rw [hexp]
    nlinarith
  have hcoef : (0:ℝ) ≤ 2 * K ^ 2 + cq := by positivity
  calc quadForm P (F *ᵥ x + s) - quadForm P x
      ≤ -(1 / 2) * ‖x‖ ^ 2 + (2 * K ^ 2 + cq) * ‖s‖ ^ 2 := hfinal
    _ ≤ -(1 / 2) * ‖x‖ ^ 2
        + (2 * K ^ 2 + cq) * (2 * (‖L‖ + 1) ^ 2 * ‖C *ᵥ x‖ ^ 2
          + 2 * (‖G‖ + 1) ^ 2 * ‖w‖ ^ 2) := by
        have := mul_le_mul_of_nonneg_left hsbound hcoef
        linarith
    _ ≤ -(1 / 2) * ‖x‖ ^ 2
        + (2 * (2 * K ^ 2 + cq) * (‖G‖ + 1) ^ 2 + 1) * ‖w‖ ^ 2
        + (2 * (2 * K ^ 2 + cq) * (‖L‖ + 1) ^ 2 + 1) * ‖C *ᵥ x‖ ^ 2 := by
        nlinarith [sq_nonneg ‖w‖, sq_nonneg ‖C *ᵥ x‖]

/-! ### The summed dissipation, Euclidean form -/

omit [DecidableEq ι] in
/-- The dissipation inequality summed along a trajectory, Euclidean: the terminal
energy against the initial energy and the input/output energies. -/
theorem terminal_dot_bound_of_ioss {A : Matrix ι ι ℝ}
    {C : Matrix κ ι ℝ} {G : Matrix ι σ ℝ} {V : (ι → ℝ) → ℝ}
    {a₁ a₂ a₃ c₁ c₂ : ℝ} (ha₃ : 0 ≤ a₃)
    (hbounds : ∀ x, a₁ * (x ⬝ᵥ x) ≤ V x ∧ V x ≤ a₂ * (x ⬝ᵥ x))
    (hdiss : ∀ x w, V (A *ᵥ x + G *ᵥ w) - V x
      ≤ -a₃ * (x ⬝ᵥ x) + c₁ * (w ⬝ᵥ w) + c₂ * ((C *ᵥ x) ⬝ᵥ (C *ᵥ x)))
    (x : ℕ → ι → ℝ) (w : ℕ → σ → ℝ)
    (hrec : ∀ k, x (k + 1) = A *ᵥ x k + G *ᵥ w k) (T : ℕ) :
    a₁ * (x T ⬝ᵥ x T)
      ≤ a₂ * (x 0 ⬝ᵥ x 0)
        + c₁ * ∑ k ∈ Finset.range T, (w k ⬝ᵥ w k)
        + c₂ * ∑ k ∈ Finset.range T, ((C *ᵥ x k) ⬝ᵥ (C *ᵥ x k)) := by
  have htel : ∀ N : ℕ, V (x N)
      ≤ V (x 0)
        + ∑ k ∈ Finset.range N,
            (c₁ * (w k ⬝ᵥ w k) + c₂ * ((C *ᵥ x k) ⬝ᵥ (C *ᵥ x k))) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hdiss_step := hdiss (x N) (w N)
      rw [← hrec N] at hdiss_step
      have ha3_drop : -a₃ * (x N ⬝ᵥ x N) ≤ 0 := by
        have : 0 ≤ x N ⬝ᵥ x N := dotProduct_self_star_nonneg (x N)
        nlinarith
      rw [Finset.sum_range_succ]
      linarith
  have hlow_T := (hbounds (x T)).1
  have hupper_0 := (hbounds (x 0)).2
  have htel_T := htel T
  have hsum_split : ∑ k ∈ Finset.range T,
      (c₁ * (w k ⬝ᵥ w k) + c₂ * ((C *ᵥ x k) ⬝ᵥ (C *ᵥ x k)))
      = c₁ * ∑ k ∈ Finset.range T, (w k ⬝ᵥ w k)
        + c₂ * ∑ k ∈ Finset.range T, ((C *ᵥ x k) ⬝ᵥ (C *ᵥ x k)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [hsum_split] at htel_T
  linarith

omit [DecidableEq ι] in
/-- **Summed IOSS bound, Euclidean**: the cumulative state energy against the
initial energy and the input/output energies. -/
theorem sum_dot_bound_of_ioss {A : Matrix ι ι ℝ}
    {C : Matrix κ ι ℝ} {G : Matrix ι σ ℝ} {V : (ι → ℝ) → ℝ}
    {a₃ c₁ c₂ : ℝ}
    (hV : ∀ x, 0 ≤ V x)
    (hdiss : ∀ x w, V (A *ᵥ x + G *ᵥ w) - V x
      ≤ -a₃ * (x ⬝ᵥ x) + c₁ * (w ⬝ᵥ w) + c₂ * ((C *ᵥ x) ⬝ᵥ (C *ᵥ x)))
    (x : ℕ → ι → ℝ) (w : ℕ → σ → ℝ)
    (hrec : ∀ k, x (k + 1) = A *ᵥ x k + G *ᵥ w k) (T : ℕ) :
    a₃ * ∑ k ∈ Finset.range T, (x k ⬝ᵥ x k)
      ≤ V (x 0)
        + c₁ * ∑ k ∈ Finset.range T, (w k ⬝ᵥ w k)
        + c₂ * ∑ k ∈ Finset.range T, ((C *ᵥ x k) ⬝ᵥ (C *ᵥ x k)) := by
  have htel : ∀ N : ℕ, V (x N)
      + a₃ * ∑ k ∈ Finset.range N, (x k ⬝ᵥ x k)
      ≤ V (x 0)
        + ∑ k ∈ Finset.range N,
            (c₁ * (w k ⬝ᵥ w k) + c₂ * ((C *ᵥ x k) ⬝ᵥ (C *ᵥ x k))) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hdiss_step := hdiss (x N) (w N)
      rw [← hrec N] at hdiss_step
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hmul_split : a₃ * (∑ k ∈ Finset.range N, (x k ⬝ᵥ x k) + x N ⬝ᵥ x N)
          = a₃ * ∑ k ∈ Finset.range N, (x k ⬝ᵥ x k) + a₃ * (x N ⬝ᵥ x N) := by
        ring
      rw [hmul_split]
      linarith
  have htel_T := htel T
  have hV_nonneg := hV (x T)
  have hsum_split : ∑ k ∈ Finset.range T,
      (c₁ * (w k ⬝ᵥ w k) + c₂ * ((C *ᵥ x k) ⬝ᵥ (C *ᵥ x k)))
      = c₁ * ∑ k ∈ Finset.range T, (w k ⬝ᵥ w k)
        + c₂ * ∑ k ∈ Finset.range T, ((C *ᵥ x k) ⬝ᵥ (C *ᵥ x k)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [hsum_split] at htel_T
  linarith

/-! ### The IOSS-Lyapunov function in Euclidean form

Over `ℝ`, `‖x‖₂² = x ⬝ᵥ x`; the Euclidean statement below follows from the
sup-norm form by norm equivalence
(`‖x‖∞² ≤ x ⬝ᵥ x ≤ |ι|·‖x‖∞²`). -/

omit [DecidableEq ι] in
/-- **The quadratic IOSS-Lyapunov function, Euclidean form**: detectability
yields `P > 0` and constants `a₁, a₂, a₃, c₁, c₂ > 0` with
`a₁‖x‖₂² ≤ x'Px ≤ a₂‖x‖₂²` and
`V(Ax+Gw) − V(x) ≤ −a₃‖x‖₂² + c₁‖w‖₂² + c₂‖Cx‖₂²` for `V(x) = x'Px`. -/
theorem IsDetectable.exists_ioss_lyapunov_dotProduct (A : Matrix ι ι ℝ) (C : Matrix κ ι ℝ)
    (G : Matrix ι σ ℝ)
    (hdet : IsDetectable (complexify A) (complexify C)) :
    ∃ (P : Matrix ι ι ℝ) (a₁ a₂ a₃ c₁ c₂ : ℝ),
      P.PosDef ∧ 0 < a₁ ∧ 0 < a₂ ∧ 0 < a₃ ∧ 0 < c₁ ∧ 0 < c₂ ∧
      (∀ x, a₁ * (x ⬝ᵥ x) ≤ quadForm P x ∧ quadForm P x ≤ a₂ * (x ⬝ᵥ x)) ∧
      (∀ x w, quadForm P (A *ᵥ x + G *ᵥ w) - quadForm P x
        ≤ -a₃ * (x ⬝ᵥ x) + c₁ * (w ⬝ᵥ w) + c₂ * ((C *ᵥ x) ⬝ᵥ (C *ᵥ x))) := by
  obtain ⟨P, a₁, a₂, a₃, c₁, c₂, hP, ha₁, ha₂, ha₃, hc₁, hc₂, hb, hd⟩ :=
    IsDetectable.exists_ioss_lyapunov A C G hdet
  set N : ℝ := (Fintype.card ι : ℝ) + 1 with hN
  have hN0 : 0 < N := by rw [hN]; positivity
  have hdot_le : ∀ x : ι → ℝ, x ⬝ᵥ x ≤ N * ‖x‖ ^ 2 := by
    intro x
    have habs_dot := abs_dotProduct_le_card_mul_norm_mul_norm x x
    have hle_abs : x ⬝ᵥ x ≤ |x ⬝ᵥ x| := le_abs_self _
    have hcard_le : (Fintype.card ι : ℝ) * ‖x‖ * ‖x‖ ≤ N * ‖x‖ ^ 2 := by
      rw [hN]
      nlinarith [norm_nonneg x]
    linarith
  refine ⟨P, a₁ / N, a₂, a₃ / N, c₁, c₂, hP, by positivity, ha₂,
    by positivity, hc₁, hc₂, fun x => ⟨?_, ?_⟩, fun x w => ?_⟩
  · -- a₁‖x‖∞² ≤ V and x⬝x ≤ N‖x‖∞²  ⇒  (a₁/N)(x⬝x) ≤ V
    have hlow_x := (hb x).1
    have hdot_x := hdot_le x
    rw [div_mul_eq_mul_div, div_le_iff₀ hN0]
    nlinarith [ha₁.le]
  · -- V ≤ a₂‖x‖∞² ≤ a₂ (x⬝x)
    have hupper_x := (hb x).2
    have hsq_norm := sq_norm_le_dotProduct_self x
    nlinarith [ha₂.le]
  · -- dissipation: rescale from sup-norm to Euclidean
    have hdiss_sup := hd x w
    have hdot_x := hdot_le x
    have hsq_w := sq_norm_le_dotProduct_self w
    have hsq_Cx := sq_norm_le_dotProduct_self (C *ᵥ x)
    have ha3_rescale : -a₃ * ‖x‖ ^ 2 ≤ -(a₃ / N) * (x ⬝ᵥ x) := by
      rw [neg_mul, neg_mul, neg_le_neg_iff, div_mul_eq_mul_div,
        div_le_iff₀ hN0]
      nlinarith [ha₃.le]
    nlinarith [hc₁.le, hc₂.le]

end LinearSystems
