/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings, Titus Quah
-/
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Order.Chebyshev
import RawLeans.Matrix.Complexify
import RawLeans.Matrix.EuclideanNorm

/-!
# Gramian growth by Cayley–Hamilton

If every eigenvalue of `B` lies on or outside the unit circle, the sampled
Gramian of every orbit grows linearly:
`(2ⁿn)⁻² · T · ‖v‖² ≤ Σ_{k<T} ‖Bᵏv‖²` for `T ≥ 1` (`LinearSystems.gramian_growth_complex`,
`LinearSystems.gramian_growth_real`, and the existential form
`LinearSystems.gramian_growth`). The proof is the Cayley–Hamilton argument of
Rawlings, Quah and Müller (2026), with no spectral decomposition:

* `h := ⌊(T−1)/n⌋`, `φ_λ(s) := (h+1)⁻¹ Σ_{j≤h} λ⁻ʲ sʲ` (`CayleyHamilton.phi`), and
  `q_i := φ_{λ_i} Π_{l<i} (1 − φ_{λ_l})` (`CayleyHamilton.qPoly`), over the
  eigenvalues of `B` listed with multiplicity;
* the sum telescopes to `1 − Π_i (1 − φ_{λ_i})` (`CayleyHamilton.sum_qPoly`);
  each factor `1 − φ_{λ_i}` vanishes at `λ_i`, so the product is a multiple of
  the characteristic polynomial, and Cayley–Hamilton gives `Σ q_i(B) = I`
  (`CayleyHamilton.aeval_sum_qPoly`);
* the coefficients of `φ_λ` have modulus `≤ 1/(h+1)` and the coefficient moduli
  of `1 − φ_λ` sum to `≤ 2`, so each coefficient of `Σ q_i` has modulus
  `≤ 2ⁿ/(h+1) ≤ 2ⁿn/T`, and `Σ q_i` has degree `≤ nh ≤ T−1`
  (`CayleyHamilton.norm_coeff_sum_qPoly_le`);
* applying `Σ q_i(B) = I` to `v`, the triangle inequality and Cauchy–Schwarz
  give the bound.

`CayleyHamilton.coeffL1 p` is the sum of the coefficient moduli of `p`; its
submultiplicativity (`CayleyHamilton.coeffL1_mul_le`) bounds the coefficients
of the products.
-/

namespace LinearSystems

open Matrix

namespace CayleyHamilton

open Finset Polynomial

/-! ### The sum of the coefficient moduli -/

/-- The sum of the coefficient moduli of a complex polynomial. -/
noncomputable def coeffL1 (p : ℂ[X]) : ℝ := ∑ k ∈ p.support, ‖p.coeff k‖

lemma coeffL1_nonneg (p : ℂ[X]) : 0 ≤ coeffL1 p :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- `coeffL1` may be summed over any finite set containing the support. -/
lemma coeffL1_eq_of_support_subset {p : ℂ[X]} {s : Finset ℕ} (hs : p.support ⊆ s) :
    coeffL1 p = ∑ k ∈ s, ‖p.coeff k‖ := by
  unfold coeffL1
  refine Finset.sum_subset hs fun k _ hk => ?_
  rw [notMem_support_iff.mp hk, norm_zero]

/-- Any partial sum of coefficient moduli is at most `coeffL1`. -/
lemma sum_norm_coeff_le_coeffL1 (p : ℂ[X]) (s : Finset ℕ) :
    ∑ k ∈ s, ‖p.coeff k‖ ≤ coeffL1 p := by
  rw [coeffL1_eq_of_support_subset (Finset.subset_union_right (s₁ := s))]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    fun _ _ _ => norm_nonneg _

lemma coeffL1_add_le (p q : ℂ[X]) : coeffL1 (p + q) ≤ coeffL1 p + coeffL1 q := by
  classical
  have hsub : (p + q).support ⊆ p.support ∪ q.support := support_add
  rw [coeffL1_eq_of_support_subset hsub,
    coeffL1_eq_of_support_subset (Finset.subset_union_left (s₂ := q.support)),
    coeffL1_eq_of_support_subset (Finset.subset_union_right (s₁ := p.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => by rw [coeff_add]; exact norm_add_le _ _

lemma coeffL1_neg (p : ℂ[X]) : coeffL1 (-p) = coeffL1 p := by
  simp [coeffL1, support_neg]

lemma coeffL1_sub_le (p q : ℂ[X]) : coeffL1 (p - q) ≤ coeffL1 p + coeffL1 q := by
  rw [sub_eq_add_neg, ← coeffL1_neg q]
  exact coeffL1_add_le _ _

lemma coeffL1_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) :
    coeffL1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffL1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffL1]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (coeffL1_add_le _ _).trans (add_le_add le_rfl ih)

lemma coeffL1_monomial (n : ℕ) (c : ℂ) : coeffL1 (monomial n c) = ‖c‖ := by
  classical
  rw [coeffL1_eq_of_support_subset (support_monomial_subset n c), Finset.sum_singleton,
    coeff_monomial_same]

lemma coeffL1_one : coeffL1 1 = 1 := by
  rw [← monomial_zero_one, coeffL1_monomial, norm_one]

/-- **Submultiplicativity**: each coefficient of `pq` is a sum of products of a
coefficient of `p` and one of `q`. -/
lemma coeffL1_mul_le (p q : ℂ[X]) : coeffL1 (p * q) ≤ coeffL1 p * coeffL1 q := by
  rw [mul_eq_sum_sum]
  refine (coeffL1_sum_le _ _).trans ?_
  rw [coeffL1, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (coeffL1_sum_le _ _).trans ?_
  rw [coeffL1, Finset.mul_sum]
  refine le_of_eq (Finset.sum_congr rfl fun j _ => ?_)
  rw [coeffL1_monomial, norm_mul]

/-- A product of polynomials whose coefficient moduli each sum to at most `c`
has coefficient moduli summing to at most `c ^ length`. -/
lemma coeffL1_list_prod_le (L : List ℂ[X]) {c : ℝ} (h : ∀ p ∈ L, coeffL1 p ≤ c) :
    coeffL1 L.prod ≤ c ^ L.length := by
  induction L with
  | nil => simp [coeffL1_one]
  | cons p L ih =>
    rw [List.prod_cons, List.length_cons, pow_succ']
    have hp := h p List.mem_cons_self
    have hL := ih fun r hr => h r (List.mem_cons_of_mem _ hr)
    exact (coeffL1_mul_le _ _).trans
      (mul_le_mul hp hL (coeffL1_nonneg _) ((coeffL1_nonneg p).trans hp))

/-- A coefficient of `fg` is at most a bound on the coefficients of `f` times
the sum of the coefficient moduli of `g`. -/
lemma norm_coeff_mul_le (f g : ℂ[X]) {M : ℝ} (hM : ∀ j, ‖f.coeff j‖ ≤ M) (k : ℕ) :
    ‖(f * g).coeff k‖ ≤ M * coeffL1 g := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  rw [coeff_mul]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ x ∈ antidiagonal k, ‖f.coeff x.1 * g.coeff x.2‖
      ≤ ∑ x ∈ antidiagonal k, M * ‖g.coeff x.2‖ :=
        Finset.sum_le_sum fun x _ => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
    _ = M * ∑ j ∈ (antidiagonal k).image Prod.snd, ‖g.coeff j‖ := by
        rw [Finset.mul_sum, Finset.sum_image]
        intro x hx y hy hxy
        rw [Finset.mem_coe, mem_antidiagonal] at hx hy
        exact Prod.ext (by omega) hxy
    _ ≤ M * coeffL1 g :=
        mul_le_mul_of_nonneg_left (sum_norm_coeff_le_coeffL1 _ _) hM0

/-! ### The polynomials `φ_λ` and `q_i` -/

/-- `φ_λ(s) = (h+1)⁻¹ Σ_{j=0}^{h} λ⁻ʲ sʲ`. -/
noncomputable def phi (h : ℕ) (lam : ℂ) : ℂ[X] :=
  ∑ j ∈ range (h + 1), C (((h : ℂ) + 1)⁻¹ * lam⁻¹ ^ j) * X ^ j

lemma coeff_phi (h : ℕ) (lam : ℂ) (k : ℕ) :
    (phi h lam).coeff k = if k ∈ range (h + 1) then ((h : ℂ) + 1)⁻¹ * lam⁻¹ ^ k else 0 := by
  simp only [phi, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]

lemma natDegree_phi_le (h : ℕ) (lam : ℂ) : (phi h lam).natDegree ≤ h :=
  natDegree_sum_le_of_forall_le _ _ fun _j hj =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (mem_range.mp hj))

/-- The coefficients of `φ_λ` have modulus at most `1/(h+1)`, because `|λ| ≥ 1`. -/
lemma norm_coeff_phi_le (h : ℕ) {lam : ℂ} (hlam : 1 ≤ ‖lam‖) (k : ℕ) :
    ‖(phi h lam).coeff k‖ ≤ ((h : ℝ) + 1)⁻¹ := by
  have hh : (0 : ℝ) < (h : ℝ) + 1 := by positivity
  rw [coeff_phi]
  split_ifs
  · rw [norm_mul, norm_pow, norm_inv, norm_inv]
    have hcast : ‖(h : ℂ) + 1‖ = (h : ℝ) + 1 := by
      rw [show (h : ℂ) + 1 = ((h + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
      push_cast; ring
    rw [hcast]
    have hpow : ‖lam‖⁻¹ ^ k ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hlam)
    calc ((h : ℝ) + 1)⁻¹ * ‖lam‖⁻¹ ^ k ≤ ((h : ℝ) + 1)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = ((h : ℝ) + 1)⁻¹ := mul_one _
  · rw [norm_zero]; positivity

lemma coeffL1_phi_le (h : ℕ) {lam : ℂ} (hlam : 1 ≤ ‖lam‖) : coeffL1 (phi h lam) ≤ 1 := by
  have hsupp : (phi h lam).support ⊆ range (h + 1) := by
    intro k hk
    by_contra hkr
    exact mem_support_iff.mp hk (by rw [coeff_phi, if_neg hkr])
  rw [coeffL1_eq_of_support_subset hsupp]
  have hh : (0 : ℝ) < (h : ℝ) + 1 := by positivity
  calc ∑ k ∈ range (h + 1), ‖(phi h lam).coeff k‖
      ≤ ∑ _k ∈ range (h + 1), ((h : ℝ) + 1)⁻¹ :=
        Finset.sum_le_sum fun k _ => norm_coeff_phi_le h hlam k
    _ = 1 := by
        rw [Finset.sum_const, card_range, nsmul_eq_mul]
        push_cast
        field_simp

/-- `φ_λ(λ) = 1`. -/
lemma eval_phi_self (h : ℕ) {lam : ℂ} (hlam : lam ≠ 0) : (phi h lam).eval lam = 1 := by
  simp only [phi, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  have hterm : ∀ j ∈ range (h + 1), ((h : ℂ) + 1)⁻¹ * lam⁻¹ ^ j * lam ^ j = ((h : ℂ) + 1)⁻¹ :=
    fun j _ => by rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hlam, one_pow, mul_one]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_range, nsmul_eq_mul]
  push_cast
  have : (h : ℂ) + 1 ≠ 0 := by
    rw [show (h : ℂ) + 1 = ((h + 1 : ℕ) : ℂ) by push_cast; ring]; exact_mod_cast Nat.succ_ne_zero h
  field_simp

/-- The coefficient moduli of `1 − φ_λ` sum to at most `2`. -/
lemma coeffL1_one_sub_phi_le (h : ℕ) {lam : ℂ} (hlam : 1 ≤ ‖lam‖) :
    coeffL1 (1 - phi h lam) ≤ 2 := by
  have := coeffL1_sub_le 1 (phi h lam)
  rw [coeffL1_one] at this
  linarith [coeffL1_phi_le h hlam]

lemma natDegree_one_sub_phi_le (h : ℕ) (lam : ℂ) : (1 - phi h lam).natDegree ≤ h :=
  (natDegree_sub_le _ _).trans (max_le (by simp) (natDegree_phi_le h lam))

/-- The partial products `Π_{l<i} (1 − φ_{λ_l})`, over the first `i` eigenvalues of
the list `L`. -/
noncomputable def partProd (h : ℕ) (L : List ℂ) (i : ℕ) : ℂ[X] :=
  ((L.take i).map fun μ => 1 - phi h μ).prod

/-- `q_i = φ_{λ_i} Π_{l<i}(1 − φ_{λ_l})` (indexed from `0`). -/
noncomputable def qPoly (h : ℕ) (L : List ℂ) (i : ℕ) : ℂ[X] :=
  phi h (L.getD i 0) * partProd h L i

/-- `q_i` is the difference of consecutive partial products. -/
lemma qPoly_eq_sub (h : ℕ) (L : List ℂ) {i : ℕ} (hi : i < L.length) :
    qPoly h L i = partProd h L i - partProd h L (i + 1) := by
  unfold qPoly partProd
  rw [List.take_add_one, List.getElem?_eq_getElem hi, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, Option.getD_some]
  simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil,
    List.prod_append, List.prod_cons, List.prod_nil, mul_one]
  ring

/-- **The telescoping sum**: `Σ_i q_i = 1 − Π_i (1 − φ_{λ_i})`. -/
lemma sum_qPoly (h : ℕ) (L : List ℂ) :
    ∑ i ∈ range L.length, qPoly h L i = 1 - (L.map fun μ => 1 - phi h μ).prod := by
  rw [Finset.sum_congr rfl fun i hi => qPoly_eq_sub h L (mem_range.mp hi),
    Finset.sum_range_sub']
  simp [partProd]

lemma natDegree_partProd_le (h : ℕ) (L : List ℂ) (i : ℕ) :
    (partProd h L i).natDegree ≤ i * h := by
  unfold partProd
  refine (natDegree_list_prod_le _).trans ?_
  have hsum := List.sum_le_card_nsmul
    (List.map natDegree (List.map (fun μ => 1 - phi h μ) (L.take i))) h
    (by
      intro d hd
      simp only [List.map_map, List.mem_map, Function.comp_apply] at hd
      obtain ⟨μ, _, rfl⟩ := hd
      exact natDegree_one_sub_phi_le h μ)
  refine hsum.trans ?_
  simp only [List.length_map, List.length_take, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (min_le_left _ _)

/-- `deg q_i ≤ (i+1)h`. -/
lemma natDegree_qPoly_le (h : ℕ) (L : List ℂ) (i : ℕ) :
    (qPoly h L i).natDegree ≤ (i + 1) * h := by
  unfold qPoly
  refine (natDegree_mul_le).trans ?_
  have := natDegree_phi_le h (L.getD i 0)
  have := natDegree_partProd_le h L i
  nlinarith

/-- Each coefficient of `q_i` has modulus at most `2^i/(h+1)`: bound the
coefficient from `φ_{λ_i}` by `1/(h+1)` and sum over the choices from the other
factors. -/
lemma norm_coeff_qPoly_le (h : ℕ) (L : List ℂ) (hL : ∀ μ ∈ L, 1 ≤ ‖μ‖) {i : ℕ}
    (hi : i < L.length) (k : ℕ) :
    ‖(qPoly h L i).coeff k‖ ≤ ((h : ℝ) + 1)⁻¹ * 2 ^ i := by
  have hlam : 1 ≤ ‖L.getD i 0‖ := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact hL _ (List.getElem_mem hi)
  refine (norm_coeff_mul_le _ _ (norm_coeff_phi_le h hlam) k).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hprod := coeffL1_list_prod_le ((L.take i).map fun μ => 1 - phi h μ) (c := 2)
    (by
      intro p hp
      obtain ⟨μ, hμ, rfl⟩ := List.mem_map.mp hp
      exact coeffL1_one_sub_phi_le h (hL μ (List.mem_of_mem_take hμ)))
  refine hprod.trans ?_
  simp only [List.length_map, List.length_take]
  exact pow_le_pow_right₀ (by norm_num) (min_le_left _ _)

/-- Coefficients of `Σ q_i`: `|c_k| ≤ Σ_i 2^i/(h+1) ≤ 2ⁿ/(h+1)`. -/
lemma norm_coeff_sum_qPoly_le (h : ℕ) (L : List ℂ) (hL : ∀ μ ∈ L, 1 ≤ ‖μ‖) (k : ℕ) :
    ‖(∑ i ∈ range L.length, qPoly h L i).coeff k‖ ≤ ((h : ℝ) + 1)⁻¹ * 2 ^ L.length := by
  rw [finsetSum_coeff]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i ∈ range L.length, ‖(qPoly h L i).coeff k‖
      ≤ ∑ i ∈ range L.length, ((h : ℝ) + 1)⁻¹ * 2 ^ i :=
        Finset.sum_le_sum fun i hi => norm_coeff_qPoly_le h L hL (mem_range.mp hi) k
    _ = ((h : ℝ) + 1)⁻¹ * ∑ i ∈ range L.length, (2 : ℝ) ^ i := by rw [Finset.mul_sum]
    _ ≤ ((h : ℝ) + 1)⁻¹ * 2 ^ L.length := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hgeom : ∀ m : ℕ, ∑ i ∈ range m, (2 : ℝ) ^ i ≤ 2 ^ m := by
          intro m
          induction m with
          | zero => simp
          | succ m ih => rw [Finset.sum_range_succ, pow_succ]; linarith
        exact hgeom _

/-- `Σ q_i` has degree at most `nh`. -/
lemma natDegree_sum_qPoly_le (h : ℕ) (L : List ℂ) :
    (∑ i ∈ range L.length, qPoly h L i).natDegree ≤ L.length * h :=
  natDegree_sum_le_of_forall_le _ _ fun i hi =>
    (natDegree_qPoly_le h L i).trans (Nat.mul_le_mul_right _ (mem_range.mp hi))

/-! ### Cayley–Hamilton: `Σ q_i(B) = I` -/

/-- The eigenvalues of `B`, listed with multiplicity. -/
noncomputable def eigList {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) : List ℂ :=
  B.charpoly.roots.toList

lemma eigList_length {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) : (eigList B).length = n := by
  rw [eigList, Multiset.length_toList, IsAlgClosed.card_roots_eq_natDegree,
    charpoly_natDegree_eq_dim, Fintype.card_fin]

lemma mem_eigList {n : ℕ} {B : Matrix (Fin n) (Fin n) ℂ} {μ : ℂ} (hμ : μ ∈ eigList B) :
    μ ∈ spectrum ℂ B := by
  rw [eigList, Multiset.mem_toList, mem_roots (charpoly_monic B).ne_zero] at hμ
  exact mem_spectrum_iff_isRoot_charpoly.mpr hμ

/-- `χ(s) = Π_i (s − λ_i)`. -/
lemma prod_eigList {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) :
    ((eigList B).map fun μ => X - C μ).prod = B.charpoly := by
  have h := prod_multiset_X_sub_C_of_monic_of_roots_card_eq (charpoly_monic B)
    IsAlgClosed.card_roots_eq_natDegree
  rw [← h, eigList, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]

/-- **Cayley–Hamilton** in product form: with the eigenvalues `λ_1, …, λ_n` of
`B` listed with multiplicity and `χ(s) = Π_i (s − λ_i)`, `χ(B) = 0`
(Mathlib's `Matrix.aeval_self_charpoly`). -/
theorem cayley_hamilton {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) :
    aeval B ((eigList B).map fun μ => X - C μ).prod = 0 := by
  rw [prod_eigList, aeval_self_charpoly]

/-- **`Σ q_i(B) = I`**: each `1 − φ_{λ_i}` vanishes at `λ_i`, so
`Π_i (1 − φ_{λ_i})` is a polynomial multiple of `χ`, and Cayley–Hamilton
kills it at `B`. -/
lemma aeval_sum_qPoly {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (hB : ∀ μ ∈ spectrum ℂ B, 1 ≤ ‖μ‖)
    (h : ℕ) :
    aeval B (∑ i ∈ range (eigList B).length, qPoly h (eigList B) i) = 1 := by
  set L := eigList B
  have hdiv : ∀ μ ∈ L, (X - C μ) * ((1 - phi h μ) /ₘ (X - C μ)) = 1 - phi h μ := by
    intro μ hμ
    refine mul_divByMonic_eq_iff_isRoot.mpr ?_
    have hμ0 : μ ≠ 0 := by
      intro h0; have := hB μ (mem_eigList hμ); rw [h0, norm_zero] at this; linarith
    simp [IsRoot, eval_phi_self h hμ0]
  -- `Π_i (1 − φ_{λ_i}) = χ · Π_i r_i`
  have hprod : (L.map fun μ => 1 - phi h μ).prod
      = (L.map fun μ => X - C μ).prod * (L.map fun μ => (1 - phi h μ) /ₘ (X - C μ)).prod := by
    rw [← List.prod_map_mul]
    exact congrArg List.prod (List.map_congr_left fun μ hμ => (hdiv μ hμ).symm)
  rw [sum_qPoly, map_sub, map_one, hprod, map_mul, cayley_hamilton, zero_mul, sub_zero]

/-! ### The norm estimate -/

/-- The triangle inequality for `cnorm₂` over a weighted finite sum. -/
lemma cnorm₂_sum_smul_le {ι : Type*} {n : ℕ} (s : Finset ι) (c : ι → ℂ) (x : ι → Fin n → ℂ) :
    cnorm₂ (∑ k ∈ s, c k • x k) ≤ ∑ k ∈ s, ‖c k‖ * cnorm₂ (x k) := by
  unfold cnorm₂
  rw [map_sum]
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
  rw [map_smul, norm_smul]

end CayleyHamilton

open Finset Polynomial CayleyHamilton

/-- The constant `(2ⁿn)⁻²` of the Cayley–Hamilton Gramian bound. -/
noncomputable def gramianConst (n : ℕ) : ℝ := (((2 : ℝ) ^ n * n) ^ 2)⁻¹

/-- **Gramian growth for a complex matrix**: if every eigenvalue of `B` has
`|λ| ≥ 1`, then `(2ⁿn)⁻² · T · ‖v‖² ≤ Σ_{k<T} ‖Bᵏv‖²` for `T ≥ 1`. -/
theorem gramian_growth_complex {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ)
    (hB : ∀ μ ∈ spectrum ℂ B, 1 ≤ ‖μ‖) (v : Fin n → ℂ) (T : ℕ) (hT : 1 ≤ T) :
    gramianConst n * T * cnorm₂ v ^ 2 ≤ ∑ k ∈ range T, cnorm₂ (B ^ k *ᵥ v) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hv : v = 0 := funext fun i => i.elim0
    subst hv
    have : cnorm₂ (0 : Fin 0 → ℂ) = 0 := by simp [cnorm₂]
    rw [this]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- `h := ⌊(T−1)/n⌋`, so `nh ≤ T−1` and `T ≤ n(h+1)`
  set h := (T - 1) / n with hh
  have hnh : n * h ≤ T - 1 := Nat.mul_div_le (T - 1) n
  have hTle : T ≤ n * (h + 1) := by
    have := Nat.lt_mul_div_succ (T - 1) hn
    rw [← hh] at this
    omega
  set L := eigList B
  have hLlen : L.length = n := eigList_length B
  have hL : ∀ μ ∈ L, 1 ≤ ‖μ‖ := fun μ hμ => hB μ (mem_eigList hμ)
  set R := ∑ i ∈ range L.length, qPoly h L i with hR
  -- `Σ q_i(B) = I`, of degree `≤ nh < T`
  have hRB : aeval B R = 1 := aeval_sum_qPoly B hB h
  have hdeg : R.natDegree < T := by
    have h1 : R.natDegree ≤ L.length * h := natDegree_sum_qPoly_le h L
    rw [hLlen] at h1
    omega
  -- `|c_k| ≤ 2ⁿn/T`
  set K : ℝ := (2 : ℝ) ^ n * n with hK
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hKpos : 0 < K := by positivity
  have hcoef : ∀ k, ‖R.coeff k‖ ≤ K / T := by
    intro k
    refine (norm_coeff_sum_qPoly_le h L hL k).trans ?_
    rw [hLlen, hK]
    have hTle' : (T : ℝ) ≤ n * ((h : ℝ) + 1) := by exact_mod_cast hTle
    have hh1 : (0 : ℝ) < (h : ℝ) + 1 := by positivity
    rw [div_eq_mul_inv, mul_comm ((h : ℝ) + 1)⁻¹, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [inv_eq_one_div, div_le_iff₀ hh1, mul_comm, ← mul_assoc, ← div_eq_mul_inv,
      le_div_iff₀ hTpos, one_mul, mul_comm]
    exact hTle'
  -- `‖v‖ = ‖Σ c_k Bᵏv‖ ≤ (2ⁿn/T) Σ ‖Bᵏv‖`
  have hv_eq : v = ∑ k ∈ range T, R.coeff k • (B ^ k *ᵥ v) := by
    have h1 : aeval B R *ᵥ v = v := by rw [hRB, one_mulVec]
    calc v = aeval B R *ᵥ v := h1.symm
      _ = ∑ k ∈ range T, R.coeff k • (B ^ k *ᵥ v) := by
          rw [aeval_eq_sum_range' hdeg, sum_mulVec]
          exact Finset.sum_congr rfl fun k _ => smul_mulVec _ _ _
  set S1 := ∑ k ∈ range T, cnorm₂ (B ^ k *ᵥ v)
  set S2 := ∑ k ∈ range T, cnorm₂ (B ^ k *ᵥ v) ^ 2
  have htri : cnorm₂ v ≤ K / T * S1 := by
    conv_lhs => rw [hv_eq]
    refine (cnorm₂_sum_smul_le _ _ _).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_right (hcoef k) (cnorm₂_nonneg _)
  -- Cauchy–Schwarz: `S1² ≤ T·S2`
  have hcs : S1 ^ 2 ≤ T * S2 := by
    have := sq_sum_le_card_mul_sum_sq (s := range T) (f := fun k => cnorm₂ (B ^ k *ᵥ v))
    rwa [card_range] at this
  -- square and rearrange
  have hsq : cnorm₂ v ^ 2 ≤ (K / T) ^ 2 * S1 ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (cnorm₂_nonneg _) htri 2
  have hfin : T * cnorm₂ v ^ 2 ≤ K ^ 2 * S2 := by
    have h2 : (K / T) ^ 2 * S1 ^ 2 ≤ (K / T) ^ 2 * (T * S2) :=
      mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    have h3 : (K / T) ^ 2 * (T * S2) = K ^ 2 * S2 / T := by field_simp
    have h4 := hsq.trans (h2.trans h3.le)
    rwa [le_div_iff₀ hTpos, mul_comm] at h4
  unfold gramianConst
  rw [← hK, mul_assoc, inv_mul_le_iff₀ (by positivity)]
  exact hfin

/-- The Euclidean norm of a complexified real vector is its real Euclidean
norm. -/
lemma cnorm₂_complexifyVec {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    cnorm₂ (complexifyVec x) = norm₂ x := by
  have hsq : cnorm₂ (complexifyVec x) ^ 2 = norm₂ x ^ 2 := by
    rw [cnorm₂_sq, norm₂_sq, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [complexifyVec_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, sq]
  exact (sq_eq_sq₀ (cnorm₂_nonneg _) (norm₂_nonneg _)).mp hsq

/-- **Gramian growth for a real matrix**, with the eigenvalue condition on `B`
viewed as a complex matrix: `(2ⁿn)⁻² · T · ‖v‖₂² ≤ Σ_{k<T} ‖Bᵏv‖₂²` for
`T ≥ 1`. -/
theorem gramian_growth_real {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : ∀ μ ∈ spectrum ℂ (complexify B), 1 ≤ ‖μ‖) (v : Fin n → ℝ) (T : ℕ) (hT : 1 ≤ T) :
    gramianConst n * T * norm₂ v ^ 2 ≤ ∑ k ∈ range T, norm₂ (B ^ k *ᵥ v) ^ 2 := by
  have h := gramian_growth_complex (complexify B) hB (complexifyVec v) T hT
  rw [cnorm₂_complexifyVec] at h
  refine h.trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
  rw [← complexify_pow, complexify_mulVec, cnorm₂_complexifyVec]

/-- **Gramian growth**: if every eigenvalue of `B` satisfies `|λ| ≥ 1`, the
sampled Gramian grows linearly, `c · T · ‖v‖₂² ≤ Σ_{k<T} ‖Bᵏv‖₂²` with `c > 0`;
for `n ≥ 1` the witness is `(2ⁿn)⁻²` (`gramian_growth_real`). -/
theorem gramian_growth {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : ∀ μ ∈ spectrum ℂ (complexify B), 1 ≤ ‖μ‖) :
    ∃ c : ℝ, 0 < c ∧ ∀ (v : Fin n → ℝ) (T : ℕ), 1 ≤ T →
      c * T * norm₂ v ^ 2 ≤ ∑ k ∈ Finset.range T, norm₂ (B ^ k *ᵥ v) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, one_pos, fun v T _ => ?_⟩
    rw [show v = 0 from funext fun i => i.elim0, norm₂_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · exact ⟨gramianConst n, by unfold gramianConst; positivity, gramian_growth_real B hB⟩

/-- A non-vacuous instance: the identity has every eigenvalue on the unit
circle, and its Gramian is `T · I`. -/
example : ∃ c : ℝ, 0 < c ∧ ∀ (v : Fin 2 → ℝ) (T : ℕ), 1 ≤ T →
    c * T * norm₂ v ^ 2 ≤ ∑ k ∈ Finset.range T, norm₂ ((1 : Matrix (Fin 2) (Fin 2) ℝ) ^ k *ᵥ v) ^ 2 :=
  gramian_growth 1 fun μ hμ => by
    rw [complexify_one, spectrum.one_eq] at hμ
    simp_all

end LinearSystems
