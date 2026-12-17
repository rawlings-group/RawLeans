/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Limits of matrix products and transposes

The `Filter.Tendsto` forms of Mathlib's `Continuous.matrix_mul` and
`Continuous.matrix_transpose`, for sequences (or any filter) of rectangular
matrices. Sums and differences of convergent matrix sequences are Mathlib's
`Filter.Tendsto.add` and `Filter.Tendsto.sub`, and constants are
`tendsto_const_nhds`.
-/

open Filter Topology Matrix

variable {α R : Type*} {m n p : Type*} [TopologicalSpace R]

/-- Products of convergent matrix sequences converge to the product of the
limits. -/
theorem Filter.Tendsto.matrix_mul [Fintype n] [Mul R] [AddCommMonoid R] [ContinuousAdd R]
    [ContinuousMul R] {f : α → Matrix m n R} {g : α → Matrix n p R} {F : Filter α}
    {A : Matrix m n R} {B : Matrix n p R}
    (hf : Tendsto f F (𝓝 A)) (hg : Tendsto g F (𝓝 B)) :
    Tendsto (fun x => f x * g x) F (𝓝 (A * B)) :=
  ((continuous_fst.matrix_mul continuous_snd).tendsto (A, B)).comp (hf.prodMk_nhds hg)

/-- Transposes of a convergent matrix sequence converge to the transpose of
the limit. -/
theorem Filter.Tendsto.matrix_transpose {f : α → Matrix m n R} {F : Filter α}
    {A : Matrix m n R} (hf : Tendsto f F (𝓝 A)) :
    Tendsto (fun x => (f x)ᵀ) F (𝓝 Aᵀ) :=
  (continuous_id.matrix_transpose.tendsto A).comp hf

/-- A product of three matrix sequences, each convergent, converges to the
product of the limits. -/
example [Fintype n] {f : ℕ → Matrix m n ℝ} {g : ℕ → Matrix n n ℝ}
    {A : Matrix m n ℝ} {B : Matrix n n ℝ}
    (hf : Tendsto f atTop (𝓝 A)) (hg : Tendsto g atTop (𝓝 B)) :
    Tendsto (fun k => f k * g k * (f k)ᵀ) atTop (𝓝 (A * B * Aᵀ)) :=
  (hf.matrix_mul hg).matrix_mul hf.matrix_transpose
