import Mathlib
import RawLeans.Matrix.Pseudoinverse
set_option linter.style.header false

namespace Optimization

/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/

/-
Proposition 10 (`prop:saddle`, "Saddle-point theorem"), and the
Remark at eq:minmaxalso.

Existence of the inner max and min is a hypothesis here, not a conclusion: the
paper gets it from compactness of U, W (th:minimax), and prop:saddle is a
characterization given that existence.  So no topology is needed.
-/

variable {α β : Type*} {V : α → β → ℝ} {U : Set α} {W : Set β} {oV : α → ℝ} {uV : β → ℝ}

/-- `oV u = max_{w ∈ W} V(u,w)` and `uV w = min_{u ∈ U} V(u,w)`, both attained.
This is the paper's (eq:inneropt). -/
structure InnerOpt (V : α → β → ℝ) (U : Set α) (W : Set β) (oV : α → ℝ) (uV : β → ℝ) :
    Prop where
  oV_ub : ∀ u ∈ U, ∀ w ∈ W, V u w ≤ oV u
  oV_attained : ∀ u ∈ U, ∃ w ∈ W, oV u = V u w
  uV_lb : ∀ w ∈ W, ∀ u ∈ U, uV w ≤ V u w
  uV_attained : ∀ w ∈ W, ∃ u ∈ U, uV w = V u w

/-- The saddle-point inequalities (eq:saddle). -/
def IsSaddle (V : α → β → ℝ) (U : Set α) (W : Set β) (us : α) (ws : β) : Prop :=
  (∀ w ∈ W, V us w ≤ V us ws) ∧ (∀ u ∈ U, V us ws ≤ V u ws)

/-- **Weak duality**, `max_w min_u V ≤ min_u max_w V`, in pointwise form. -/
theorem weak_duality (h : InnerOpt V U W oV uV) (u : α) (hu : u ∈ U) (w : β) (hw : w ∈ W) :
    uV w ≤ oV u :=
  le_trans (h.uV_lb w hw u hu) (h.oV_ub u hu w hw)

/-- **Proposition 10.**  `(us, ws)` is a saddle point iff strong duality holds
at it.  Note the right-hand side is just `oV us = uV ws`: the two `arg` clauses
of eq:minmaxdual are consequences, not extra hypotheses (see below). -/
theorem saddle_iff (h : InnerOpt V U W oV uV) {us : α} {ws : β} (hus : us ∈ U) (hws : ws ∈ W) :
    IsSaddle V U W us ws ↔ oV us = uV ws := by
  constructor
  · rintro ⟨hleft, hright⟩
    -- `oV us = V us ws`
    obtain ⟨w', hw', hw'eq⟩ := h.oV_attained us hus
    have h1 : oV us = V us ws := le_antisymm (hw'eq ▸ hleft w' hw') (h.oV_ub us hus ws hws)
    -- `uV ws = V us ws`
    obtain ⟨u', hu', hu'eq⟩ := h.uV_attained ws hws
    have h2 : uV ws = V us ws := le_antisymm (h.uV_lb ws hws us hus) (hu'eq ▸ hright u' hu')
    rw [h1, h2]
  · intro hsd
    refine ⟨fun w hw => ?_, fun u hu => ?_⟩
    · calc V us w ≤ oV us := h.oV_ub us hus w hw
        _ = uV ws := hsd
        _ ≤ V us ws := h.uV_lb ws hws us hus
    · calc V us ws ≤ oV us := h.oV_ub us hus ws hws
        _ = uV ws := hsd
        _ ≤ V u ws := h.uV_lb ws hws u hu

/-- The common value is `V(us,ws)`: the `= V(u*,w*)` of eq:minmaxdual. -/
theorem saddle_value (h : InnerOpt V U W oV uV) {us : α} {ws : β} (hus : us ∈ U) (hws : ws ∈ W)
    (hs : IsSaddle V U W us ws) : oV us = V us ws ∧ uV ws = V us ws := by
  obtain ⟨w', hw', hw'eq⟩ := h.oV_attained us hus
  obtain ⟨u', hu', hu'eq⟩ := h.uV_attained ws hws
  exact ⟨le_antisymm (hw'eq ▸ hs.1 w' hw') (h.oV_ub us hus ws hws),
    le_antisymm (h.uV_lb ws hws us hus) (hu'eq ▸ hs.2 u' hu')⟩

/-- `us` minimizes `oV` over `U`: the first `arg` clause of eq:minmaxdual. -/
theorem saddle_argmin (h : InnerOpt V U W oV uV) {us : α} {ws : β} (hws : ws ∈ W)
    (hsd : oV us = uV ws) : ∀ u ∈ U, oV us ≤ oV u :=
  fun u hu => hsd ▸ weak_duality h u hu ws hws

/-- `ws` maximizes `uV` over `W`: the second `arg` clause of eq:minmaxdual. -/
theorem saddle_argmax (h : InnerOpt V U W oV uV) {us : α} {ws : β} (hus : us ∈ U)
    (hsd : oV us = uV ws) : ∀ w ∈ W, uV w ≤ uV ws :=
  fun w hw => hsd ▸ weak_duality h us hus w hw

/-! ### Proposition 10 part 1, with no attainment hypothesis

Everything above assumes `InnerOpt`, which is the paper's part 2.  Part 1 --- a
saddle point gives strong duality --- needs none of it, and that is the whole
point of the split made 2026-09-03: three consumers wanted this direction where
the inner optimizations are NOT attained (`lem:Lquad` over `ℝⁿ × ℝ`, part 3 of
`prop:SPalt` over the full spaces, and `papers/tvkf`'s `fact:saddle`), so each
had re-derived it inline rather than cite a proposition that did not apply.

Stated with bounds rather than `⨆`/`⨅` so it says something without a topology
or the extended reals: `V us ws` is an upper bound for `V · ws` on `U`, a lower
bound for `V us ·` on `W`, and is attained at `(us, ws)`, which is exactly
"the outer optimizations are attained at `us` and `ws` with common value
`V us ws`". -/
theorem saddle_strong_duality {us : α} {ws : β} (hus : us ∈ U) (hws : ws ∈ W)
    (hsad : IsSaddle V U W us ws) :
    (∀ w ∈ W, V us w ≤ V us ws) ∧ (∀ u ∈ U, V us ws ≤ V u ws)
    ∧ (∀ u ∈ U, ∀ mu : ℝ, (∀ w ∈ W, V u w ≤ mu) → V us ws ≤ mu)
    ∧ (∀ w ∈ W, ∀ mw : ℝ, (∀ u ∈ U, mw ≤ V u w) → mw ≤ V us ws) :=
  ⟨hsad.1, hsad.2,
   -- `min_u max_w V ≥ V us ws`: any upper bound for `V u ·` on `W` dominates
   -- `V u ws`, which dominates `V us ws` by the second saddle inequality
   fun u hu mu hmu => le_trans (hsad.2 u hu) (hmu ws hws),
   -- and dually
   fun w hw mw hmw => le_trans (hmw us hus) (hsad.1 w hw)⟩

/-- The common value, in the form the note writes it: the outer minimization is
attained at `us` and the outer maximization at `ws`, both equal to `V us ws`.
This is `saddle_strong_duality` read against an `InnerOpt`, and unlike
`saddle_value` it derives the attainment rather than assuming it. -/
theorem saddle_outer_attained {us : α} {ws : β} (hus : us ∈ U) (hws : ws ∈ W)
    (hsad : IsSaddle V U W us ws) (u : α) (hu : u ∈ U) (w : β) (hw : w ∈ W) :
    V us w ≤ V us ws ∧ V us ws ≤ V u ws :=
  ⟨hsad.1 w hw, hsad.2 u hu⟩

end Optimization
