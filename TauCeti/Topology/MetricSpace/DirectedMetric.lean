/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.EReal.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Negative directed metrics on space-time

A directed metric of negative sign satisfies the reverse triangle inequality. In space-time
a journey to a distinct point that does not advance time has value `⊥`. We extend a real
cost on increasing pairs by this convention and apply it to the Dirichlet metric.

## References

* S. Das, D. Dauvergne and B. Virág, *Upper tail large deviations of the directed landscape*,
  Definition 3.1 and equation (1.1).
-/

public section

namespace TauCeti

/-- A negative directed metric allows `⊥` and finite values of either sign.
It need not be symmetric. -/
structure IsNegativeDirectedMetric {X : Type*} (e : X → X → EReal) : Prop where
  /-- Standing still costs zero. -/
  self (x : X) : e x x = 0
  /-- Positive infinity is excluded. -/
  ne_top (x y : X) : e x y ≠ ⊤
  /-- Passing through an intermediate point cannot improve the value. -/
  triangle (x y z : X) : e x y + e y z ≤ e x z

/-- Extend a real cost on forward pairs by zero on the diagonal and minus infinity
on all remaining pairs. Only values at strictly increasing times are used. -/
noncomputable def spaceTimeExtension {X : Type*} (e : X × ℝ → X × ℝ → ℝ)
    (p q : X × ℝ) : EReal := by
  classical
  exact if p.2 < q.2 then ↑(e p q) else if p = q then 0 else ⊥

/-- A reverse triangle inequality on increasing triples suffices for the extension. -/
theorem isNegativeDirectedMetric_spaceTimeExtension {X : Type*} {e : X × ℝ → X × ℝ → ℝ}
    (he : ∀ p q r, p.2 < q.2 → q.2 < r.2 → e p q + e q r ≤ e p r) :
    IsNegativeDirectedMetric (spaceTimeExtension e) where
  self p := by simp [spaceTimeExtension]
  ne_top p q := by
    unfold spaceTimeExtension
    split_ifs <;> simp
  triangle p q r := by
    by_cases hpq : p = q
    · subst q
      simp [spaceTimeExtension]
    by_cases hqr : q = r
    · subst r
      simp [spaceTimeExtension]
    by_cases h : p.2 < q.2
    · by_cases k : q.2 < r.2
      · simpa [spaceTimeExtension, h, k, h.trans k, ← EReal.coe_add] using he p q r h k
      · simp [spaceTimeExtension, k, hqr]
    · simp [spaceTimeExtension, h, hpq]

/-- The Dirichlet metric charges minus the squared displacement divided by elapsed time. -/
noncomputable def dirichletMetric : ℝ × ℝ → ℝ × ℝ → EReal :=
  spaceTimeExtension fun p q => -((q.1 - p.1) ^ 2 / (q.2 - p.2))

/-- The Dirichlet metric satisfies the negative directed metric axioms.
Clearing the positive time increments reduces the inequality to a square. -/
theorem isNegativeDirectedMetric_dirichletMetric : IsNegativeDirectedMetric dirichletMetric := by
  apply isNegativeDirectedMetric_spaceTimeExtension
  intro p q r hpq hqr
  have ha := sub_pos.mpr hpq
  have hb := sub_pos.mpr hqr
  have hc := sub_pos.mpr (hpq.trans hqr)
  field_simp
  linarith only [sq_nonneg ((q.1 - p.1) * (r.2 - q.2) - (r.1 - q.1) * (q.2 - p.2))]

end TauCeti
