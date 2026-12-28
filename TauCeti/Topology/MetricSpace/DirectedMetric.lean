/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.EReal.Operations
import TauCeti.Algebra.Order.BigOperators.Ring.Finset

/-!
# Directed metrics and negative directed metrics on space-time

Negation exchanges the usual triangle inequality of a positive directed metric and the reverse
triangle inequality of a negative directed metric. In space-time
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

/-- A directed metric of positive sign may take value `⊤` but excludes `⊥`.
Neither symmetry nor nonnegativity is required. -/
structure IsPositiveDirectedMetric {X : Type*} (e : X → X → EReal) : Prop where
  /-- Standing still costs zero. -/
  self (x : X) : e x x = 0
  /-- Negative infinity is excluded. -/
  ne_bot (x y : X) : e x y ≠ ⊥
  /-- The direct cost is at most the cost of passing through an intermediate point. -/
  triangle (x y z : X) : e x z ≤ e x y + e y z

/-- Negating a positive directed metric gives a negative directed metric and conversely.
The bounds on the values rule out a sum of opposite infinities. -/
@[simp]
theorem isNegativeDirectedMetric_neg_iff {X : Type*} {e : X → X → EReal} :
    IsNegativeDirectedMetric (fun x y ↦ -e x y) ↔ IsPositiveDirectedMetric e := by
  constructor
  · intro h
    have hn (x y) : e x y ≠ ⊥ := mt EReal.neg_eq_top_iff.mpr (h.ne_top x y)
    refine ⟨fun x ↦ ?_, hn, fun x y z ↦ ?_⟩
    · simpa using h.self x
    · rw [← EReal.neg_le_neg_iff, EReal.neg_add (.inl (hn x y)) (.inr (hn y z)),
        sub_eq_add_neg]
      exact h.triangle x y z
  · intro h
    refine ⟨fun x ↦ by simp [h.self], fun x y ↦ mt EReal.neg_eq_top_iff.mp (h.ne_bot x y),
      fun x y z ↦ ?_⟩
    have ht := EReal.neg_le_neg_iff.mpr (h.triangle x y z)
    rw [EReal.neg_add (.inl (h.ne_bot x y)) (.inr (h.ne_bot y z)),
      sub_eq_add_neg] at ht
    exact ht

/-- Negating a negative directed metric gives a positive directed metric and conversely. -/
@[simp]
theorem isPositiveDirectedMetric_neg_iff {X : Type*} {e : X → X → EReal} :
    IsPositiveDirectedMetric (fun x y ↦ -e x y) ↔ IsNegativeDirectedMetric e := by
  simpa only [neg_neg] using
    (isNegativeDirectedMetric_neg_iff (e := fun x y ↦ -e x y)).symm

/-- Extend a real cost on forward pairs by zero on the diagonal and minus infinity
on all remaining pairs. Only values at strictly increasing times are used. -/
noncomputable def spaceTimeExtension {X : Type*} (e : X × ℝ → X × ℝ → ℝ)
    (p q : X × ℝ) : EReal := by
  classical
  exact if p.2 < q.2 then ↑(e p q) else if p = q then 0 else ⊥

section

variable {X : Type*} {e : X × ℝ → X × ℝ → ℝ} {p q : X × ℝ}

/-- The extension vanishes on the diagonal. -/
@[simp]
theorem spaceTimeExtension_self (e : X × ℝ → X × ℝ → ℝ) (p : X × ℝ) :
    spaceTimeExtension e p p = 0 := by
  simp [spaceTimeExtension]

/-- On a forward pair the extension agrees with the supplied cost. -/
@[simp]
theorem spaceTimeExtension_of_lt (h : p.2 < q.2) :
    spaceTimeExtension e p q = (e p q : EReal) := by
  simp [spaceTimeExtension, h]

/-- Nontrivial journeys that do not advance time have value minus infinity. -/
@[simp]
theorem spaceTimeExtension_of_not_lt (h : ¬ p.2 < q.2) (hne : p ≠ q) :
    spaceTimeExtension e p q = ⊥ := by
  simp [spaceTimeExtension, h, hne]

end

/-- A reverse triangle inequality on increasing triples suffices for the extension. -/
theorem isNegativeDirectedMetric_spaceTimeExtension {X : Type*} {e : X × ℝ → X × ℝ → ℝ}
    (he : ∀ p q r, p.2 < q.2 → q.2 < r.2 → e p q + e q r ≤ e p r) :
    IsNegativeDirectedMetric (spaceTimeExtension e) where
  self := spaceTimeExtension_self e
  ne_top p q := by
    by_cases hpq : p = q
    · subst q
      simp
    by_cases h : p.2 < q.2
    · simp [h]
    · simp [spaceTimeExtension_of_not_lt h hpq]
  triangle p q r := by
    by_cases hpq : p = q
    · subst q
      simp
    by_cases hqr : q = r
    · subst r
      simp
    by_cases h : p.2 < q.2
    · by_cases k : q.2 < r.2
      · simpa [h, k, h.trans k, ← EReal.coe_add] using he p q r h k
      · simp [spaceTimeExtension_of_not_lt k hqr]
    · simp [spaceTimeExtension_of_not_lt h hpq]

/-- The Dirichlet metric charges minus the squared displacement divided by elapsed time. -/
noncomputable def dirichletMetric : ℝ × ℝ → ℝ × ℝ → EReal :=
  spaceTimeExtension fun p q => -((q.1 - p.1) ^ 2 / (q.2 - p.2))

/-- The Dirichlet metric is the space-time extension of the negative quadratic cost. -/
theorem dirichletMetric_def :
    dirichletMetric = spaceTimeExtension fun p q => -((q.1 - p.1) ^ 2 / (q.2 - p.2)) :=
  (rfl)

/-- The Dirichlet metric vanishes on the diagonal. -/
@[simp]
theorem dirichletMetric_self (p : ℝ × ℝ) : dirichletMetric p p = 0 :=
  spaceTimeExtension_self _ p

/-- The value on a forward pair is the negative quadratic cost. -/
@[simp]
theorem dirichletMetric_of_lt {p q : ℝ × ℝ} (h : p.2 < q.2) :
    dirichletMetric p q = ((-((q.1 - p.1) ^ 2 / (q.2 - p.2)) : ℝ) : EReal) :=
  spaceTimeExtension_of_lt (e := fun p q => -((q.1 - p.1) ^ 2 / (q.2 - p.2))) h

/-- The Dirichlet metric forbids nontrivial journeys that do not advance time. -/
@[simp]
theorem dirichletMetric_of_not_lt {p q : ℝ × ℝ} (h : ¬ p.2 < q.2) (hne : p ≠ q) :
    dirichletMetric p q = ⊥ :=
  spaceTimeExtension_of_not_lt (e := fun p q => -((q.1 - p.1) ^ 2 / (q.2 - p.2))) h hne

/-- The Dirichlet metric satisfies the negative directed metric axioms. -/
theorem isNegativeDirectedMetric_dirichletMetric : IsNegativeDirectedMetric dirichletMetric := by
  rw [dirichletMetric_def]
  apply isNegativeDirectedMetric_spaceTimeExtension
  intro p q r hpq hqr
  -- Apply the two-term Sedrakyan inequality with both weights equal to one.
  rw [← neg_add, neg_le_neg_iff]
  simpa only [one_mul, sub_add_sub_cancel'] using
    mul_add_mul_sq_div_le (x := q.1 - p.1) (y := r.1 - q.1)
      zero_le_one zero_le_one (sub_pos.mpr hpq) (sub_pos.mpr hqr)

end TauCeti
