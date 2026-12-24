/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.ContinuousMap.Algebra
public import TauCeti.Topology.MetricSpace.DirectedMetric
import Mathlib.Tactic.LinearCombination

/-!
# Costs on forward pairs of space-time points

A space-time point is a pair `(x, s)` of a position and a time. A cost that is given only on the
forward pairs, those from `(x, s)` to `(y, t)` with `s < t`, extends to all pairs of space-time
points by `0` on the diagonal and `⊥` elsewhere. The extension is a directed metric of negative sign
exactly when the cost satisfies the reverse triangle inequality along chains `s < r < t`.

For a one-dimensional space, continuous costs are rescaled by a factor for the values, one for
space and one for time. Two families of rescalings are used for the directed landscape: the
rescalings `ε e(ε^{-1/2} x, s; ε^{-1/2} y, t)`, under which it concentrates around the Dirichlet
metric, and the `1:2:3` rescalings `q e(q⁻² x, q⁻³ s; q⁻² y, q⁻³ t)`. Both preserve the reverse
triangle inequality and fix the Dirichlet metric.

## Main definitions

* `TauCeti.ForwardPair`: the pairs of space-time points whose time increases.
* `TauCeti.forwardExtension`: the extension of a cost on forward pairs to all pairs.
* `TauCeti.dirichletCost`: the Dirichlet metric as a continuous cost on forward pairs.
* `TauCeti.rescaleCost`, `TauCeti.dirichletRescale`, `TauCeti.kpzRescale`: the rescalings.

## Main results

* `TauCeti.isNegativeDirectedMetric_forwardExtension_iff`: the extension is a directed metric of
  negative sign exactly when the cost satisfies the reverse triangle inequality.
* `TauCeti.isNegativeDirectedMetric_forwardExtension_rescaleCost`,
  `TauCeti.isNegativeDirectedMetric_forwardExtension_dirichletRescale`,
  `TauCeti.isNegativeDirectedMetric_forwardExtension_kpzRescale`: rescaling preserves this.
* `TauCeti.rescaleCost_dirichletCost`: the rescalings that fix the Dirichlet metric.

## References

* S. Das, D. Dauvergne and B. Virág, *Upper tail large deviations of the directed landscape*,
  §1, equations (1.1) and (1.2), and §3.
* D. Dauvergne, J. Ortmann and B. Virág, *The directed landscape*, Acta Math. 229 (2022), 201–285,
  Lemma 10.2.
-/

public section

noncomputable section

namespace TauCeti

/-- The pairs of space-time points `((x, s), (y, t))` whose time increases, `s < t`. -/
abbrev ForwardPair (X : Type*) : Type _ := {p : (X × ℝ) × (X × ℝ) // p.1.2 < p.2.2}

section Extension

variable {X : Type*} {e : ForwardPair X → ℝ} {p q : X × ℝ}

open scoped Classical in
/-- The extension of a cost on forward pairs to all pairs of space-time points, by `0` on the
diagonal and by `⊥` on the other pairs whose time does not increase. -/
def forwardExtension (e : ForwardPair X → ℝ) : X × ℝ → X × ℝ → EReal :=
  spaceTimeExtension fun p q ↦ if h : p.2 < q.2 then e ⟨(p, q), h⟩ else 0

/-- On a forward pair the extension is the given cost. -/
@[simp]
theorem forwardExtension_of_lt (e : ForwardPair X → ℝ) (h : p.2 < q.2) :
    forwardExtension e p q = (e ⟨(p, q), h⟩ : EReal) := by
  simp [forwardExtension, h]

/-- The extension vanishes on the diagonal. -/
@[simp]
theorem forwardExtension_self (e : ForwardPair X → ℝ) (p : X × ℝ) : forwardExtension e p p = 0 :=
  spaceTimeExtension_self _ p

/-- The extension is `⊥` between distinct points whose time does not increase. -/
@[simp]
theorem forwardExtension_of_not_lt (e : ForwardPair X → ℝ) (h : ¬ p.2 < q.2) (hne : p ≠ q) :
    forwardExtension e p q = ⊥ :=
  spaceTimeExtension_of_not_lt h hne

/-- **The extension is a directed metric of negative sign** exactly when the cost satisfies the
reverse triangle inequality along chains of increasing times. -/
theorem isNegativeDirectedMetric_forwardExtension_iff :
    IsNegativeDirectedMetric (forwardExtension e) ↔
      ∀ (p q r : X × ℝ) (hpq : p.2 < q.2) (hqr : q.2 < r.2),
        e ⟨(p, q), hpq⟩ + e ⟨(q, r), hqr⟩ ≤ e ⟨(p, r), hpq.trans hqr⟩ := by
  refine ⟨fun h p q r hpq hqr ↦ ?_, fun h ↦ ?_⟩
  · simpa only [forwardExtension_of_lt e hpq, forwardExtension_of_lt e hqr,
      forwardExtension_of_lt e (hpq.trans hqr), ← EReal.coe_add, EReal.coe_le_coe_iff] using
      h.triangle p q r
  · refine isNegativeDirectedMetric_spaceTimeExtension fun p q r hpq hqr ↦ ?_
    simpa only [hpq, hqr, hpq.trans hqr, dite_eq_left] using h p q r hpq hqr

end Extension

/-- The Dirichlet metric `-(y - x)² / (t - s)` as a continuous cost on forward pairs. -/
def dirichletCost : C(ForwardPair ℝ, ℝ) where
  toFun p := -((p.val.2.1 - p.val.1.1) ^ 2 / (p.val.2.2 - p.val.1.2))
  continuous_toFun := (Continuous.div (by fun_prop) (by fun_prop)
    fun p ↦ (sub_pos.2 p.property).ne').neg

@[simp]
theorem dirichletCost_apply (p : ForwardPair ℝ) :
    dirichletCost p = -((p.val.2.1 - p.val.1.1) ^ 2 / (p.val.2.2 - p.val.1.2)) := (rfl)

/-- The extension of the Dirichlet cost is the Dirichlet metric. -/
@[simp]
theorem forwardExtension_dirichletCost : forwardExtension dirichletCost = dirichletMetric := by
  ext p q
  by_cases h : p.2 < q.2
  · simp [h]
  · by_cases hpq : p = q
    · simp [hpq]
    · simp [h, hpq]

/-! ### Rescalings -/

/-- The rescaling `(x, s; y, t) ↦ c e(a x, b s; a y, b t)` of a continuous cost, for a time factor
`b > 0`. -/
def rescaleCost (c a : ℝ) {b : ℝ} (hb : 0 < b) (e : C(ForwardPair ℝ, ℝ)) : C(ForwardPair ℝ, ℝ) :=
  c • e.comp ⟨fun p ↦ ⟨((a * p.val.1.1, b * p.val.1.2), (a * p.val.2.1, b * p.val.2.2)),
    mul_lt_mul_of_pos_left p.property hb⟩, by fun_prop⟩

section Rescale

variable {c a b : ℝ} {hb : 0 < b} {e : C(ForwardPair ℝ, ℝ)}

@[simp]
theorem rescaleCost_apply (p : ForwardPair ℝ) :
    rescaleCost c a hb e p =
      c * e ⟨((a * p.val.1.1, b * p.val.1.2), (a * p.val.2.1, b * p.val.2.2)),
        mul_lt_mul_of_pos_left p.property hb⟩ := (rfl)

/-- Rescaling is continuous in the cost, for the compact-open topology. -/
@[fun_prop]
theorem continuous_rescaleCost (c a : ℝ) (hb : 0 < b) : Continuous (rescaleCost c a hb) :=
  (ContinuousMap.continuous_precomp _).const_smul c

/-- Rescaling with all factors equal to `1` does nothing. -/
@[simp]
theorem rescaleCost_one (e : C(ForwardPair ℝ, ℝ)) : rescaleCost 1 1 one_pos e = e := by
  ext p
  simp

/-- Successive rescalings multiply the factors. -/
@[simp]
theorem rescaleCost_rescaleCost {c' a' b' : ℝ} (hb' : 0 < b') :
    rescaleCost c' a' hb' (rescaleCost c a hb e) =
      rescaleCost (c' * c) (a * a') (mul_pos hb hb') e := by
  ext p
  simp only [rescaleCost_apply, mul_assoc]

/-- Rescaling with a nonnegative factor for the values preserves the reverse triangle inequality. -/
theorem isNegativeDirectedMetric_forwardExtension_rescaleCost (hc : 0 ≤ c)
    (h : IsNegativeDirectedMetric (forwardExtension e)) :
    IsNegativeDirectedMetric (forwardExtension (rescaleCost c a hb e)) := by
  rw [isNegativeDirectedMetric_forwardExtension_iff] at h ⊢
  intro p q r hpq hqr
  simp only [rescaleCost_apply, ← mul_add]
  exact mul_le_mul_of_nonneg_left (h _ _ _ _ _) hc

/-- A rescaling whose factors satisfy `c a² = b` fixes the Dirichlet metric. -/
theorem rescaleCost_dirichletCost (h : c * a ^ 2 = b) :
    rescaleCost c a hb dirichletCost = dirichletCost := by
  ext p
  have hp := (sub_pos.2 p.property).ne'
  have hb' := hb.ne'
  simp only [rescaleCost_apply, dirichletCost_apply, ← mul_sub]
  field_simp
  linear_combination -(p.val.2.1 - p.val.1.1) ^ 2 * h

end Rescale

/-- The rescaling `(x, s; y, t) ↦ ε e(ε^{-1/2} x, s; ε^{-1/2} y, t)` of a continuous cost. For the
directed landscape, these are the rescalings that concentrate around the Dirichlet metric as
`ε → 0`. -/
def dirichletRescale (ε : ℝ) : C(ForwardPair ℝ, ℝ) → C(ForwardPair ℝ, ℝ) :=
  rescaleCost ε (√ε)⁻¹ one_pos

theorem dirichletRescale_def (ε : ℝ) : dirichletRescale ε = rescaleCost ε (√ε)⁻¹ one_pos := (rfl)

@[simp]
theorem dirichletRescale_apply (ε : ℝ) (e : C(ForwardPair ℝ, ℝ)) (p : ForwardPair ℝ) :
    dirichletRescale ε e p = ε * e ⟨(((√ε)⁻¹ * p.val.1.1, p.val.1.2),
      ((√ε)⁻¹ * p.val.2.1, p.val.2.2)), p.property⟩ := by
  simp [dirichletRescale]

/-- Rescaling by `ε` is continuous in the cost, for the compact-open topology. -/
@[fun_prop]
theorem continuous_dirichletRescale (ε : ℝ) : Continuous (dirichletRescale ε) :=
  continuous_rescaleCost _ _ _

@[simp]
theorem dirichletRescale_one (e : C(ForwardPair ℝ, ℝ)) : dirichletRescale 1 e = e := by
  simp [dirichletRescale]

/-- The rescalings compose as `(e_ε)_δ = e_(δ ε)`. -/
@[simp]
theorem dirichletRescale_dirichletRescale {δ : ℝ} (hδ : 0 ≤ δ) (ε : ℝ) (e : C(ForwardPair ℝ, ℝ)) :
    dirichletRescale δ (dirichletRescale ε e) = dirichletRescale (δ * ε) e := by
  simp only [dirichletRescale, rescaleCost_rescaleCost, Real.sqrt_mul hδ, mul_inv_rev, mul_one]

/-- The rescalings `dirichletRescale` preserve the reverse triangle inequality. -/
theorem isNegativeDirectedMetric_forwardExtension_dirichletRescale {ε : ℝ} (hε : 0 ≤ ε)
    {e : C(ForwardPair ℝ, ℝ)} (h : IsNegativeDirectedMetric (forwardExtension e)) :
    IsNegativeDirectedMetric (forwardExtension (dirichletRescale ε e)) :=
  isNegativeDirectedMetric_forwardExtension_rescaleCost hε h

/-- The Dirichlet metric is fixed by the rescalings `dirichletRescale`. -/
@[simp]
theorem dirichletRescale_dirichletCost {ε : ℝ} (hε : 0 < ε) :
    dirichletRescale ε dirichletCost = dirichletCost :=
  rescaleCost_dirichletCost (by rw [inv_pow, Real.sq_sqrt hε.le, mul_inv_cancel₀ hε.ne'])

/-- The `1:2:3` rescaling `(x, s; y, t) ↦ q e(q⁻² x, q⁻³ s; q⁻² y, q⁻³ t)` of a continuous cost. -/
def kpzRescale {q : ℝ} (hq : 0 < q) : C(ForwardPair ℝ, ℝ) → C(ForwardPair ℝ, ℝ) :=
  rescaleCost q (q⁻¹ ^ 2) (pow_pos (inv_pos.2 hq) 3)

theorem kpzRescale_def {q : ℝ} (hq : 0 < q) :
    kpzRescale hq = rescaleCost q (q⁻¹ ^ 2) (pow_pos (inv_pos.2 hq) 3) := (rfl)

@[simp]
theorem kpzRescale_apply {q : ℝ} (hq : 0 < q) (e : C(ForwardPair ℝ, ℝ)) (p : ForwardPair ℝ) :
    kpzRescale hq e p = q * e ⟨((q⁻¹ ^ 2 * p.val.1.1, q⁻¹ ^ 3 * p.val.1.2),
      (q⁻¹ ^ 2 * p.val.2.1, q⁻¹ ^ 3 * p.val.2.2)),
        mul_lt_mul_of_pos_left p.property (pow_pos (inv_pos.2 hq) 3)⟩ := (rfl)

/-- The `1:2:3` rescaling is continuous in the cost, for the compact-open topology. -/
@[fun_prop]
theorem continuous_kpzRescale {q : ℝ} (hq : 0 < q) : Continuous (kpzRescale hq) :=
  continuous_rescaleCost _ _ _

@[simp]
theorem kpzRescale_one (e : C(ForwardPair ℝ, ℝ)) : kpzRescale one_pos e = e := by
  ext p
  simp

/-- The `1:2:3` rescalings compose by multiplying their factors. -/
@[simp]
theorem kpzRescale_kpzRescale {q r : ℝ} (hq : 0 < q) (hr : 0 < r) (e : C(ForwardPair ℝ, ℝ)) :
    kpzRescale hr (kpzRescale hq e) = kpzRescale (mul_pos hr hq) e := by
  simp only [kpzRescale, rescaleCost_rescaleCost, mul_inv_rev, mul_pow]

/-- The `1:2:3` rescalings preserve the reverse triangle inequality. -/
theorem isNegativeDirectedMetric_forwardExtension_kpzRescale {q : ℝ} (hq : 0 < q)
    {e : C(ForwardPair ℝ, ℝ)} (h : IsNegativeDirectedMetric (forwardExtension e)) :
    IsNegativeDirectedMetric (forwardExtension (kpzRescale hq e)) :=
  isNegativeDirectedMetric_forwardExtension_rescaleCost hq.le h

/-- The Dirichlet metric is fixed by the `1:2:3` rescalings. -/
@[simp]
theorem kpzRescale_dirichletCost {q : ℝ} (hq : 0 < q) :
    kpzRescale hq dirichletCost = dirichletCost :=
  rescaleCost_dirichletCost (by field_simp)

end TauCeti
