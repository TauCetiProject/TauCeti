/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Topology.Instances.ENNReal

/-!
# Diameter bounds from Hausdorff distance

The extended diameter of a set is bounded by that of another set plus twice their Hausdorff
edistance. No boundedness or nonemptiness assumption is needed. For real diameters, the two
one-sided bounds give an absolute-difference inequality whenever the Hausdorff edistance is
finite. Finiteness is necessary because an infinite Hausdorff edistance has real conversion zero,
as does the real diameter of an unbounded set. Hausdorff edistance convergence of sets implies
convergence of their extended diameters and of their real diameters.

## Main results

* `Metric.ediam_le_ediam_add_two_mul_hausdorffEDist`: the one-sided extended bound.
* `Metric.diam_le_diam_add_two_mul_hausdorffDist`: the one-sided real bound.
* `Metric.abs_diam_sub_diam_le_two_mul_hausdorffDist`: the two-sided real bound.
* `Metric.tendsto_ediam_of_tendsto_hausdorffEDist`: Hausdorff edistance convergence to zero implies
  convergence of extended diameters.
* `Metric.tendsto_diam_of_tendsto_hausdorffEDist`: Hausdorff edistance convergence to zero implies
  convergence of real diameters.

## References

* R. Abraham, J.-F. Delmas and P. Hoscheit, *A note on the Gromov–Hausdorff–Prokhorov distance
  between (locally) compact metric measure spaces*, Electron. J. Probab. 18 (2013), paper no. 14,
  arXiv:1202.5464v1, (14), p. 9. The bound there appears without the factor `2`; that factor is
  needed, as the sharp example of `{0}` and `[-1, 1]` in the real line shows.
-/

public section

open Filter Set Topology
open scoped ENNReal

namespace Metric

variable {X : Type*} {s t : Set X}

/-- The extended diameter of `s` is at most that of `t` plus twice their Hausdorff edistance.
Neither boundedness nor nonemptiness is needed. -/
theorem ediam_le_ediam_add_two_mul_hausdorffEDist [PseudoEMetricSpace X] :
    ediam s ≤ ediam t + 2 * hausdorffEDist s t := by
  by_cases h : hausdorffEDist s t = ∞
  · simp [h]
  let η := (hausdorffEDist s t).toNNReal
  have hη : (η : ℝ≥0∞) = hausdorffEDist s t := ENNReal.coe_toNNReal h
  have hst : s ⊆ cthickening η t := by
    intro x hx
    rw [mem_cthickening_iff, ENNReal.ofReal_coe_nnreal, hη]
    exact infEDist_le_hausdorffEDist_of_mem hx
  calc
    ediam s ≤ ediam (cthickening η t) := ediam_mono hst
    _ ≤ ediam t + 2 * η := ediam_cthickening_le η
    _ = ediam t + 2 * hausdorffEDist s t := by rw [hη]

/-- The real diameter of `s` is at most that of `t` plus twice their Hausdorff distance when the
Hausdorff edistance is finite. The passage to real diameters follows Mathlib's
`Metric.diam_cthickening_le`. -/
theorem diam_le_diam_add_two_mul_hausdorffDist [PseudoMetricSpace X]
    (fin : hausdorffEDist s t ≠ ∞) :
    diam s ≤ diam t + 2 * hausdorffDist s t := by
  have hst := ediam_le_ediam_add_two_mul_hausdorffEDist (s := s) (t := t)
  have hts := ediam_le_ediam_add_two_mul_hausdorffEDist (s := t) (t := s)
  have hfin : 2 * hausdorffEDist s t ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top fin
  have hfin' : 2 * hausdorffEDist t s ≠ ∞ := by rwa [hausdorffEDist_comm]
  -- By definition, diam s is (ediam s).toReal, as in Mathlib's `Metric.diam_cthickening_le`.
  refine (ENNReal.toReal_le_add_of_top_imp_top hst ?_ (flip absurd hfin)).trans_eq ?_
  · intro ht
    by_contra hs
    have hne : ediam s + 2 * hausdorffEDist t s ≠ ∞ :=
      ENNReal.add_ne_top.2 ⟨hs, hfin'⟩
    exact hne (top_unique (ht ▸ hts))
  · simp [diam, hausdorffDist, ENNReal.toReal_mul]

/-- Real diameters differ by at most twice the Hausdorff distance when the Hausdorff edistance is
finite. This hypothesis is needed because the real conversions of infinite edistance and of an
unbounded diameter are both zero. -/
theorem abs_diam_sub_diam_le_two_mul_hausdorffDist [PseudoMetricSpace X]
    (fin : hausdorffEDist s t ≠ ∞) :
    |diam s - diam t| ≤ 2 * hausdorffDist s t := by
  rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  refine ⟨diam_le_diam_add_two_mul_hausdorffDist fin, ?_⟩
  rw [hausdorffDist_comm]
  exact diam_le_diam_add_two_mul_hausdorffDist (by rwa [hausdorffEDist_comm])

/-- If sets `s i` converge to `t` in Hausdorff edistance, their extended diameters converge to that
of `t`, which may be infinite. -/
theorem tendsto_ediam_of_tendsto_hausdorffEDist {X ι : Type*} [PseudoEMetricSpace X] {l : Filter ι}
    {s : ι → Set X} {t : Set X} (h : Tendsto (fun i ↦ hausdorffEDist (s i) t) l (𝓝 0)) :
    Tendsto (fun i ↦ ediam (s i)) l (𝓝 (ediam t)) := by
  have h2 : Tendsto (fun i ↦ 2 * hausdorffEDist (s i) t) l (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (a := 2) h (.inr ENNReal.ofNat_ne_top)
  refine TauCeti.tendsto_of_le_add_of_le_add h2
    (.of_forall fun i ↦ ediam_le_ediam_add_two_mul_hausdorffEDist) (.of_forall fun i ↦ ?_)
  rw [hausdorffEDist_comm]
  exact ediam_le_ediam_add_two_mul_hausdorffEDist

/-- If sets `s i` converge to `t` in Hausdorff edistance, their real diameters `Metric.diam`
converge to the real diameter of `t`. The real diameter is `0` on unbounded sets. -/
theorem tendsto_diam_of_tendsto_hausdorffEDist {X ι : Type*} [PseudoMetricSpace X] {l : Filter ι}
    {s : ι → Set X} {t : Set X} (h : Tendsto (fun i ↦ hausdorffEDist (s i) t) l (𝓝 0)) :
    Tendsto (fun i ↦ diam (s i)) l (𝓝 (diam t)) := by
  have hHD : Tendsto (fun i ↦ hausdorffDist (s i) t) l (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_def, hausdorffDist, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  have hfin : ∀ᶠ i in l, hausdorffEDist (s i) t ≠ ∞ := h.eventually_ne ENNReal.zero_ne_top
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (g := fun i ↦ 2 * hausdorffDist (s i) t)
    (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ ?_
  · filter_upwards [hfin] with i hi
    rw [Real.dist_eq]
    exact abs_diam_sub_diam_le_two_mul_hausdorffDist hi
  · simpa using hHD.const_mul (2 : ℝ)

end Metric
