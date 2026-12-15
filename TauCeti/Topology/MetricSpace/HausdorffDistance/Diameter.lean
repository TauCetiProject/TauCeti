/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Diameter bounds from Hausdorff distance

The extended diameter of a set is bounded by that of another set plus twice their Hausdorff
edistance. No boundedness or nonemptiness assumption is needed. For real diameters, the two
one-sided bounds give an absolute-difference inequality whenever the Hausdorff edistance is
finite. Finiteness is necessary because an infinite Hausdorff edistance has real conversion zero,
as does the real diameter of an unbounded set.

## Main results

* `Metric.ediam_le_ediam_add_two_mul_hausdorffEDist`: the one-sided extended bound.
* `Metric.abs_diam_sub_diam_le_two_mul_hausdorffDist`: the two-sided real bound.

## References

* R. Abraham, J.-F. Delmas and P. Hoscheit, *A note on the Gromov–Hausdorff–Prokhorov distance
  between (locally) compact metric measure spaces*, Electron. J. Probab. 18 (2013), paper no. 14,
  arXiv:1202.5464v1, (14), p. 9. The bound there appears without the factor `2`; that factor is
  needed, as the sharp example of `{0}` and `[-1, 1]` in the real line shows.
-/

public section

open Set
open scoped ENNReal

namespace Metric

variable {X : Type*} {s t : Set X}

/-- Two sets have extended diameters differing by at most twice their Hausdorff edistance. Neither
boundedness nor nonemptiness is needed. -/
theorem ediam_le_ediam_add_two_mul_hausdorffEDist [PseudoEMetricSpace X] :
    ediam s ≤ ediam t + 2 * hausdorffEDist s t := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hbtop ↦ ?_
  have hHfin : hausdorffEDist s t ≠ ∞ := by
    intro hH
    simp [hH] at hbtop
  have hε2 : (ε / 2 : ℝ≥0∞) ≠ 0 := by simpa [pos_iff_ne_zero] using hε
  have hr : hausdorffEDist s t < hausdorffEDist s t + ε / 2 :=
    ENNReal.lt_add_right hHfin hε2
  refine ediam_le fun x hx x' hx' ↦ ?_
  obtain ⟨y, hy, hxy⟩ := exists_edist_lt_of_hausdorffEDist_lt hx hr
  obtain ⟨y', hy', hx'y'⟩ := exists_edist_lt_of_hausdorffEDist_lt hx' hr
  calc
    edist x x' ≤ edist x y + edist y y' + edist y' x' := edist_triangle4 _ _ _ _
    _ ≤ (hausdorffEDist s t + ε / 2) + ediam t +
        (hausdorffEDist s t + ε / 2) :=
      add_le_add (add_le_add hxy.le (edist_le_ediam_of_mem hy hy')) (by
        rw [edist_comm y' x']
        exact hx'y'.le)
    _ = ediam t + 2 * hausdorffEDist s t + (ε / 2 + ε / 2) := by
      rw [two_mul]
      ring
    _ = ediam t + 2 * hausdorffEDist s t + ε := by rw [ENNReal.add_halves]

/-- Real diameters differ by at most twice the Hausdorff distance when the Hausdorff edistance is
finite. This hypothesis is needed because the real conversions of infinite edistance and of an
unbounded diameter are both zero. -/
theorem abs_diam_sub_diam_le_two_mul_hausdorffDist [PseudoMetricSpace X]
    (fin : hausdorffEDist s t ≠ ∞) :
    |diam s - diam t| ≤ 2 * hausdorffDist s t := by
  have hst := ediam_le_ediam_add_two_mul_hausdorffEDist (s := s) (t := t)
  have hts := ediam_le_ediam_add_two_mul_hausdorffEDist (s := t) (t := s)
  have hfin : 2 * hausdorffEDist s t ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top fin
  have hfin' : 2 * hausdorffEDist t s ≠ ∞ := by rwa [hausdorffEDist_comm]
  have hst_top : ediam t = ∞ → ediam s = ∞ := by
    intro ht
    by_contra hs
    have hne : ediam s + 2 * hausdorffEDist t s ≠ ∞ :=
      ENNReal.add_ne_top.2 ⟨hs, hfin'⟩
    exact hne (top_unique (ht ▸ hts))
  have hts_top : ediam s = ∞ → ediam t = ∞ := by
    intro hs
    by_contra ht
    have hne : ediam t + 2 * hausdorffEDist s t ≠ ∞ :=
      ENNReal.add_ne_top.2 ⟨ht, hfin⟩
    exact hne (top_unique (hs ▸ hst))
  have hreal_st := ENNReal.toReal_le_add_of_top_imp_top hst hst_top (flip absurd hfin)
  have hreal_ts := ENNReal.toReal_le_add_of_top_imp_top hts hts_top (flip absurd hfin')
  rw [ENNReal.toReal_mul] at hreal_st hreal_ts
  norm_num at hreal_st hreal_ts
  rw [hausdorffEDist_comm] at hreal_ts
  rw [abs_le]
  constructor <;> simp only [diam, hausdorffDist] <;> linarith

end Metric
