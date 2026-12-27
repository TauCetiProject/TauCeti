/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.GromovHausdorff.MetricCoupling

/-!
# Gromov–Hausdorff distance through metric couplings

The Gromov–Hausdorff distance between compact nonempty metric spaces, possibly in independent
universes and read in `ℝ≥0∞` as `ENNReal.ofReal (ghDist X Y)`, is computed by the Hausdorff terms of
their metric couplings. The
Gromov–Hausdorff distance is at most the Hausdorff term of every metric coupling: for every radius
strictly above that term, the strict sublevel is a correspondence of distortion at most twice the
radius. Conversely, a correspondence gives a coupling whose Hausdorff term is at most half its
distortion.

## Main results

* `TauCeti.IsMetricCoupling.ofReal_ghDist_le_hausdorffEDist`: a coupling-wise upper bound.
* `TauCeti.ofReal_ghDist_eq_iInf_hausdorffEDist`: the infimum formula over metric couplings.

## References

* S. N. Evans, J. Pitman and A. Winter, *Rayleigh processes, real trees, and root growth with
  re-grafting*, Probab. Theory Related Fields 134 (2006), 81–126, arXiv:math/0402293v2,
  (2.12)–(2.13), p. 12, for the strict-sublevel correspondence.
* G. Miermont, *Tessellations of random maps of arbitrary genus*, Ann. Sci. Éc. Norm. Supér. 42
  (2009), 725–781, arXiv:0712.3688v2, proof of Proposition 6, pp. 39–40.
* D. Burago, Y. Burago and S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Theorem 7.3.25,
  for the distortion formula, and Remark 7.3.12, p. 255, for the infimum over metrics on the
  disjoint union.
* R. Abraham, J.-F. Delmas and P. Hoscheit, *A note on the Gromov–Hausdorff–Prokhorov distance
  between (locally) compact metric measure spaces*, Electron. J. Probab. 18 (2013), paper no. 14,
  arXiv:1202.5464v1, (15), p. 10, where the Gromov–Hausdorff–Prokhorov distance is bounded below by
  the Gromov–Hausdorff distance through the Hausdorff term of a common embedding.
-/

public section

open Set Metric
open scoped ENNReal

namespace TauCeti

universe u v

variable {X : Type u} {Y : Type v} [MetricSpace X] [CompactSpace X] [Nonempty X]
  [MetricSpace Y] [CompactSpace Y] [Nonempty Y]

/-- The Hausdorff term of a metric coupling is an extended-value upper bound for the
Gromov–Hausdorff distance. -/
theorem IsMetricCoupling.ofReal_ghDist_le_hausdorffEDist {f : X → Y → ℝ≥0∞}
    (hf : IsMetricCoupling f) :
    ENNReal.ofReal (GromovHausdorff.ghDist X Y) ≤
      @hausdorffEDist (X ⊕ Y) hf.pseudoEMetricSpace (range Sum.inl) (range Sum.inr) := by
  refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
  obtain ⟨hC, hD⟩ :=
    isCorrespondence_and_distortion_le_two_mul_of_hausdorffEDist_lt hf hr
  rw [ghDist_eq_iInf_distortion]
  exact ENNReal.div_le_of_le_mul ((iInf₂_le _ hC).trans (hD.trans_eq (mul_comm _ _)))

variable (X Y) in
/-- `ENNReal.ofReal (ghDist X Y)` is the infimum of the Hausdorff terms of all metric couplings. -/
theorem ofReal_ghDist_eq_iInf_hausdorffEDist :
    ENNReal.ofReal (GromovHausdorff.ghDist X Y) =
      ⨅ (f : X → Y → ℝ≥0∞) (hf : IsMetricCoupling f),
        @hausdorffEDist (X ⊕ Y) hf.pseudoEMetricSpace (range Sum.inl) (range Sum.inr) := by
  apply le_antisymm
  · exact le_iInf₂ fun _ hf ↦ hf.ofReal_ghDist_le_hausdorffEDist
  · rw [ghDist_eq_iInf_distortion, ENNReal.iInf_div_of_ne (a := 2) (by simp) (by simp)]
    simp_rw [ENNReal.iInf_div_of_ne (a := 2) (by simp) (by simp)]
    refine le_iInf₂ fun C hC ↦ ?_
    have hη : distortion C ≤ 2 * (distortion C / 2) :=
      (ENNReal.mul_div_cancel' (a := 2) (by simp) (by simp)).ge
    have hf := isMetricCoupling_biInf_of_distortion_le hη
    exact (iInf₂_le _ hf).trans (hausdorffEDist_le_of_isCorrespondence hC hη)

end TauCeti
