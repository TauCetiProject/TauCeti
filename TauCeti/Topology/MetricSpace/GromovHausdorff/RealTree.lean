/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.GromovHausdorff
public import TauCeti.Topology.MetricSpace.RealTree.Basic
import TauCeti.Topology.MetricSpace.GromovHausdorff.Hyperbolic
import TauCeti.Topology.MetricSpace.GromovHausdorff.Length
import TauCeti.Topology.MetricSpace.RealTree.FourPoint

/-!
# Gromov–Hausdorff limits of real trees

A compact Gromov–Hausdorff limit of compact real trees is a real tree, so the compact real trees
form a closed subset of the Gromov–Hausdorff space. In particular, a compact Gromov–Hausdorff limit
of trees coded by continuous functions is a real tree.

By the four-point characterization `TauCeti.isRealTree_iff_fourPointCondition`, this splits into
two closed conditions: a compact limit of geodesic spaces is geodesic
(`Filter.Tendsto.isGeodesicSpace_of_ghDist`), and the four-point condition, which is
`0`-hyperbolicity, passes to the limit (`Filter.Tendsto.isHyperbolicWith_of_ghDist`).

The set of compact real trees is not open: for `n ≥ 1` the finite sets `{0, 1/n, …, 1}` are not real
trees and converge to `[0, 1]`, and circles of positive length, which are not real trees either,
converge to a point as their length tends to `0`.

## Main results

* `Filter.Tendsto.isRealTree_of_ghDist`: a compact Gromov–Hausdorff limit of compact real trees is
  a real tree.
* `TauCeti.isClosed_setOf_isRealTree_ghSpace`: the classes of compact real trees form a closed
  subset of the Gromov–Hausdorff space.

## References

* J.-F. Le Gall, *Random trees and applications*, Probability Surveys 2 (2005), 245–311, p. 277,
  which quotes the closedness of real trees among compact metric spaces from the next reference.
* S. N. Evans, J. Pitman and A. Winter, *Rayleigh processes, real trees, and root growth with
  re-grafting*, Probab. Theory Related Fields 134 (2006), 81–126.
* R. Abraham, J.-F. Delmas and P. Hoscheit, *A note on the Gromov-Hausdorff-Prokhorov distance
  between (locally) compact metric measure spaces*, Electron. J. Probab. 18 (2013), Corollary 3.2,
  for locally compact real trees with a measure.
-/

public section

open Filter GromovHausdorff Metric TauCeti
open scoped Topology

/-- **A compact Gromov–Hausdorff limit of compact real trees is a real tree.** It is enough that
the spaces are real trees frequently along the filter. -/
theorem Filter.Tendsto.isRealTree_of_ghDist {ι : Type*} {l : Filter ι} {X : ι → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)] [∀ i, Nonempty (X i)]
    {Y : Type*} [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    (h : Tendsto (fun i ↦ ghDist (X i) Y) l (𝓝 0)) (hX : ∃ᶠ i in l, IsRealTree (X i)) :
    IsRealTree Y := by
  -- a sequence of real trees among the `X i` converges to `Y`, so `Y` is geodesic
  obtain ⟨u, hu, htree⟩ := exists_seq_forall_of_frequently (hX.filter_mono h.le_comap)
  have (n : ℕ) : IsGeodesicSpace (X (u n)) := (htree n).isGeodesicSpace
  have hlim : Tendsto (fun n ↦ ghDist (X (u n)) Y) atTop (𝓝 0) :=
    (tendsto_comap_iff (g := fun i ↦ ghDist (X i) Y)).1 hu
  have : IsGeodesicSpace Y := hlim.isGeodesicSpace_of_ghDist
  exact isRealTree_iff_fourPointCondition.2 (isHyperbolicWith_zero_iff_fourPointCondition.1
    (h.isHyperbolicWith_of_ghDist (hX.mono fun _ hi ↦ hi.isHyperbolicWith_zero)))

namespace TauCeti

/-- The representative of the Gromov–Hausdorff class of `X` is a real tree if and only if `X`
is. -/
@[simp]
theorem isRealTree_rep_toGHSpace_iff {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] :
    IsRealTree (toGHSpace X).Rep ↔ IsRealTree X :=
  (toGHSpace_eq_toGHSpace_iff_isometryEquiv.1 (toGHSpace X).toGHSpace_rep).some.isRealTree_iff

/-- **The compact real trees form a closed subset of the Gromov–Hausdorff space.** -/
theorem isClosed_setOf_isRealTree_ghSpace : IsClosed {p : GHSpace | IsRealTree p.Rep} :=
  isClosed_iff_frequently.2 fun _ hp ↦
    (tendsto_nhds_iff_tendsto_ghDist_rep.1 tendsto_id).isRealTree_of_ghDist hp

end TauCeti
