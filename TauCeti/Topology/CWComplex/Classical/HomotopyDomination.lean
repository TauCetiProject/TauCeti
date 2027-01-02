/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.CWApproximation.Sigma
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.EulerCharacteristic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.EuclideanNeighborhoodRetract
public import TauCeti.Topology.ContinuousMap.CodRestrict
public import TauCeti.Topology.Homotopy.DeformationRetract
public import TauCeti.Topology.Homotopy.Punctured.Chart
public import TauCeti.Topology.OpenPartialHomeomorph.Ball

/-!
# CW type from homotopy domination

A space homotopy dominated by a space of CW type has CW type. More precisely, its native
sigma-CW approximation map is the forward map of a homotopy equivalence. Compact Euclidean
neighborhood retracts therefore have CW type through their strict retractions from finite
polyhedra.

## Main declarations

* `sigmaCWApproximationHomotopyEquivOfDomination`: the homotopy equivalence with the native
  approximation map as its forward map.
* `cwType_of_homotopyDomination` and `cwType_of_compact_isEuclideanNeighborhoodRetract`: the
  CW-type consequences.
* `chartBallComplementRetraction` and `chartBallComplementRetraction_apply_chart`: the time-one
  chart push with codomain restricted to the chart-ball complement, and its radial equation.
* `cwType_chartBallComplement`: the CW type of the literal chart-ball complement.

## References

* J. P. May, *A Concise Course in Algebraic Topology*, Chapter 10, Problem 3.
* A. Hatcher, *Algebraic Topology*, Proposition 4C.3.
-/

public section

open AbstractSimplicialComplex Metric Set Topology

universe u v

namespace TauCeti

/-- The native sigma-CW approximation of a space homotopy dominated by a space of CW type is a
homotopy equivalence, with the approximation map itself as forward map. -/
noncomputable def sigmaCWApproximationHomotopyEquivOfDomination
    (X : TopCat.{u}) (K : TopCat.{v}) [CWType K] (i : C(X, K)) (r : C(K, X))
    (hri : (r.comp i).Homotopic (ContinuousMap.id X)) :
    ContinuousMap.HomotopyEquiv (sigmaCWApproximation X) X := by
  let q : C(sigmaCWApproximation X, X) := (sigmaCWApproximationMap X).hom
  have hq : q.IsWeakHomotopyEquivalence :=
    isWeakHomotopyEquivalence_sigmaCWApproximationMap X
  let r' := (hq.exists_comp_homotopic r).choose
  have hr' := (hq.exists_comp_homotopic r).choose_spec
  let s : C(X, sigmaCWApproximation X) := r'.comp i
  have hright : (q.comp s).Homotopic (ContinuousMap.id X) := by
    rw [show q.comp s = (q.comp r').comp i by simp [s, ContinuousMap.comp_assoc]]
    exact (hr'.comp (ContinuousMap.Homotopic.refl i)).trans hri
  refine
    { toFun := q
      invFun := s
      right_inv := hright
      left_inv := ?_ }
  apply hq.homotopic_of_comp_homotopic
  have h := hright.comp (ContinuousMap.Homotopic.refl q)
  simpa [ContinuousMap.comp_assoc] using h

@[simp]
theorem sigmaCWApproximationHomotopyEquivOfDomination_toFun
    (X : TopCat.{u}) (K : TopCat.{v}) [CWType K] (i : C(X, K)) (r : C(K, X))
    (hri : (r.comp i).Homotopic (ContinuousMap.id X)) :
    (sigmaCWApproximationHomotopyEquivOfDomination X K i r hri).toFun =
      (sigmaCWApproximationMap X).hom :=
  by simp [sigmaCWApproximationHomotopyEquivOfDomination]

/-- A space homotopy dominated by a space of CW type has CW type. No connectedness or
nonemptiness hypothesis is needed. -/
theorem cwType_of_homotopyDomination (X : TopCat.{u}) (K : TopCat.{v}) [CWType K]
    (i : C(X, K)) (r : C(K, X))
    (hri : (r.comp i).Homotopic (ContinuousMap.id X)) : CWType X :=
  (sigmaCWApproximationHomotopyEquivOfDomination X K i r hri).symm.cwType

/-- A compact Euclidean neighborhood retract has CW type. The domination is the strict
retraction from a finite polyhedron supplied by the native ENR construction. -/
theorem cwType_of_compact_isEuclideanNeighborhoodRetract (X : Type u) [TopologicalSpace X]
    [CompactSpace X] [IsEuclideanNeighborhoodRetract X] : CWType X := by
  obtain ⟨κ, L, hL, i, r, hri⟩ :=
    IsEuclideanNeighborhoodRetract.exists_realization_retract.{u} X
  let : Finite (TauCeti.SetLike.Face L) := hL.to_subtype
  apply cwType_of_homotopyDomination (TopCat.of X) (TopCat.of (Realization L)) i r
  rw [hri]

/-- A positive-radius chart ball centred at a point in the chart contains that point. Its
complement therefore lies in the punctured space. -/
theorem chartBallComplement_subset_compl_singleton {X : Type u} {V : Type v}
    [TopologicalSpace X] [PseudoMetricSpace V] {e : OpenPartialHomeomorph X V} {b : X}
    {r : ℝ} (hb : b ∈ e.source) (hr : 0 < r) :
    (e.chartBall b r)ᶜ ⊆ ({b}ᶜ : Set X) :=
  fun _ hx hxb ↦ hx (hxb ▸ e.mem_chartBall_self hb hr)

section ChartBall

variable {X : Type u} {V : Type v} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [ProperSpace V]

/-- The endpoint of the chart push, corestricted to the literal chart-ball complement. -/
noncomputable def chartBallComplementRetraction [T2Space X]
    {e : OpenPartialHomeomorph X V} {b : X} {r : ℝ} (hb : b ∈ e.source) (heb : e b = 0)
    (hr : Metric.closedBall 0 r ⊆ e.target) :
    C(({b}ᶜ : Set X), ↥((e.chartBall b r)ᶜ)) :=
  ((ContinuousMap.subtypeVal _).comp (e.puncturedChartPushEndpoint hb heb hr)).codRestrict
    ((e.chartBall b r)ᶜ) fun x ↦ by
      change (e.puncturedChartPushEndpoint hb heb hr x : X) ∈ (e.chartBall b r)ᶜ
      simpa only [Set.mem_compl_iff, e.mem_chartBall, heb, mem_ball_zero_iff, not_and, not_lt] using
        e.le_norm_puncturedChartPushEndpoint hb heb hr x

/-- At time one the retraction reads in chart coordinates as the radial push. -/
theorem chartBallComplementRetraction_apply_chart [T2Space X]
    {e : OpenPartialHomeomorph X V} {b : X} {r : ℝ} (hb : b ∈ e.source) (heb : e b = 0)
    (hr : Metric.closedBall 0 r ⊆ e.target) (x : ({b}ᶜ : Set X)) (hx : (x : X) ∈ e.source) :
    e (chartBallComplementRetraction hb heb hr x : X) = puncturedBallPush r 1 (e x) := by
  simpa only [chartBallComplementRetraction, ContinuousMap.coe_codRestrict_apply,
    ContinuousMap.comp_apply, ContinuousMap.subtypeVal_apply] using
    e.puncturedChartPushEndpoint_apply_chart hb heb hr x hx

/-- The chart-ball retraction is a strict left inverse to the actual inclusion. -/
@[simp]
theorem chartBallComplementRetraction_inclusion [T2Space X]
    {e : OpenPartialHomeomorph X V} {b : X} {r : ℝ} (hb : b ∈ e.source) (heb : e b = 0)
    (hr0 : 0 < r) (hr : Metric.closedBall 0 r ⊆ e.target) (x : ↥((e.chartBall b r)ᶜ)) :
    chartBallComplementRetraction hb heb hr
      (ContinuousMap.inclusion (chartBallComplement_subset_compl_singleton hb hr0) x) = x := by
  have hx : (x : X) ∈ e.source → r ≤ ‖e x‖ := by
    simpa only [Set.mem_compl_iff, e.mem_chartBall, heb, mem_ball_zero_iff, not_and, not_lt]
      using x.property
  have hcoe : (ContinuousMap.inclusion (chartBallComplement_subset_compl_singleton hb hr0) x : X) =
      x := by
    simpa only [ContinuousMap.comp_apply, ContinuousMap.subtypeVal_apply] using
      congrArg (fun f : C(↥((e.chartBall b r)ᶜ), X) ↦ f x)
        (ContinuousMap.subtypeVal_comp_inclusion (chartBallComplement_subset_compl_singleton hb hr0))
  apply Subtype.ext
  simpa only [chartBallComplementRetraction, ContinuousMap.coe_codRestrict_apply,
    ContinuousMap.comp_apply, ContinuousMap.subtypeVal_apply, hcoe] using
    e.coe_puncturedChartPushEndpoint_of_le_norm hb heb hr
      (ContinuousMap.inclusion (chartBallComplement_subset_compl_singleton hb hr0) x) hx

/-- The literal chart-ball complement is a Euclidean neighborhood retract. -/
theorem isEuclideanNeighborhoodRetract_chartBallComplement [IsEuclideanNeighborhoodRetract X]
    {e : OpenPartialHomeomorph X V} {b : X} {r : ℝ} (hb : b ∈ e.source) (heb : e b = 0)
    (hr0 : 0 < r) (hr : Metric.closedBall 0 r ⊆ e.target) :
    IsEuclideanNeighborhoodRetract ↥((e.chartBall b r)ᶜ) := by
  let : IsEuclideanNeighborhoodRetract ({b}ᶜ : Set X) :=
    show IsEuclideanNeighborhoodRetract
      (⟨({b}ᶜ : Set X), isClosed_singleton.isOpen_compl⟩ : TopologicalSpace.Opens X) from
        inferInstance
  exact IsEuclideanNeighborhoodRetract.of_retract
    (ContinuousMap.inclusion (chartBallComplement_subset_compl_singleton hb hr0))
    (chartBallComplementRetraction hb heb hr)
    (chartBallComplementRetraction_inclusion hb heb hr0 hr)

/-- A compact ENR has CW-type chart-ball complements, with no triangulability assumption. -/
theorem cwType_chartBallComplement [CompactSpace X] [IsEuclideanNeighborhoodRetract X]
    {e : OpenPartialHomeomorph X V} {b : X} {r : ℝ} (hb : b ∈ e.source) (heb : e b = 0)
    (hr0 : 0 < r) (hr : Metric.closedBall 0 r ⊆ e.target) :
    CWType ↥((e.chartBall b r)ᶜ) := by
  let : CompactSpace ↥((e.chartBall b r)ᶜ) := isCompact_iff_compactSpace.1
    (e.isOpen_chartBall b r).isClosed_compl.isCompact
  let : IsEuclideanNeighborhoodRetract ↥((e.chartBall b r)ᶜ) :=
    isEuclideanNeighborhoodRetract_chartBallComplement hb heb hr0 hr
  exact cwType_of_compact_isEuclideanNeighborhoodRetract _

end ChartBall

end TauCeti
