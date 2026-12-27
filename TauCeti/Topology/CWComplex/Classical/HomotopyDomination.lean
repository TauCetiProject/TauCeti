/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.CWApproximation.Sigma
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.EulerCharacteristic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.EuclideanNeighborhoodRetract
public import TauCeti.Topology.Homotopy.DeformationRetract
public import TauCeti.Topology.Homotopy.Punctured.Chart

/-!
# CW type from homotopy domination

A space homotopy dominated by a space of CW type has CW type. More precisely, its native
sigma-CW approximation map is the forward map of a homotopy equivalence. Compact Euclidean
neighborhood retracts therefore have CW type through their strict retractions from finite
polyhedra.

## References

* J. P. May, *A Concise Course in Algebraic Topology*, Chapter 10, Problem 3.
* A. Hatcher, *Algebraic Topology*, Proposition 4C.3.
-/

public section

open AbstractSimplicialComplex Metric Set Topology

universe u

namespace TauCeti

/-- The native sigma-CW approximation of a space homotopy dominated by a space of CW type is a
homotopy equivalence, with the approximation map itself as forward map. -/
noncomputable def sigmaCWApproximationHomotopyEquivOfDomination
    (X K : TopCat.{u}) [CWType K] (i : C(X, K)) (r : C(K, X))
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
    (X K : TopCat.{u}) [CWType K] (i : C(X, K)) (r : C(K, X))
    (hri : (r.comp i).Homotopic (ContinuousMap.id X)) :
    (sigmaCWApproximationHomotopyEquivOfDomination X K i r hri).toFun =
      (sigmaCWApproximationMap X).hom :=
  by simp [sigmaCWApproximationHomotopyEquivOfDomination]

/-- A space homotopy dominated by a space of CW type has CW type. No connectedness or
nonemptiness hypothesis is needed. -/
theorem cwType_of_homotopyDomination (X K : TopCat.{u}) [CWType K]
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

section ChartBall

variable {X V : Type u} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [ProperSpace V]

/-- The literal complement of the image of an open chart ball. -/
def chartBallComplement (e : OpenPartialHomeomorph X V) (r : ℝ) : Set X :=
  (e.symm '' Metric.ball 0 r)ᶜ

omit [NormedSpace ℝ V] [ProperSpace V] in
theorem mem_chartBallComplement_iff {e : OpenPartialHomeomorph X V} {r : ℝ}
    (hr : Metric.closedBall 0 r ⊆ e.target) {x : X} :
    x ∈ chartBallComplement e r ↔ (x ∈ e.source → r ≤ ‖e x‖) := by
  constructor
  · intro hx hxs
    apply not_lt.mp
    intro hnorm
    exact hx ⟨e x, (mem_ball_zero_iff.2 hnorm), e.left_inv hxs⟩
  · intro hx
    rintro ⟨y, hy, hxy⟩
    have hyt : y ∈ e.target := hr (Metric.ball_subset_closedBall hy)
    have hxs : x ∈ e.source := hxy ▸ e.map_target hyt
    have hexy : e x = y := by rw [← hxy, e.right_inv hyt]
    apply (not_lt_of_ge (hx hxs))
    rw [hexy]
    exact mem_ball_zero_iff.1 hy

omit [NormedSpace ℝ V] [ProperSpace V] in
theorem chartBallComplement_subset_compl_singleton {e : OpenPartialHomeomorph X V} {b : X}
    {r : ℝ} (hb : b ∈ e.source) (heb : e b = 0) (hr : 0 < r) :
    chartBallComplement e r ⊆ ({b}ᶜ : Set X) := by
  intro x hx
  rw [Set.mem_compl_iff, Set.mem_singleton_iff]
  intro hxb
  subst x
  apply hx
  refine ⟨e b, ?_, e.left_inv hb⟩
  simpa [heb, mem_ball_zero_iff] using hr

omit [NormedSpace ℝ V] [ProperSpace V] in
/-- The actual inclusion of the chart-ball complement into the punctured space. -/
def chartBallComplementInclusion {e : OpenPartialHomeomorph X V} {b : X} {r : ℝ}
    (hb : b ∈ e.source) (heb : e b = 0) (hr : 0 < r) :
    C(chartBallComplement e r, ({b}ᶜ : Set X)) where
  toFun x := ⟨x, chartBallComplement_subset_compl_singleton hb heb hr x.property⟩
  continuous_toFun := continuous_subtypeVal.subtype_mk _

/-- The endpoint of the chart push, corestricted to the literal chart-ball complement. -/
noncomputable def chartBallComplementRetraction [T2Space X]
    {e : OpenPartialHomeomorph X V} {b : X} {r : ℝ} (hb : b ∈ e.source) (heb : e b = 0)
    (hr : Metric.closedBall 0 r ⊆ e.target) :
    C(({b}ᶜ : Set X), chartBallComplement e r) := by
  let g := (e.exists_homotopyRel_compl_singleton hb heb hr).choose
  exact
    { toFun := fun x ↦ ⟨g x, (mem_chartBallComplement_iff hr).2
          ((e.exists_homotopyRel_compl_singleton hb heb hr).choose_spec.2 x)⟩
      continuous_toFun := (continuous_subtypeVal.comp g.continuous).subtype_mk _ }

/-- The chart-ball retraction is a strict left inverse to the actual inclusion. -/
@[simp]
theorem chartBallComplementRetraction_inclusion [T2Space X]
    {e : OpenPartialHomeomorph X V} {b : X} {r : ℝ} (hb : b ∈ e.source) (heb : e b = 0)
    (hr0 : 0 < r) (hr : Metric.closedBall 0 r ⊆ e.target) (x : chartBallComplement e r) :
    chartBallComplementRetraction hb heb hr (chartBallComplementInclusion hb heb hr0 x) = x := by
  apply Subtype.ext
  simpa [chartBallComplementRetraction, chartBallComplementInclusion] using congrArg Subtype.val
    ((e.exists_homotopyRel_compl_singleton hb heb hr).choose_spec.choose.fst_eq_snd
      ((mem_chartBallComplement_iff hr).1 x.property)).symm

/-- The literal chart-ball complement is a Euclidean neighborhood retract. -/
theorem isEuclideanNeighborhoodRetract_chartBallComplement [IsEuclideanNeighborhoodRetract X]
    {e : OpenPartialHomeomorph X V} {b : X} {r : ℝ} (hb : b ∈ e.source) (heb : e b = 0)
    (hr0 : 0 < r) (hr : Metric.closedBall 0 r ⊆ e.target) :
    IsEuclideanNeighborhoodRetract (chartBallComplement e r) := by
  let : IsEuclideanNeighborhoodRetract ({b}ᶜ : Set X) :=
    show IsEuclideanNeighborhoodRetract
      (⟨({b}ᶜ : Set X), isClosed_singleton.isOpen_compl⟩ : TopologicalSpace.Opens X) from
        inferInstance
  exact IsEuclideanNeighborhoodRetract.of_retract (chartBallComplementInclusion hb heb hr0)
    (chartBallComplementRetraction hb heb hr)
    (chartBallComplementRetraction_inclusion hb heb hr0 hr)

/-- A compact ENR has CW-type chart-ball complements, with no triangulability assumption. -/
theorem cwType_chartBallComplement [CompactSpace X] [IsEuclideanNeighborhoodRetract X]
    {e : OpenPartialHomeomorph X V} {b : X} {r : ℝ} (hb : b ∈ e.source) (heb : e b = 0)
    (hr0 : 0 < r) (hr : Metric.closedBall 0 r ⊆ e.target) :
    CWType (chartBallComplement e r) := by
  let : CompactSpace (chartBallComplement e r) := isCompact_iff_compactSpace.1
    (e.isOpen_image_symm_of_subset_target Metric.isOpen_ball
      (Metric.ball_subset_closedBall.trans hr)).isClosed_compl.isCompact
  let : IsEuclideanNeighborhoodRetract (chartBallComplement e r) :=
    isEuclideanNeighborhoodRetract_chartBallComplement hb heb hr0 hr
  exact cwType_of_compact_isEuclideanNeighborhoodRetract _

end ChartBall

end TauCeti
