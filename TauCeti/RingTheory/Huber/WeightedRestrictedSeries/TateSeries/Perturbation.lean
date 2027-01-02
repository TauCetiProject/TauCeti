/-
Copyright (c) 2026 The Tau Ceti Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.TateSeries.Basic
import TauCeti.RingTheory.Huber.UnitGroup
import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Complete
import TauCeti.Topology.Algebra.Ring.Ideal

/-!
# Perturbing systems of restricted series

Over a complete Hausdorff Huber ring, `TauCeti.Huber.tateSeries.eventually_isUnit_mk_jacobian`
shows that if the Jacobian determinant is a unit modulo the equations, this remains true
modulo the new equations after sufficiently small changes of all the series.

## References

* R. Huber, *Étale Cohomology of Rigid Analytic Varieties and Adic Spaces*,
  Corollary 1.7.2(i), p. 85 (Jacobian assertion for unit weights).
-/

public section

open Filter Topology

namespace TauCeti.Huber.tateSeries

/-- Over a complete Hausdorff Huber ring, if the Jacobian determinant of a square system of
restricted series is invertible modulo its equations, the same holds for all nearby systems. -/
theorem eventually_isUnit_mk_jacobian {A : Type*} [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [IsHuberRing A] [CompleteSpace A] [T2Space A]
    {N : ℕ} {F : Fin N → tateSeries N A}
    (hF : IsUnit (Ideal.Quotient.mk (Ideal.span (Set.range F)) (jacobian F))) :
    ∀ᶠ G in 𝓝 F, IsUnit (Ideal.Quotient.mk (Ideal.span (Set.range G)) (jacobian G)) :=
  (continuous_jacobian.prodMk continuous_id).continuousAt.eventually
    (Ideal.Quotient.eventually_isUnit_mk_span_range isOpen_setOf_isUnit hF)

end TauCeti.Huber.tateSeries
