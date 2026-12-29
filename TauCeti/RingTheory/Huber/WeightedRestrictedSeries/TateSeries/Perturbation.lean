/-
Copyright (c) 2026 The Tau Ceti Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.TateSeries.Basic
import Mathlib.Topology.Instances.Matrix
import TauCeti.RingTheory.Huber.UnitGroup
import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Complete
import TauCeti.RingTheory.Ideal.Quotient.Coprime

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
    ∀ᶠ G in 𝓝 F, IsUnit (Ideal.Quotient.mk (Ideal.span (Set.range G)) (jacobian G)) := by
  rw [Ideal.Quotient.isUnit_mk_iff, Ideal.eq_top_iff_one] at hF
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp hF
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hx
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hy
  have hJ : Continuous (jacobian (N := N) (A := A)) := by
    rw [funext (jacobian_def (N := N) (A := A))]
    refine Continuous.matrix_det (continuous_matrix fun i j ↦ ?_)
    simp only [jacobianMatrix_apply]
    exact (continuous_pderiv j).comp (continuous_apply i)
  have hc : Continuous fun G : Fin N → tateSeries N A ↦
      jacobian G * a + ∑ i, c i * G i :=
    (hJ.mul continuous_const).add
      (continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i))
  have hu : IsUnit (jacobian F * a + ∑ i, c i * F i) := hxy.symm ▸ isUnit_one
  filter_upwards [hc.continuousAt (isOpen_setOf_isUnit.mem_nhds hu)] with G hG
  rw [Ideal.Quotient.isUnit_mk_iff]
  exact Ideal.eq_top_of_isUnit_mem _ (Submodule.mem_sup.mpr
    ⟨_, Ideal.mem_span_singleton.mpr (dvd_mul_right _ a), _,
      Ideal.mem_span_range_iff_exists_fun.mpr ⟨c, rfl⟩, rfl⟩) hG

end TauCeti.Huber.tateSeries
