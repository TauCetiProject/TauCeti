/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Polyhedron.Gauge
public import TauCeti.Topology.PL.FiniteInf
import Mathlib.Tactic.TypeStar
import TauCeti.Topology.Algebra.ContinuousAffineEquiv
import TauCeti.Topology.Algebra.Group.Neighborhood

/-!
# Piecewise-linear gauges of convex polyhedra

The Minkowski functional of an absorbent convex polyhedron is piecewise linear on the whole
ambient space. It is the maximum of zero and the linear forms in a normalized half-space
description. The result includes unbounded polyhedra and redundant inequalities.

Translating the polyhedron gives a piecewise-linear radial coordinate about any interior point.
Such coordinates can be used to extend piecewise-linear maps from the boundary of a convex
polygon to its interior.

## Main results

* `TauCeti.IsConvexPolyhedron.isPLOn_gauge_of_absorbent` applies to absorbent polyhedra.
* `TauCeti.IsConvexPolyhedron.isPLOn_gauge` gives the result for a neighbourhood of zero.
* `TauCeti.IsConvexPolyhedron.isPLOn_gauge_preimage_add_sub` allows any interior centre.

## References

* C. P. Rourke and B. J. Sanderson, *Introduction to Piecewise-Linear Topology*,
  Springer (1972), Chapter 2, Pseudo-Radial Projection.
* `Mathlib.Analysis.Convex.Gauge` for `gauge_def'` and `Absorbent.gauge_set_nonempty`.
* `TauCeti.Topology.PL.FiniteInf` for `Finset.isPLOn_infAffine`.
-/

public section

open Set Topology

namespace TauCeti

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- The gauge of an absorbent convex polyhedron is piecewise linear everywhere. -/
theorem IsConvexPolyhedron.isPLOn_gauge_of_absorbent {P : Set E} (hP : IsConvexPolyhedron P)
    (habs : Absorbent ℝ P) : IsPLOn (gauge P) univ := by
  obtain ⟨n, L, hnormalized⟩ := hP.exists_eq_setOf_forall_le_one habs
  let A : Option (Fin n) → E →ᴬ[ℝ] ℝ :=
    Option.elim' 0 (fun i => -(L i).toContinuousAffineMap)
  let N : ℝ →ᴬ[ℝ] ℝ := (-ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap
  refine ((isPLOn_continuousAffineMap N univ).comp
    (Finset.isPLOn_infAffine Finset.univ Finset.univ_nonempty A) (mapsTo_univ _ _)).congr ?_
  intro x _
  have hA (i : Option (Fin n)) : -(A i x) = i.elim 0 (fun j => L j x) := by
    cases i <;> simp [A]
  rw [hnormalized, gauge_setOf_forall_le_one L]
  simp only [Function.comp_apply, N, ContinuousLinearMap.coe_toContinuousAffineMap,
    neg_apply, ContinuousLinearMap.id_apply]
  simpa only [OrderIso.neg_apply, OrderDual.ofDual_toDual, Finset.ofDual_inf',
    Function.comp_def, hA] using
    (congrArg OrderDual.ofDual
      (map_finset_inf' (OrderIso.neg ℝ) Finset.univ_nonempty (fun i => A i x))).symm

variable [ContinuousSMul ℝ E] {P : Set E}

/-- The gauge of a polyhedral neighbourhood of zero is piecewise linear everywhere. -/
theorem IsConvexPolyhedron.isPLOn_gauge (hP : IsConvexPolyhedron P)
    (hzero : P ∈ 𝓝 (0 : E)) : IsPLOn (gauge P) univ :=
  hP.isPLOn_gauge_of_absorbent (absorbent_nhds_zero hzero)

/-- The gauge of a convex polyhedron centred at an interior point gives a piecewise-linear
radial coordinate on the whole ambient space. -/
theorem IsConvexPolyhedron.isPLOn_gauge_preimage_add_sub [ContinuousConstVAdd E E]
    (hP : IsConvexPolyhedron P) {p : E} (hp : P ∈ 𝓝 p) :
    IsPLOn (fun x => gauge ((p + ·) ⁻¹' P) (x - p)) univ := by
  let A := ContinuousAffineEquiv.constVAdd ℝ E p
  have hA : ⇑A = (p + ·) := by
    simp only [A, ContinuousAffineEquiv.coe_constVAdd, vadd_eq_add]
  have hAsymm (x : E) : A.symm x = x - p := by
    simp only [A, ContinuousAffineEquiv.constVAdd_symm, ContinuousAffineEquiv.coe_constVAdd,
      vadd_eq_add, sub_eq_add_neg, add_comm (-p) x]
  have hzero : A ⁻¹' P ∈ 𝓝 (0 : E) := by
    simpa only [hA] using preimage_add_mem_nhds_zero hp
  have hpoly : IsConvexPolyhedron (A ⁻¹' P) := by
    simpa only [ContinuousAffineEquiv.coe_toContinuousAffineMap] using
      hP.preimage A.toContinuousAffineMap
  refine ((hpoly.isPLOn_gauge hzero).comp
    (isPLOn_continuousAffineMap A.symm.toContinuousAffineMap univ) (mapsTo_univ _ _)).congr ?_
  intro x _
  simp only [Function.comp_apply, ContinuousAffineEquiv.coe_toContinuousAffineMap, hAsymm, hA]

end TauCeti
