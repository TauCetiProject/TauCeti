/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Topology.Homotopy.LocallyContractible
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Charts
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Basic
import TauCeti.Topology.Algebra.Module.LocallyContractible
import TauCeti.Topology.Algebra.PointTopology.Smooth.Chart
import TauCeti.Topology.Homotopy.LocallyContractible

/-!
# Local contractibility of the points of a smooth scheme

Let `K` be a complete nontrivially normed field that is a real topological vector space, such as
`ℝ` or `ℂ`, and let `X` be a smooth scheme over `K`. The implicit function theorem gives every point
of `X(K)` an open neighbourhood homeomorphic to an open subset of some `Kⁿ`, so `X(K)` is strongly
locally contractible: every point has a basis of contractible neighbourhoods. The relative dimension
of `X` need not be constant.
-/

public section

open AlgebraicGeometry CategoryTheory Topology
open scoped TauCeti.PointTopology TauCeti.SchemePointTopology

universe u

namespace TauCeti.SchemePointTopology

variable {K : Type u} [NontriviallyNormedField K] [CompleteSpace K] [Module ℝ K]
  [ContinuousSMul ℝ K] {X : Scheme.{u}}

/-- **The points of a smooth scheme are strongly locally contractible**, over a complete
nontrivially normed field that is a real topological vector space. -/
theorem stronglyLocallyContractibleSpace_of_smooth (f : X ⟶ Spec (.of K)) [Smooth f] :
    StronglyLocallyContractibleSpace (Points (R := K) f) := by
  refine .of_exists_isOpenEmbedding fun x ↦ ?_
  obtain ⟨A, i, hi, _, z, rfl⟩ := exists_mem_range_chartPoint f x
  have : Smooth (Spec.algebraMap K A) := hi ▸ inferInstance
  have : Algebra.Smooth K A := smooth_Spec_algebraMap_iff.1 this
  obtain ⟨e, -, -, hz, -⟩ := Algebra.Smooth.exists_openPartialHomeomorph_points z
  refine ⟨e.target, inferInstance, e.open_target.stronglyLocallyContractibleSpace,
    chartPoint f A i hi ∘ (↑) ∘ e.toHomeomorphSourceTarget.symm,
    (isOpenEmbedding_chartPoint f A i hi).comp
      (e.open_source.isOpenEmbedding_subtypeVal.comp
        e.toHomeomorphSourceTarget.symm.isOpenEmbedding),
    e.toHomeomorphSourceTarget ⟨z, hz⟩, ?_⟩
  simp

end TauCeti.SchemePointTopology
