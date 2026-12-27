/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.Dimension
public import TauCeti.LinearAlgebra.CliffordAlgebra.Basic
public import TauCeti.LinearAlgebra.CliffordAlgebra.Vectors.Basic
public import Mathlib.LinearAlgebra.CliffordAlgebra.Star
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.Algebra.Star
public import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# Topology on Clifford algebras

This file gives a Clifford algebra its module topology, making it a topological additive group.
Over a topological ring, multiplication is continuous when the Clifford algebra is a finite module.
The topology is Hausdorff when the base ring is Hausdorff with continuous addition and
multiplication, and the Clifford algebra is free. Clifford reverse, involution, and star are
continuous without these additional assumptions.

The topology is intrinsic: it depends only on the module structure of the Clifford algebra
together with the topology on the base ring, and does not use a basis, Pin or Spin groups, or their
actions. A basis appears only in the proof that the topology is Hausdorff.

## Main results

* `CliffordAlgebra.instTopologicalSpaceCliffordAlgebra` installs the module topology.
* `CliffordAlgebra.instIsTopologicalAddGroupCliffordAlgebra` makes addition continuous.
* `CliffordAlgebra.continuous_ι` proves continuity of the canonical generator when the vector
  module has its module topology.
* `CliffordAlgebra.continuous_algHom_apply` proves continuity of a Clifford representation
  evaluated at a fixed module element.
* `CliffordAlgebra.continuous_ιInv` proves continuity of the vector-part map under the same
  topology assumption when `2` is invertible.
* `CliffordAlgebra.continuous_even_linearMap` proves continuity of every linear map out of the
  even subalgebra, with its subspace topology, into a topological module.
* `QuadraticMap.Isometry.continuous_cliffordAlgebraMap` proves continuity of maps induced by
  quadratic isometries.
* `CliffordAlgebra.instIsTopologicalRingCliffordAlgebra` makes multiplication continuous.
* `CliffordAlgebra.instT2SpaceCliffordAlgebra` proves the topology is Hausdorff.
* `CliffordAlgebra.instLocallyCompactSpaceCliffordAlgebra` proves the topology is locally compact
  for a finite-dimensional space over a locally compact field in which `2` is invertible.
* `CliffordAlgebra.instSigmaCompactSpaceCliffordAlgebra` proves the topology is σ-compact under
  the same hypotheses with σ-compact in place of locally compact.
* `CliffordAlgebra.isClosedEmbedding_algebraMap` identifies the scalar field as a closed
  subspace over a Hausdorff topological field in which `2` is invertible.
* `CliffordAlgebra.continuous_reverse` and `CliffordAlgebra.continuous_involute` prove continuity
  of the two canonical Clifford involutions.
* `CliffordAlgebra.instContinuousStarCliffordAlgebra` packages continuity of Clifford star.
-/

public section


namespace CliffordAlgebra

open TauCeti

noncomputable section

universe u v


variable {R : Type u} [CommRing R] [TopologicalSpace R]
  {V : Type v} [AddCommGroup V] [Module R V]

/-- The canonical topology on a Clifford algebra is its module topology. -/
instance instTopologicalSpaceCliffordAlgebra (Q : QuadraticForm R V) :
    TopologicalSpace (CliffordAlgebra Q) :=
  moduleTopology R _

/-- The canonical generator into a Clifford algebra is continuous for the module topologies. -/
@[fun_prop]
theorem continuous_ι [TopologicalSpace V] [IsModuleTopology R V] (Q : QuadraticForm R V) :
    Continuous (ι Q) := by
  let _ : ContinuousAdd (CliffordAlgebra Q) := IsModuleTopology.toContinuousAdd R _
  exact IsModuleTopology.continuous_of_linearMap (ι Q)

/-- A Clifford representation evaluated at a fixed module element is continuous for the
canonical module topology on the Clifford algebra. -/
@[fun_prop]
theorem continuous_algHom_apply {S W : Type*} [CommRing S] [Algebra R S]
    [AddCommGroup W] [Module S W] [Module R W] [IsScalarTower R S W]
    [TopologicalSpace W] [ContinuousAdd W] [ContinuousSMul R W]
    {Q : QuadraticForm R V} (ρ : CliffordAlgebra Q →ₐ[R] Module.End S W) (w : W) :
    Continuous (fun a ↦ ρ a w) := by
  simpa [Function.comp_def, LinearMap.applyₗ_apply_apply] using
    IsModuleTopology.continuous_of_linearMap
    (((LinearMap.applyₗ (R := S) w).restrictScalars R).comp ρ.toLinearMap)

/-- The vector-part projection from a Clifford algebra is continuous for the module topologies. -/
@[fun_prop]
theorem continuous_ιInv [Invertible (2 : R)] [TopologicalSpace V] [IsModuleTopology R V]
    (Q : QuadraticForm R V) : Continuous (ιInv Q) := by
  let _ : ContinuousAdd V := IsModuleTopology.toContinuousAdd R V
  exact IsModuleTopology.continuous_of_linearMap (ιInv Q)

/-- Every linear map out of the even Clifford subalgebra, with its subspace topology, into a
topological module is continuous: it extends along the projection onto the degree-zero summand of
the `ZMod 2`-grading `evenOdd Q`, a linear map of the whole Clifford algebra. -/
@[fun_prop]
theorem continuous_even_linearMap {Q : QuadraticForm R V} {N : Type*} [AddCommGroup N]
    [Module R N] [TopologicalSpace N] [ContinuousAdd N] [ContinuousSMul R N]
    (φ : even Q →ₗ[R] N) : Continuous φ := by
  -- The projection onto the degree-zero summand of `evenOdd Q`, whose carrier is `even Q`.
  let π : CliffordAlgebra Q →ₗ[R] even Q :=
    DirectSum.component R (ZMod 2) (fun i ↦ evenOdd Q i) 0 ∘ₗ
      (DirectSum.decomposeLinearEquiv (evenOdd Q)).toLinearMap
  have hπ (x : even Q) : π x = x :=
    Subtype.ext (DirectSum.decompose_of_mem_same (evenOdd Q) x.property)
  refine ((IsModuleTopology.continuous_of_linearMap (φ ∘ₗ π)).comp
    continuous_subtypeVal).congr fun x ↦ ?_
  simp [hπ]

/-- The Clifford-algebra map induced by an isometry of quadratic spaces is continuous for the
canonical module topologies. -/
@[fun_prop]
theorem _root_.QuadraticMap.Isometry.continuous_cliffordAlgebraMap
    {W : Type*} [AddCommGroup W] [Module R W]
    {Q : QuadraticForm R V} {P : QuadraticForm R W} (f : Q →qᵢ P) :
    Continuous (CliffordAlgebra.map f) := by
  let _ : ContinuousAdd (CliffordAlgebra P) := IsModuleTopology.toContinuousAdd R _
  exact IsModuleTopology.continuous_of_linearMap (CliffordAlgebra.map f).toLinearMap

/-- Clifford reversal is continuous for the module topology. -/
@[fun_prop]
theorem continuous_reverse (Q : QuadraticForm R V) :
    Continuous (reverse (Q := Q) : CliffordAlgebra Q → CliffordAlgebra Q) := by
  let _ : ContinuousAdd (CliffordAlgebra Q) := IsModuleTopology.toContinuousAdd R _
  exact IsModuleTopology.continuous_of_linearMap (reverse (Q := Q))

/-- The Clifford grade involution is continuous for the module topology. -/
@[fun_prop]
theorem continuous_involute (Q : QuadraticForm R V) :
    Continuous (involute (Q := Q) : CliffordAlgebra Q → CliffordAlgebra Q) := by
  let _ : ContinuousAdd (CliffordAlgebra Q) := IsModuleTopology.toContinuousAdd R _
  exact IsModuleTopology.continuous_of_linearMap (involute (Q := Q)).toLinearMap

/-- Clifford star is continuous for the module topology. -/
instance instContinuousStarCliffordAlgebra (Q : QuadraticForm R V) :
    ContinuousStar (CliffordAlgebra Q) where
  continuous_star := by
    convert (continuous_reverse Q).comp (continuous_involute Q) using 1
    funext x
    exact star_def x

/-- A Clifford algebra is a topological additive group for its module topology. -/
instance instIsTopologicalAddGroupCliffordAlgebra (Q : QuadraticForm R V) :
    IsTopologicalAddGroup (CliffordAlgebra Q) :=
  IsModuleTopology.isTopologicalAddGroup R _

/-- The module topology on a free Clifford algebra over a Hausdorff ring with continuous addition
and multiplication is Hausdorff. -/
instance instT2SpaceCliffordAlgebra [IsTopologicalSemiring R] [T2Space R]
    (Q : QuadraticForm R V)
    [Module.Free R (CliffordAlgebra Q)] :
    T2Space (CliffordAlgebra Q) :=
  t2Space_moduleTopology

variable [IsTopologicalRing R]

/-- A Clifford algebra that is finite as a module is a topological ring for its module topology. -/
instance instIsTopologicalRingCliffordAlgebra (Q : QuadraticForm R V)
    [Module.Finite R (CliffordAlgebra Q)] :
    IsTopologicalRing (CliffordAlgebra Q) :=
  IsModuleTopology.isTopologicalRing R _

end

section LocallyCompact

variable {K V : Type*} [Field K] [TopologicalSpace K] [IsTopologicalSemiring K]
  [LocallyCompactSpace K] [Invertible (2 : K)] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- The Clifford algebra of a finite-dimensional space over a locally compact field in which `2`
is invertible is locally compact for its module topology, being finite-dimensional. -/
instance instLocallyCompactSpaceCliffordAlgebra (Q : QuadraticForm K V) :
    LocallyCompactSpace (CliffordAlgebra Q) :=
  locallyCompactSpace_moduleTopology

end LocallyCompact

section SigmaCompact

variable {K V : Type*} [Field K] [TopologicalSpace K] [IsTopologicalSemiring K]
  [SigmaCompactSpace K] [Invertible (2 : K)] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- The Clifford algebra of a finite-dimensional space over a σ-compact field in which `2` is
invertible is σ-compact for its module topology, being finite-dimensional. -/
instance instSigmaCompactSpaceCliffordAlgebra (Q : QuadraticForm K V) :
    SigmaCompactSpace (CliffordAlgebra Q) :=
  sigmaCompactSpace_moduleTopology

end SigmaCompact

section ScalarEmbedding

open Topology

variable {K V : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
  [Invertible (2 : K)] [AddCommGroup V] [Module K V]

/-- The scalar inclusion in a Clifford algebra is a closed embedding for its module topology. -/
theorem isClosedEmbedding_algebraMap (Q : QuadraticForm K V) :
    IsClosedEmbedding (algebraMap K (CliffordAlgebra Q)) := by
  -- the inclusion has a linear left inverse, which is continuous for the module topology, and the
  -- Clifford algebra is Hausdorff
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective
    (Algebra.linearMap K (CliffordAlgebra Q)) (LinearMap.ker_eq_bot.mpr (algebraMap_injective Q))
  exact Function.LeftInverse.isClosedEmbedding (f := p) (g := algebraMap K (CliffordAlgebra Q))
    (fun x ↦ LinearMap.congr_fun hp x) (IsModuleTopology.continuous_of_linearMap p)
    (IsModuleTopology.continuous_of_linearMap (Algebra.linearMap K (CliffordAlgebra Q)))

end ScalarEmbedding

end CliffordAlgebra
