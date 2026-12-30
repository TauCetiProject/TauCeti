/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.NoSmallSubgroups
public import TauCeti.Topology.Algebra.PointTopology.Group
import Mathlib.Analysis.Matrix.Normed
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Topology
import TauCeti.Algebra.AlgebraicGroup.Representation.Embedding

/-!
# Affine groups of finite type have no small subgroups

Let `G = Spec H` be an affine group of finite type over a field `k`, and let `R` be a normed
commutative `k`-algebra whose norm is homogeneous under integer multiplication, for example `R = ℂ`.
Then some neighbourhood of `1` in `G(R)`, for the point topology, contains no nontrivial subgroup.
So a continuous homomorphism from a profinite group to `G(R)` has open kernel, and hence finite
image.

The proof embeds `G` in some `GLₙ`, whose points are the units of a normed ring.
-/

public section

open scoped Matrix.Norms.Operator

namespace TauCeti.PointTopology

universe u v

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {R : Type*} [NormedCommRing R] [NormSMulClass ℤ R] [Algebra k R]

/-- The points of an affine group of finite type with values in a normed ring such as `ℝ` or `ℂ`
have no small subgroups. -/
theorem hasNoSmallSubgroups : HasNoSmallSubgroups (WithConv (H →ₐ[k] R)) := by
  obtain ⟨M, n, b, hb⟩ := Comodule.exists_coordinateBialgHom_surjective (k := k) (H := H)
  have hGL : HasNoSmallSubgroups (Matrix.GeneralLinearGroup (Fin n) R) :=
    hasNoSmallSubgroups_units (Matrix (Fin n) (Fin n) R)
  exact ((GeneralLinear.pointsContinuousMulEquiv (k := k) n).hasNoSmallSubgroups_iff.mpr
    hGL).of_injective (BialgHom.mapDomain (Comodule.coordinateBialgHom (H := H) b))
      (BialgHom.continuous_mapDomain _).continuousAt
      (BialgHom.mapDomain_injective_of_surjective _ hb)

end TauCeti.PointTopology
