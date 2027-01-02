/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Representation.Complexification
public import TauCeti.Geometry.Lie.Subgroup.ComplexDifferential
public import TauCeti.RepresentationTheory.GKModule.Irreducible.Admissible
public import TauCeti.Topology.Algebra.PointTopology.RealPoints.Model

/-!
# Harish-Chandra modules for the real points of an affine group

The compact group acts on the complexified Lie algebra by the adjoint action.
Compatibility with its differential uses the inclusion of the full maximal compact
subgroup. In particular a module remembers the action of the component group.

See Adams–Vogan, _Contragredient representations and characterizing the local
Langlands correspondence_, Proposition 4.6 and Definition 6.6.
-/

public noncomputable section

open TauCeti.Lie
open scoped Manifold

namespace TauCeti.RealPoints.Model

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

universe w

variable {H : Type*} [Semiring H] [HopfAlgebra ℝ H] (m : Model H)

/-- An irreducible admissible module with the differential of the full compact subgroup. -/
abbrev IrreducibleAdmissible :=
  TauCeti.GKModule.IrreducibleAdmissible.{w} ((complexAd 𝓘(ℝ, m.E) (points H)).comp m.K.subtype)
    (complexLieSubtype 𝓘(ℝ, m.E) 𝓘(ℝ, m.compactModel) m.K :
      GroupLieAlgebra 𝓘(ℝ, m.compactModel) m.K →ₗ[ℝ] m.complexLieAlgebra)

end TauCeti.RealPoints.Model
