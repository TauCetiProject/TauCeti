/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Jacquet
public import TauCeti.RepresentationTheory.Smooth.Basic
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Diagonal

/-!
# Smoothness of the Jacquet module

For a smooth representation `ρ` of `GL_m(K)`, the action `ρ.jacquetRep` of the diagonal torus
`m → Kˣ` on the unnormalised Jacquet module is smooth: it is a quotient of the restriction of `ρ`
along the continuous homomorphism `GeneralLinearGroup.diagonal`.

## Main results

* `Representation.isSmooth_jacquetRep`: the torus action on the Jacquet module is smooth.
-/

public section

open Matrix

namespace Representation

/-- The torus representation on the unnormalised Jacquet module of a smooth representation of
`GL_m(K)` is smooth. -/
instance isSmooth_jacquetRep {R K m V : Type*} [CommRing R] [Ring K] [TopologicalSpace K]
    [ContinuousMul K] [Fintype m] [LinearOrder m] [AddCommGroup V] [Module R V]
    (ρ : Representation R (GL m K) V) [IsSmooth ρ] : IsSmooth ρ.jacquetRep :=
  have : IsSmooth (ρ.comp (GeneralLinearGroup.diagonal (R := K) (n := m))) :=
    IsSmooth.comp TauCeti.continuous_diagGL
  IsSmooth.of_surjective (ρ := ρ.comp (GeneralLinearGroup.diagonal (R := K) (n := m)))
    ⟨Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype), fun t ↦
      LinearMap.ext fun v ↦ (ρ.jacquetRep_apply_mk t v).symm⟩
    (Coinvariants.mk_surjective _)

end Representation
