/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.PadicTest.Tilt.Coefficients
public import TauCeti.RingTheory.Perfectoid.PadicTest.PrimitiveMap
public import TauCeti.Algebra.Category.CommAlgCat.BaseChange

/-!
# The primitive map of coefficient algebras

For a test ring `A`, the locally constant functions on `Spec A` with values in a ring `S` form an
`S`-algebra, functorial in `A` (`TauCeti.TestRingCat.locallyConstantAlgebra`). For a `p`-adic test
over `R`, `TauCeti.PadicTest.primitiveMap` sends a locally constant `𝔽_p`-valued function on the
spectrum of the generic ring to the tilt of the test. This file assembles these maps into a natural
transformation of functors to `PreTilt R p`-algebras, from the locally constant functions on the
generic test, extended to `PreTilt R p`, to the tilt functor.

* `TauCeti.TestRingCat.locallyConstantAlgebra`: locally constant functions on the spectrum.
* `TauCeti.PadicTest.tiltLocallyConstant`: the `𝔽_p`-valued functions extended to the base tilt.
* `TauCeti.PadicTest.primitiveAlgebraMap`: the natural primitive map to the tilt.
* `TauCeti.PadicTest.primitiveAlgebraMap_app_hom`: its components are the primitive maps.

## Provenance

Adapted from `New.Variety.oFlatLocConst` and `New.Variety.primitiveMap` in
`src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean` of
`leanprover-community/riemann-hypothesis` at `bc0e48a9c6` (Apache 2.0, descended from
`lsernau/grh-lean`).
-/

public section

universe u

open CategoryTheory

namespace TauCeti.TestRingCat

/-- Locally constant functions on the spectrum of a test ring, valued in a base ring. -/
@[expose]
def locallyConstantAlgebra (S : Type) [CommRing S] : TestRingCat.{u} ⥤ CommAlgCat.{u} S where
  obj A := CommAlgCat.of S (LocallyConstant (PrimeSpectrum A.obj) S)
  map f := CommAlgCat.ofHom (LocallyConstant.comapₐ S
    ⟨PrimeSpectrum.comap f.hom.hom, PrimeSpectrum.continuous_comap _⟩)
  map_id A := CommAlgCat.hom_ext (by ext x q; simp)
  map_comp f g := CommAlgCat.hom_ext (by ext x q; simp)

end TauCeti.TestRingCat

namespace TauCeti.PadicTest

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] [Fact ¬IsUnit (p : R)]
  [Algebra (ZMod p) (PreTilt R p)]

/-- Locally constant functions with values in `ZMod p`, extended to the tilt of the base ring. -/
noncomputable abbrev tiltLocallyConstant :
    TestRingCat.{u} ⥤ CommAlgCat.{u} (PreTilt R p) :=
  TestRingCat.locallyConstantAlgebra.{u} (ZMod p) ⋙
    CommAlgCat.extendScalars (ZMod p) (PreTilt R p)

/-- The primitive map from the locally constant coefficient algebra on the generic fibre
of a test to the tilt of the test. -/
noncomputable def primitiveAlgebraMap :
    genericTest (p := p) (R := R) ⋙ tiltLocallyConstant (p := p) (R := R) ⟶ tilt where
  app c := CommAlgCat.ofHom c.primitiveMap
  naturality _ _ f := CommAlgCat.hom_ext <| AlgHom.ext fun z ↦
    (tiltAlgHom_primitiveMap f z).symm

/-- The component of the primitive algebra map at a test is the primitive map on its rings. -/
theorem primitiveAlgebraMap_app_hom (c : PadicTest p R) :
    (primitiveAlgebraMap.app c).hom = c.primitiveMap := by
  change (CommAlgCat.ofHom c.primitiveMap).hom = c.primitiveMap
  exact CommAlgCat.hom_ofHom c.primitiveMap

end TauCeti.PadicTest
