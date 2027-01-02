/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.PadicTest.Primitive.Map
public import TauCeti.Algebra.Category.CommAlgCat.BaseChange
public import TauCeti.Algebra.Category.CommAlgCat.LocallyConstant
public import Mathlib.RingTheory.Flat.Basic
import TauCeti.RingTheory.Perfect.TensorProduct
import TauCeti.Topology.LocallyConstant.CharP

/-!
# The primitive map of coefficient algebras

For a `p`-adic test `c` over `R`, `TauCeti.PadicTest.primitiveMap` is the `PreTilt R p`-algebra map
`PreTilt R p ⊗[ZMod p] LC(Spec c.GenericRing, ZMod p) → c.TiltRing` extending
`locallyConstantToTiltRing`. This file assembles these maps into a natural transformation of
functors to `PreTilt R p`-algebras: its source sends a test to the `𝔽_p`-valued locally constant
functions on the spectrum of its generic ring (`CommRingCat.locallyConstantSpecAlgebra`), extended
to `PreTilt R p`, and its target is the tilt functor.

* `TauCeti.PadicTest.tiltLocallyConstant`: the `𝔽_p`-valued functions extended to the base tilt.
  Its values are perfect and flat over the base tilt
  (`TauCeti.PadicTest.perfectRing_tiltLocallyConstant`,
  `TauCeti.PadicTest.flat_tiltLocallyConstant`).
* `TauCeti.PadicTest.primitiveAlgebraMap`: the natural primitive map to the tilt.
* `TauCeti.PadicTest.primitiveAlgebraMap_app_hom`: its components are the primitive maps.

## Provenance

Adapted from `New.Variety.primitiveMap` in
`src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean` of
`leanprover-community/riemann-hypothesis` at `bc0e48a9c6` (Apache 2.0, descended from
`lsernau/grh-lean`).
-/

public section

universe u

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.PadicTest

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] [Fact ¬IsUnit (p : R)]
  [Algebra (ZMod p) (PreTilt R p)]

/-- Locally constant functions on the spectrum of a test ring with values in `ZMod p`, extended
to the tilt of the base ring. -/
noncomputable abbrev tiltLocallyConstant :
    TestRingCat.{u} ⥤ CommAlgCat.{u} (PreTilt R p) :=
  CommRingCat.isTestRing.ι ⋙ CommRingCat.locallyConstantSpecAlgebra.{0, u} (ZMod p) ⋙
    CommAlgCat.extendScalars (ZMod p) (PreTilt R p)

/-- The ring `R♭ ⊗ LC(Spec A, 𝔽_p)` is perfect. -/
instance perfectRing_tiltLocallyConstant (A : TestRingCat.{u}) :
    PerfectRing ((tiltLocallyConstant (p := p) (R := R)).obj A) p :=
  inferInstanceAs (PerfectRing
    (PreTilt R p ⊗[ZMod p] LocallyConstant (PrimeSpectrum A.obj) (ZMod p)) p)

/-- The algebra `R♭ ⊗ LC(Spec A, 𝔽_p)` is flat over `R♭`. -/
instance flat_tiltLocallyConstant (A : TestRingCat.{u}) :
    Module.Flat (PreTilt R p) ((tiltLocallyConstant (p := p) (R := R)).obj A) :=
  inferInstanceAs (Module.Flat (PreTilt R p)
    (PreTilt R p ⊗[ZMod p] LocallyConstant (PrimeSpectrum A.obj) (ZMod p)))

/-- The primitive map from the `𝔽_p`-valued locally constant functions on the generic test,
extended to `PreTilt R p`, to the tilt of the test. -/
noncomputable def primitiveAlgebraMap :
    genericTest (p := p) (R := R) ⋙ tiltLocallyConstant (p := p) (R := R) ⟶ tilt where
  app c := CommAlgCat.ofHom c.primitiveMap
  -- `tilt.map f` is `tiltAlgHom f` (`tilt_map`), and the source functor sends `f` to the identity
  -- of `PreTilt R p` tensored with pulling back along `genericRingMap f`
  -- (`genericTest_map_hom`, `locallyConstantSpecAlgebra_map_hom_apply`, `extendScalars_map_hom`);
  -- in these terms the square is `tiltAlgHom_primitiveMap`.
  naturality _ _ f := CommAlgCat.hom_ext <| AlgHom.ext fun z ↦
    (tiltAlgHom_primitiveMap f z).symm

/-- The component of the primitive algebra map at a test is the primitive map on its rings. -/
@[simp]
theorem primitiveAlgebraMap_app_hom (c : PadicTest p R) :
    (primitiveAlgebraMap.app c).hom = c.primitiveMap :=
  CommAlgCat.hom_ofHom c.primitiveMap

end TauCeti.PadicTest
