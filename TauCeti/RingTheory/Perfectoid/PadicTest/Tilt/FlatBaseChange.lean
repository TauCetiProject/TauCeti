/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.PadicTest.FlatBaseChange
public import TauCeti.RingTheory.Perfectoid.PadicTest.HomTilt

/-!
# Flat base change for points in tilts of tests

Let `B` be a perfect `PreTilt R p`-algebra. Letting `Ainf = W(PreTilt R p)` act on `R` through
Fontaine's map and on `W(B)` through functoriality, the functor of points of `B` in tilts of
`p`-adic tests is corepresented on tests by the `R`-algebra `R ⊗[Ainf] W(B)`
(`TauCeti.PadicTest.homTiltIso`). Flat base change for represented functors on tests
(`TauCeti.PadicTest.hasFlatBaseChange_algFunctor_coyoneda`) then shows that the free abelian
functor on the points of `B` in tilts of tests has flat base change. Almost descent applies this
to the Čech objects of a perfect algebra.

* `TauCeti.PadicTest.hasFlatBaseChange_homTilt`: flat base change for the points of `B`.

## Provenance

Adapted from `New.Variety.hasFlatBaseChange_of_iso_reprBy` in
`src/Lib/PadicComparison/Descent/TestCovers.lean` of `leanprover-community/riemann-hypothesis` at
`bc0e48a9c6` (Apache 2.0, descended from `lsernau/grh-lean`).
-/

public section

universe u t

open CategoryTheory CategoryTheory.Functor

namespace TauCeti.PadicTest

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]

/-- The free abelian functor on the points of a perfect `PreTilt R p`-algebra `B` in tilts of
`p`-adic tests has flat base change, for `R` that is `p`-adically complete with `p` not a
unit. -/
theorem hasFlatBaseChange_homTilt [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R]
    [HasExt.{t} (PadicTest p R ⥤ AddCommGrpCat.{u})]
    (B : Type u) [CommRing B] [PerfectRing B p] [Algebra (PreTilt R p) B] :
    HasFlatBaseChange.{t} (homTilt (p := p) (R := R) B ⋙ AddCommGrpCat.free) := by
  -- the actions of `W(PreTilt R p)` through Fontaine's map and through functoriality
  let _ : Algebra (WittVector p (PreTilt R p)) R := (WittVector.fontaineTheta R p).toAlgebra
  let _ : Algebra (WittVector p (PreTilt R p)) (WittVector p B) :=
    (WittVector.map (algebraMap (PreTilt R p) B)).toAlgebra
  exact HasFlatBaseChange.of_iso (isoWhiskerRight (homTiltIso rfl B rfl).symm _)
    (hasFlatBaseChange_algFunctor_coyoneda _)

end TauCeti.PadicTest
