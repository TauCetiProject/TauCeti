/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.PadicTest.Tilt.Covering
public import TauCeti.RingTheory.Perfectoid.PadicTest.Tilt.Coefficients
public import TauCeti.RingTheory.Perfectoid.PadicTest.Tilt.KillingMaps
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison.Corepresentable

/-!
# Cohomology of represented points of a tilted test

Let `c` be a `p`-adic test. Tilting sends a point of `c` on tests to a point of its tilt `c♭` in
tilts of tests (`TauCeti.PadicTest.tiltPointsComparison`). Both point functors are corepresented,
so by the Yoneda lemma the comparison of their cohomology along the tilt functor is bijective: in
degree zero both sides are the coefficient value at `c♭`, and in positive degrees both vanish.
This is the represented case of acyclicity along the tilt.

* `TauCeti.PadicTest.tiltPointsComparison`: points of a test as points of its tilt.
* `TauCeti.PadicTest.isExtComparisonBijective_tiltPointsComparison`: the represented case of
  acyclicity along the tilt.

## Provenance

Adapted from the represented case of `New.Variety.exists_isPointwiseSurjective_and_isAcyclicAt`
in `src/Lib/PadicComparison/Descent/AlmostDescent.lean` of
`leanprover-community/riemann-hypothesis` at `bc0e48a9c6` (Apache 2.0, descended from
`lsernau/grh-lean`).
-/

public section

universe u t t'

open CategoryTheory CategoryTheory.Functor

namespace TauCeti.PadicTest

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] [Fact ¬IsUnit (p : R)]

/-- A point of a test induces a point of its tilt. -/
@[expose] noncomputable def tiltPointsComparison (c : PadicTest p R) :
    coyoneda.obj (Opposite.op c) ⟶ tilt ⋙ coyoneda.obj (Opposite.op (tilt.obj c)) where
  app _ := TypeCat.ofHom fun f ↦ tilt.map f
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun x ↦ tilt.map_comp x f

/-- The comparison along `tilt` from the points of the tilt of a test to the points of the test
is bijective in every degree: both functors are corepresented, so in degree zero the comparison
is the identity of the coefficient value at the tilt, and both sides vanish in positive
degrees. -/
theorem isExtComparisonBijective_tiltPointsComparison
    [HasExt.{t} (CommAlgCat.{u} (PreTilt R p) ⥤ AddCommGrpCat.{u})]
    [HasExt.{t'} (PadicTest p R ⥤ AddCommGrpCat.{u})]
    (F : CommAlgCat.{u} (PreTilt R p) ⥤ AddCommGrpCat.{u}) (c : PadicTest p R) :
    IsExtComparisonBijective.{t, t'} tilt (𝟙 (tilt ⋙ F))
      (freeComparisonMap tilt (tiltPointsComparison c)) := by
  refine (CorepresentableBy.isExtComparisonBijective_iff_of_corepresentable
      (CorepresentableBy.coyoneda (Opposite.op (tilt.obj c)))
      (CorepresentableBy.coyoneda (Opposite.op c)) tilt (𝟙 (tilt ⋙ F))
      (tiltPointsComparison c)).2 ?_
  change Function.Bijective (fun x : F.obj (tilt.obj c) ↦ F.map (tilt.map (𝟙 c)) x)
  rw [(tilt (p := p) (R := R)).map_id c, F.map_id]
  exact Function.bijective_id

end TauCeti.PadicTest
