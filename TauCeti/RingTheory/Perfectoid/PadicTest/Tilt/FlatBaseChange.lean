/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.AffineDescent
public import TauCeti.RingTheory.Perfectoid.PadicTest.Covering
public import TauCeti.RingTheory.Perfectoid.PadicTest.HomTilt

/-!
# Flat base change for points in tilts of tests

Let `B` be a perfect `PreTilt R p`-algebra and let `Ainf = W(PreTilt R p)` act on `R` through
Fontaine's map and on `W(B)` through functoriality. The functor of points of `B` in tilts of
`p`-adic tests is corepresented on tests by the `R`-algebra `R ⊗[Ainf] W(B)`
(`TauCeti.PadicTest.homTiltIso`), and represented point functors are affinely covered because the
underlying-algebra functor of tests has covering points. Hence the free abelian functor on the
points of `B` in tilts of tests has flat base change. Almost descent applies this to the Čech
objects of a perfect algebra.

* `TauCeti.PadicTest.hasCoveringPoints_algFunctor`: the underlying-algebra functor of tests has
  covering points.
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

/-- The functor sending a test to its underlying algebra has covering points. -/
theorem hasCoveringPoints_algFunctor : HasCoveringPoints (algFunctor (p := p) (R := R)) := by
  apply (hasCoveringPoints_iff _).2
  intro A h
  have h' : ∃ c : PadicTest p R, Nonempty (A →ₐ[R] c.ProdRing) := by
    obtain ⟨c, ⟨f⟩⟩ := h
    exact ⟨c, ⟨f.hom⟩⟩
  obtain ⟨c, y, hy⟩ := exists_coveringPoint p h'
  refine ⟨c, CommAlgCat.ofHom y, fun d f ↦ ?_⟩
  obtain ⟨g, hg⟩ := hy d f.hom
  exact ⟨g, CommAlgCat.hom_ext hg⟩

/-- The free abelian functor on the points of a perfect algebra in tilts of tests has flat base
change. -/
theorem hasFlatBaseChange_homTilt [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R]
    [Algebra (WittVector p (PreTilt R p)) R] [HasExt.{t} (PadicTest p R ⥤ AddCommGrpCat.{u})]
    (hR : algebraMap (WittVector p (PreTilt R p)) R = WittVector.fontaineTheta R p)
    (B : Type u) [CommRing B] [PerfectRing B p] [Algebra (PreTilt R p) B]
    [Algebra (WittVector p (PreTilt R p)) (WittVector p B)]
    (hB : algebraMap (WittVector p (PreTilt R p)) (WittVector p B) =
      WittVector.map (algebraMap (PreTilt R p) B)) :
    HasFlatBaseChange.{t} (homTilt (p := p) (R := R) B ⋙ AddCommGrpCat.free) := by
  let ι := algFunctor (p := p) (R := R)
  have : ι.Full := ⟨fun f ↦ ⟨f.hom, by exact CommAlgCat.hom_ext rfl⟩⟩
  have : ι.Faithful := ⟨fun h ↦ congrArg CommAlgCat.Hom.hom h⟩
  exact HasFlatBaseChange.of_iso (Functor.isoWhiskerRight (homTiltIso hR B hB).symm _)
    ((isAffinelyCovered_coyoneda ι _).hasFlatBaseChange ι hasCoveringPoints_algFunctor)

end TauCeti.PadicTest
