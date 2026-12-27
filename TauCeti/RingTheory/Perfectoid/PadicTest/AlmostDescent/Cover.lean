/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.PadicTest.Tilt.Basic
public import TauCeti.RingTheory.Perfectoid.PadicTest.Tilt.Covering
public import TauCeti.Algebra.Category.CommAlgCat.TensorModule

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison.Corepresentable
/-!
# Acyclic covering points for tilt descent

For a functor `F` on algebras over `PreTilt R p`, an algebra `A` is *tilt acyclic* when the
cohomology of the points of `A` in tilts of tests, with coefficients `F` restricted along the tilt,
agrees with the cohomology over all algebras (`TauCeti.PadicTest.IsTiltAcyclic`). Tilts of tests
are tilt acyclic since the tilt functor is fully faithful
(`CategoryTheory.Functor.isExtComparisonBijective_coyoneda_obj`), and so is an algebra with no
point in any tilt and zero coefficient value
(`CategoryTheory.Functor.isExtComparisonBijective_coyoneda_of_isEmpty`). Using the covering test
of a perfect algebra, for the tensor coefficients `D ↦ D ⊗ M`, every perfect algebra maps to a
tilt acyclic perfect algebra through which every point in a tilt of a test factors. This is the
cover used in the Čech step of almost descent.

* `TauCeti.PadicTest.IsTiltAcyclic`: acyclicity along the tilt.
* `TauCeti.PadicTest.exists_isTiltAcyclic_cover`: an acyclic cover of a perfect algebra, for
  tensor coefficients.

## Provenance

Adapted from `New.Variety.exists_isPointwiseSurjective_and_isAcyclicAt` in
`src/Lib/PadicComparison/Descent/AlmostDescent.lean` of
`leanprover-community/riemann-hypothesis` at `bc0e48a9c6` (Apache 2.0, descended from
`lsernau/grh-lean`).
-/

public section

universe u t t'

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Functor CategoryTheory.Limits
open scoped TensorProduct

namespace TauCeti.PadicTest

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] [Fact ¬IsUnit (p : R)]
  [Perfectoid.IsIntegralPerfectoid p R]
  [HasExt.{t} (CommAlgCat.{u} (PreTilt R p) ⥤ AddCommGrpCat.{u})]
  [HasExt.{t'} (PadicTest p R ⥤ AddCommGrpCat.{u})]

/-- `A` is tilt acyclic for `F` when the comparison along `tilt`, from the cohomology of the points
of `A` with coefficients `F` to the cohomology of its points in tilts of tests, is bijective in
every degree. -/
abbrev IsTiltAcyclic (F : CommAlgCat.{u} (PreTilt R p) ⥤ AddCommGrpCat.{u})
    (A : CommAlgCat.{u} (PreTilt R p)) : Prop :=
  IsExtComparisonBijective.{t, t'} tilt (𝟙 (tilt ⋙ F))
    (𝟙 (tilt ⋙ (coyoneda.obj (Opposite.op A) ⋙ AddCommGrpCat.free)))

/-- For a module `M`, a perfect algebra admits a map to a perfect algebra that is tilt acyclic for
`D ↦ D ⊗ M` and through which every point in the tilt of a test factors. -/
theorem exists_isTiltAcyclic_cover (M : ModuleCat.{u} (PreTilt R p))
    (A : CommAlgCat.{u} (PreTilt R p)) [PerfectRing A p] :
    ∃ (D : CommAlgCat.{u} (PreTilt R p)) (_ : PerfectRing D p) (y : A ⟶ D),
      (∀ c : PadicTest p R, Function.Surjective (fun g : D ⟶ tilt.obj c ↦ y ≫ g)) ∧
        IsTiltAcyclic.{u, t, t'}
          (CommAlgCat.tensorModule (PreTilt R p) M ⋙ forget₂ _ AddCommGrpCat) D := by
  by_cases h : ∃ c : PadicTest p R, Nonempty (A ⟶ tilt.obj c)
  · have h' : ∃ c : PadicTest p R, Nonempty (A →ₐ[PreTilt R p] c.TiltRing) := by
      obtain ⟨c, ⟨f⟩⟩ := h
      exact ⟨c, ⟨f.hom⟩⟩
    obtain ⟨c, y, hy⟩ := exists_coveringTiltPoint h'
    refine ⟨tilt.obj c, c.perfectRing_tilt_and_exists_associated_untilt_isLeftRegular.1,
      CommAlgCat.ofHom y, ?_, tilt.isExtComparisonBijective_coyoneda_obj _ c⟩
    intro d g
    obtain ⟨f, hf⟩ := hy d g.hom
    refine ⟨tilt.map f, CommAlgCat.hom_ext ?_⟩
    -- `tilt.map f` is `ofHom (c.tiltAlgHom f)` and composition in `CommAlgCat` composes the
    -- underlying maps (`tilt_map`, `CommAlgCat.hom_comp`, which does not fire on `tilt.obj d`)
    exact hf
  · let D := CommAlgCat.of (PreTilt R p) PUnit.{u + 1}
    let y : A ⟶ D := CommAlgCat.ofHom default
    have hD (c : PadicTest p R) : IsEmpty (D ⟶ tilt.obj c) := ⟨fun g ↦ h ⟨c, ⟨y ≫ g⟩⟩⟩
    have hl (c : PadicTest p R) : IsEmpty (A ⟶ tilt.obj c) := ⟨fun g ↦ h ⟨c, ⟨g⟩⟩⟩
    exact ⟨D, ⟨Function.bijective_of_subsingleton _⟩, y, fun c g ↦ ((hl c).false g).elim,
      tilt.isExtComparisonBijective_coyoneda_of_isEmpty _ D hD
        (inferInstanceAs (Subsingleton (PUnit.{u + 1} ⊗[PreTilt R p] M)))⟩

end TauCeti.PadicTest
