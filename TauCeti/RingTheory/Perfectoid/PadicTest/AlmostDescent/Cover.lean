/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.PadicTest.AlmostDescent.Represented
public import TauCeti.RingTheory.Perfectoid.PadicTest.Tilt.Support
import TauCeti.Algebra.Homology.Ext.EquivFor

/-!
# Acyclic covering points for tilt descent

For a functor `F` on algebras over `PreTilt R p`, an algebra `A` is *tilt acyclic* when the
cohomology of the points of `A` in tilts of tests, with coefficients `F` restricted along the tilt,
agrees with the cohomology over all algebras (`TauCeti.PadicTest.IsTiltAcyclic`). Tilts of tests
are tilt acyclic, and so is an algebra with no point in any tilt and zero coefficient value. Using
the covering test of a perfect algebra, every perfect algebra maps to a tilt acyclic algebra
through which every point in a tilt of a test factors. This is the cover used in the Čech step
of almost descent.

* `TauCeti.PadicTest.IsTiltAcyclic`: acyclicity along the tilt.
* `TauCeti.PadicTest.isTiltAcyclic_tilt` and `TauCeti.PadicTest.isTiltAcyclic_of_isEmpty`: the
  two basic acyclic cases.
* `TauCeti.PadicTest.exists_isTiltAcyclic_cover`: an acyclic cover of a perfect algebra.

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

/-- The identity comparison for points of an algebra in the tilts of tests, with coefficients
obtained by restricting a functor on the tilt algebras. -/
abbrev IsTiltAcyclic (F : CommAlgCat.{u} (PreTilt R p) ⥤ AddCommGrpCat.{u})
    (A : CommAlgCat.{u} (PreTilt R p)) : Prop :=
  IsExtComparisonBijective.{t, t'} tilt (𝟙 (tilt ⋙ F))
    (𝟙 (tilt ⋙ (coyoneda.obj (Opposite.op A) ⋙ AddCommGrpCat.free)))

/-- The tilt of a test is acyclic because the tilt functor is fully faithful. -/
theorem isTiltAcyclic_tilt (F : CommAlgCat.{u} (PreTilt R p) ⥤ AddCommGrpCat.{u})
    (c : PadicTest p R) : IsTiltAcyclic.{u, t, t'} F (tilt.obj c) := by
  let Y := coyoneda.obj (Opposite.op (tilt.obj c))
  have : IsIso (tiltPointsComparison c) := by
    have (d : PadicTest p R) : IsIso ((tiltPointsComparison c).app d) :=
      (ConcreteCategory.isIso_iff_bijective _).2
        ⟨(tilt (p := p) (R := R)).map_injective, (tilt (p := p) (R := R)).map_surjective⟩
    exact NatIso.isIso_of_isIso_app _
  let e := Functor.isoWhiskerRight (asIso (tiltPointsComparison c)) AddCommGrpCat.free ≪≫
    Functor.associator tilt Y AddCommGrpCat.free
  refine (isExtComparisonBijective_iff _ _ _).2 <| forall_bijective_iff_forall_bijectiveUpTo.mpr
    fun r ↦ bijectiveUpTo_extComparison_of_iso tilt (𝟙 (tilt ⋙ F)) (Iso.refl _) e
      (by simp only [Iso.refl_hom, Functor.whiskerLeft_id', Category.comp_id]; rfl)
      (forall_bijective_iff_forall_bijectiveUpTo.mp
        (isExtComparisonBijective_tiltPointsComparison F c).bijective r)

omit [Perfectoid.IsIntegralPerfectoid p R] in
/-- If an algebra has no point in any tilt and the coefficient group at the algebra is zero,
its comparison is bijective. -/
theorem isTiltAcyclic_of_isEmpty (F : CommAlgCat.{u} (PreTilt R p) ⥤ AddCommGrpCat.{u})
    (A : CommAlgCat.{u} (PreTilt R p)) (h : ∀ c : PadicTest p R, IsEmpty (A ⟶ tilt.obj c))
    (hF : Subsingleton (F.obj A)) : IsTiltAcyclic.{u, t, t'} F A := by
  let Y := coyoneda.obj (Opposite.op A)
  have hzero : IsZero ((tilt ⋙ Y) ⋙ AddCommGrpCat.free) := by
    apply IsZero.of_epi_eq_zero (𝟙 _)
    ext c : 2
    exact AddCommGrpCat.free_hom_ext fun x ↦ ((h c).false x).elim
  have hhom : Subsingleton (((tilt ⋙ Y) ⋙ AddCommGrpCat.free) ⟶ tilt ⋙ F) :=
    ⟨fun f g ↦ hzero.eq_of_src f g⟩
  have hfree : freeComparisonMap tilt (𝟙 (tilt ⋙ Y)) = 𝟙 (tilt ⋙ (Y ⋙ AddCommGrpCat.free)) := by
    apply NatTrans.ext
    funext c
    simp only [freeComparisonMap, NatTrans.comp_app, Functor.whiskerRight_app, NatTrans.id_app,
      AddCommGrpCat.free.map_id, Functor.associator_hom_app]
    exact Category.comp_id (𝟙 (AddCommGrpCat.free.obj ((tilt ⋙ Y).obj c)))
  rw [IsTiltAcyclic, ← hfree]
  exact ((CorepresentableBy.coyoneda (Opposite.op A)).isExtComparisonBijective_iff
    tilt (𝟙 (tilt ⋙ F)) (𝟙 (tilt ⋙ Y))).2
    ⟨Function.bijective_of_subsingleton' _, fun n ↦ subsingleton_ext_of_isZero_left hzero _ (n + 1)⟩

variable [IsAdicComplete (Ideal.span {(p : R)}) R]

/-- A perfect algebra admits a map to an acyclic algebra through which every point in the tilt
of a test factors. -/
theorem exists_isTiltAcyclic_cover (M : ModuleCat.{u} (PreTilt R p))
    (A : CommAlgCat.{u} (PreTilt R p)) [PerfectRing A p] :
    ∃ (D : CommAlgCat.{u} (PreTilt R p)) (_ : PerfectRing D p) (y : A ⟶ D),
      (∀ c : PadicTest p R, Function.Surjective (fun g : D ⟶ tilt.obj c ↦ y ≫ g)) ∧
        IsTiltAcyclic.{u, t, t'} (tensorCoeffOnTilt M) D := by
  by_cases h : ∃ c : PadicTest p R, Nonempty (A ⟶ tilt.obj c)
  · have h' : ∃ c : PadicTest p R, Nonempty (A →ₐ[PreTilt R p] c.TiltRing) := by
      obtain ⟨c, ⟨f⟩⟩ := h
      exact ⟨c, ⟨f.hom⟩⟩
    obtain ⟨c, y, hy⟩ := exists_coveringTiltPoint h'
    refine ⟨tilt.obj c, c.perfectRing_tilt_and_exists_associated_untilt_isLeftRegular.1,
      CommAlgCat.ofHom y, ?_, isTiltAcyclic_tilt _ c⟩
    intro d g
    obtain ⟨f, hf⟩ := hy d g.hom
    refine ⟨tilt.map f, CommAlgCat.hom_ext ?_⟩
    exact hf
  · let D := CommAlgCat.of (PreTilt R p) PUnit.{u + 1}
    let y : A ⟶ D := CommAlgCat.ofHom default
    have hD (c : PadicTest p R) : IsEmpty (D ⟶ tilt.obj c) := ⟨fun g ↦ h ⟨c, ⟨y ≫ g⟩⟩⟩
    have hl (c : PadicTest p R) : IsEmpty (A ⟶ tilt.obj c) := ⟨fun g ↦ h ⟨c, ⟨g⟩⟩⟩
    exact ⟨D, ⟨Function.bijective_of_subsingleton _⟩, y, fun c g ↦ ((hl c).false g).elim,
      isTiltAcyclic_of_isEmpty _ D hD
        (inferInstanceAs (Subsingleton (PUnit.{u + 1} ⊗[PreTilt R p] M)))⟩

end TauCeti.PadicTest
