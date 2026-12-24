/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.PadicTest.AlmostDescent.Vanishing
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison.DenseRange
public import TauCeti.RingTheory.Perfectoid.PadicTest.AlmostDescent.Cover

/-!
# Almost descent for the points of perfect algebras in tilts

Let `R` be an integral perfectoid ring, `O♭ = PreTilt R p` with maximal ideal `𝔪`, and `N` an
`O♭`-module killed by an element whose untilt is associated to `p`. For every perfect
`O♭`-algebra `b`, restriction from the cohomology of the points of `b` on perfect algebras to the
cohomology of its points in tilts of tests is bijective, with coefficients `D ↦ D ⊗ (N ⊗ 𝔪)`.
The proof is Čech descent along the acyclic cover of `b`, whose image has the cohomology of the
points of `b` by the v-descent statement.

* `TauCeti.PadicTest.perfectTilt`: the tilt functor into perfect algebras.
* `TauCeti.PadicTest.isTiltAcyclic_almostCoeff`: acyclicity of almost coefficients.

## Provenance

Adapted from `New.Variety.isAcyclicAt_perfectTilt` and `New.Variety.isAcyclicOnPerfect_almostCoeff`
in `src/Lib/PadicComparison/Descent/AlmostDescent.lean` of leanprover-community/riemann-hypothesis
at `bc0e48a9c6` (Apache 2.0, descended from `lsernau/grh-lean`).
-/

public section

universe u t t' s

open CategoryTheory CategoryTheory.Functor CategoryTheory.Abelian CategoryTheory.Limits
open IsLocalRing TensorProduct

namespace TauCeti.PadicTest

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] [Fact ¬IsUnit (p : R)]
  [Perfectoid.IsIntegralPerfectoid p R]

local notation "B" => PreTilt R p
local notation "P" => PerfectAlgCat p B

private abbrev perfectInclusion (p : ℕ) (A : Type u) [CommRing A] :
    PerfectAlgCat p A ⥤ CommAlgCat.{u} A :=
  ObjectProperty.ι _

/-- The tilt of a test, taken as an object of the category of perfect algebras. -/
noncomputable abbrev perfectTilt : PadicTest p R ⥤ P :=
  ObjectProperty.lift _ tilt fun c ↦
    c.perfectRing_tilt_and_exists_associated_untilt_isLeftRegular.1

variable [HasExt.{t} (CommAlgCat.{u} (PreTilt R p) ⥤ AddCommGrpCat.{u})]
  [HasExt.{t'} (PadicTest p R ⥤ AddCommGrpCat.{u})]
  [HasExt.{s} (PerfectAlgCat p (PreTilt R p) ⥤ AddCommGrpCat.{u})]

omit [Perfectoid.IsIntegralPerfectoid p R] in
/-- The comparison for perfect algebras is computed with the same points in tests as the
comparison for all algebras. -/
private theorem isTiltAcyclic_iff_perfect (F : CommAlgCat.{u} B ⥤ AddCommGrpCat.{u}) (A : P) :
    IsTiltAcyclic.{u, t, t'} F A.obj ↔
      IsExtComparisonBijective.{s, t'} perfectTilt
        (𝟙 (perfectTilt ⋙ (perfectInclusion p B ⋙ F)))
        (𝟙 (perfectTilt ⋙ (coyoneda.obj (Opposite.op A) ⋙ AddCommGrpCat.free))) := by
  let Y := coyoneda.obj (Opposite.op A)
  let Y' := coyoneda.obj (Opposite.op A.obj)
  let φ := perfectTilt (p := p) (R := R)
  let k : φ ⋙ Y ⟶ tilt ⋙ Y' :=
    { app _ := TypeCat.ofHom fun g ↦ g.hom
      naturality _ _ _ := rfl }
  have : IsIso k := by
    have (c : PadicTest p R) : IsIso (k.app c) :=
      (ConcreteCategory.isIso_iff_bijective _).2
        ⟨fun _ _ h ↦ ObjectProperty.hom_ext _ h, fun x ↦ ⟨⟨x⟩, rfl⟩⟩
    exact NatIso.isIso_of_isIso_app _
  have : IsIso (freeComparisonMap tilt k) := by
    dsimp only [freeComparisonMap]
    infer_instance
  have hId : freeComparisonMap φ (𝟙 (φ ⋙ Y)) = 𝟙 (φ ⋙ (Y ⋙ AddCommGrpCat.free)) := by
    apply NatTrans.ext
    funext c
    simp only [freeComparisonMap, NatTrans.comp_app, Functor.whiskerRight_app, NatTrans.id_app,
      AddCommGrpCat.free.map_id, Functor.associator_hom_app]
    exact Category.comp_id (𝟙 (AddCommGrpCat.free.obj ((φ ⋙ Y).obj c)))
  have hTransfer := CorepresentableBy.isExtComparisonBijective_transfer_iff
    (CorepresentableBy.coyoneda (Opposite.op A.obj)) (CorepresentableBy.coyoneda (Opposite.op A))
    (𝟙 (tilt ⋙ F)) (𝟙 (φ ⋙ (perfectInclusion p B ⋙ F))) k (𝟙 (φ ⋙ Y))
    (γ := fun x : F.obj A.obj ↦ x) Function.bijective_id (fun _ _ _ ↦ rfl)
  rw [hId] at hTransfer
  refine Iff.trans ?_ hTransfer
  simp only [IsTiltAcyclic, isExtComparisonBijective_iff, forall_bijective_iff_forall_bijectiveUpTo]
  refine forall_congr' fun r ↦ ?_
  exact (bijectiveUpTo_extComparison_iff_of_iso tilt (𝟙 (tilt ⋙ F)) (Iso.refl _)
    (asIso (freeComparisonMap tilt k)) (by
      change freeComparisonMap tilt k ≫ 𝟙 _ = freeComparisonMap tilt k
      exact Category.comp_id _)).symm

variable [IsDomain (PreTilt R p)] [ValuationRing (PreTilt R p)]
  [IsAdicComplete (Ideal.span {(p : R)}) R]

local notation "𝔪" => maximalIdeal B
local notation "F[" N "]" => moduleCoeff (perfectAlmostCoeff (p := p) (S := B) N)

private noncomputable def almostCoeffIso (N : ModuleCat.{u} B) :
    F[N] ≅ perfectInclusion p B ⋙ tensorCoeffOnTilt (ModuleCat.of B (N ⊗[B] 𝔪)) :=
  NatIso.ofComponents (fun A ↦ Iso.refl (AddCommGrpCat.of (A.obj ⊗[B] (N ⊗[B] 𝔪))))
    fun _ ↦ rfl

/-- The points of a perfect algebra in the tilts of tests are acyclic for the almost
coefficients of any module killed by an element whose untilt is associated to `p`. -/
theorem isTiltAcyclic_almostCoeff (N : ModuleCat.{u} B)
    {t₀ : B} (ht₀ : Associated t₀.untilt (p : R)) (hnt : t₀ ≠ 0)
    (hN : ∀ x : N, t₀ • x = 0) (hfg : ¬ (𝔪).FG)
    (hrad : ∀ t : B, t ≠ 0 → 𝔪 ≤ (Ideal.span {t}).radical)
    (A : CommAlgCat.{u} B) [PerfectRing A p] :
    IsTiltAcyclic.{u, t, t'} (tensorCoeffOnTilt (ModuleCat.of B (N ⊗[B] 𝔪))) A := by
  let F₀ := tensorCoeffOnTilt (ModuleCat.of B (N ⊗[B] 𝔪))
  let φ := perfectTilt (p := p) (R := R)
  let AA : P := ⟨A, inferInstance⟩
  apply (isTiltAcyclic_iff_perfect F₀ AA).2
  refine (isExtComparisonBijective_iff_of_coeff_iso (φ := φ) (β := 𝟙 (φ ⋙ F[N]))
    (β' := 𝟙 (φ ⋙ perfectInclusion p B ⋙ F₀)) (almostCoeffIso (p := p) (R := R) N)
    (Functor.isoWhiskerLeft φ (almostCoeffIso N)) (by simp)).1 ?_
  let _ (m : ℕ) : HasColimitsOfShape (WidePushoutShape (Fin (m + 1))) P :=
    PerfectAlgCat.hasColimitsOfShape (CharP.cast_eq_zero B p) _
  have hAll (r : ℕ) (C : P) : BijectiveUpTo (fun n ↦ (extComparison φ (𝟙 (φ ⋙ F[N]))
      (𝟙 (φ ⋙ (coyoneda.obj (Opposite.op C) ⋙ AddCommGrpCat.free))) n : _ → _)) r := by
    induction r generalizing C with
    | zero => exact bijectiveUpTo_zero _
    | succ r ih =>
      have : PerfectRing C.obj p := C.property
      obtain ⟨D, hD, y, hy, hacyc⟩ := exists_isTiltAcyclic_cover (ModuleCat.of B (N ⊗[B] 𝔪)) C.obj
      let DD : P := ⟨D, hD⟩
      let z : C ⟶ DD := ⟨y⟩
      have hcover (c : PadicTest p R) :
          Function.Surjective (fun g : DD ⟶ φ.obj c ↦ z ≫ g) := by
        intro g
        obtain ⟨f, hf⟩ := hy c g.hom
        exact ⟨⟨f⟩, ObjectProperty.hom_ext _ hf⟩
      have hU := isExtEquivFor_range_of_surjective_tiltPoints N ht₀ hnt hN hfg hrad z
        (fun c f ↦ by
          obtain ⟨g, hg⟩ := hcover c (⟨CommAlgCat.ofHom f⟩ : C ⟶ φ.obj c)
          exact ⟨g.hom.hom, congrArg (fun g : C ⟶ φ.obj c ↦ g.hom.hom) hg⟩)
      have hcmp := (isTiltAcyclic_iff_perfect F₀ DD).1 hacyc
      have hcmp' := (isExtComparisonBijective_iff_of_coeff_iso (φ := φ) (β := 𝟙 (φ ⋙ F[N]))
        (β' := 𝟙 (φ ⋙ perfectInclusion p B ⋙ F₀)) (almostCoeffIso N)
        (Functor.isoWhiskerLeft φ (almostCoeffIso N)) (by simp)).2 hcmp
      exact bijectiveUpTo_pointComparison_of_widePushoutCover φ F[N] z hU hcover
        (forall_bijective_iff_forall_bijectiveUpTo.mp hcmp'.bijective (r + 1))
        (fun m ↦ ih (widePushout C (fun _ : Fin (m + 1) ↦ DD) (fun _ ↦ z)))
  rw [isExtComparisonBijective_iff, forall_bijective_iff_forall_bijectiveUpTo]
  exact fun r ↦ hAll r AA

end TauCeti.PadicTest
