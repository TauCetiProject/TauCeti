/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sheaves.SupportedCohomology.Sections
public import TauCeti.CategoryTheory.Abelian.AcyclicResolution
public import TauCeti.Topology.Sheaves.Flasque.Basic
public import TauCeti.Topology.Sheaves.Flasque.Module
public import TauCeti.Topology.Sheaves.Flasque.Locality
import TauCeti.Topology.Sheaves.LocalCohomology.LongExactSequence
import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence

/-!
# Flasque resolutions for supported sections

For a closed subset `S` of a topological space, the functor sending a sheaf of
modules `F` to its sheaf of sections supported in `S` is exact on short exact
sequences with flasque kernel. The same holds after taking sections on any open
`W`. Consequently flasque resolutions compute both right derived functors:
the sheaf-valued derived supported-section functor and the module-valued derived
functor of sections on `W` supported in `S`.

The comparisons are characterized through every augmentation-preserving map to
an injective resolution. Thus they do not depend on a chosen comparison map.
These results do not yet identify the derived sheaf functor with the
sheafification of the supported Ext presheaves.

## References

* A. Grothendieck, *Local cohomology*, Lecture Notes in Mathematics 41, §1.
* The Stacks Project, Cohomology of Sheaves, tag 09SY, and Derived Categories,
  tag 05T8.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace CochainComplex

universe u

namespace CategoryTheory.Sheaf

variable {X : TopCat.{u}} {R : Type u} [CommRing R] (S : Closeds X)

/-- Supported sections preserve a short exact sequence with flasque kernel. -/
theorem shortExact_map_supportedSubmoduleFunctor_of_isFlasque
    {T : ShortComplex (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R))}
    (hT : T.ShortExact) [TopCat.Presheaf.IsFlasque T.X₁.obj] :
    (T.map (supportedSubmoduleFunctor S)).ShortExact :=
  shortExact_map_supportedSubmoduleFunctor S hT
    (isZero_supportedModuleHSheaf_succ_of_isFlasque S _ 0)

/-- Taking sections supported in `S` on any open preserves short exact sequences
with flasque kernel. -/
theorem shortExact_map_supportedSubmoduleSectionsFunctor_of_isFlasque (W : Opens X)
    {T : ShortComplex (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R))}
    (hT : T.ShortExact) [TopCat.Presheaf.IsFlasque T.X₁.obj] :
    (T.map (supportedSubmoduleSectionsFunctor S W)).ShortExact := by
  let E := T.map (supportedSubmoduleFunctor S)
  have hE : E.ShortExact := shortExact_map_supportedSubmoduleFunctor_of_isFlasque S hT
  have : TopCat.Presheaf.IsFlasque E.X₁.obj :=
    isFlasque_supportedSubmoduleSheaf T.X₁ S
  have := hE.mono_f
  have : PreservesLimits ((sheafSections (Opens.grothendieckTopology X)
      (ModuleCat.{u} R)).obj (op W)) :=
    preservesLimits_of_natIso (sheafSectionsNatIsoEvaluation
      (J := Opens.grothendieckTopology X) (A := ModuleCat.{u} R) (X := W)).symm
  dsimp only [supportedSubmoduleSectionsFunctor]
  rw [ShortComplex.map_comp]
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · exact hE.exact.map_of_mono_of_preservesKernel _ hE.mono_f inferInstance
  · exact Functor.map_mono ((sheafSections (Opens.grothendieckTopology X)
      (ModuleCat.{u} R)).obj (op W)) E.f
  · exact (ModuleCat.epi_iff_surjective _).2 (hE.surjective_app_of_isFlasque (op W))

private lemma supported_exact_on_flasque
    (T : ShortComplex (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)))
    (hT : T.ShortExact) (h₁ : isFlasque X _ T.X₁) (_ : isFlasque X _ T.X₂) :
    (T.map (supportedSubmoduleFunctor S)).ShortExact :=
  have : TopCat.Presheaf.IsFlasque T.X₁.obj := isFlasque_iff.mp h₁
  shortExact_map_supportedSubmoduleFunctor_of_isFlasque S hT

/-- Taking sections on `W` supported in `S` keeps a short exact sequence `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0`
with `F₁` in the class `isFlasque X (ModuleCat R)` short exact. This is
`shortExact_map_supportedSubmoduleSectionsFunctor_of_isFlasque` in the form required of an adapted
class by `CategoryTheory.Functor.rightDerivedObjIsoOfResolution`; the hypothesis that `F₂` is
flasque belongs to that form and is not used. -/
theorem shortExact_map_supportedSubmoduleSectionsFunctor_of_mem_isFlasque (W : Opens X)
    (T : ShortComplex (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)))
    (hT : T.ShortExact) (h₁ : isFlasque X _ T.X₁) (_ : isFlasque X _ T.X₂) :
    (T.map (supportedSubmoduleSectionsFunctor S W)).ShortExact :=
  have : TopCat.Presheaf.IsFlasque T.X₁.obj := isFlasque_iff.mp h₁
  shortExact_map_supportedSubmoduleSectionsFunctor_of_isFlasque S W hT

variable {F : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)}
  {K : CochainComplex (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)) ℕ}
  (ι : (single₀ _).obj F ⟶ K) [QuasiIso ι]
  (hK : ∀ n, TopCat.Presheaf.IsFlasque (K.X n).obj)

include hK in
/-- Applying sheaf-valued supported sections to a comparison from a flasque
resolution to an injective resolution gives a quasi-isomorphism. -/
theorem quasiIso_map_supportedSubmoduleFunctor_of_isFlasque
    (I : InjectiveResolution F) (φ : K ⟶ I.cocomplex) (hφ : ι ≫ φ = I.ι) :
    QuasiIso (((supportedSubmoduleFunctor S).mapHomologicalComplex _).map φ) :=
  InjectiveResolution.quasiIso_map_of_comp_eq _ (isFlasque X _)
    isFlasque_of_injective isFlasque_X₃_of_shortExact
    (supported_exact_on_flasque S) ι (fun n ↦ isFlasque_iff.mpr (hK n)) I φ hφ

/-- A flasque resolution computes the sheaf-valued right derived supported sections. -/
noncomputable def rightDerivedSupportedSubmoduleObjIsoOfIsFlasque (n : ℕ) :
    ((supportedSubmoduleFunctor S).rightDerived n).obj F ≅
      (HomologicalComplex.homologyFunctor _ _ n).obj
        (((supportedSubmoduleFunctor S).mapHomologicalComplex _).obj K) :=
  Functor.rightDerivedObjIsoOfResolution _ (isFlasque X _)
    isFlasque_of_injective isFlasque_X₃_of_shortExact
    (supported_exact_on_flasque S) ι (fun n ↦ isFlasque_iff.mpr (hK n)) n

/-- Characterization of the flasque supported-section comparison through any
augmentation-preserving map to any injective resolution. -/
@[reassoc]
lemma rightDerivedSupportedSubmoduleObjIsoOfIsFlasque_hom_comp_homologyMap
    (n : ℕ) (I : InjectiveResolution F) (φ : K ⟶ I.cocomplex) (hφ : ι ≫ φ = I.ι) :
    (rightDerivedSupportedSubmoduleObjIsoOfIsFlasque S ι hK n).hom ≫
      ((supportedSubmoduleFunctor S).mapHomologicalComplex _ ⋙
        HomologicalComplex.homologyFunctor _ _ n).map φ =
      (I.isoRightDerivedObj (supportedSubmoduleFunctor S) n).hom :=
  Functor.rightDerivedObjIsoOfResolution_hom_comp_homologyMap _ _ _ _ _ ι
    (fun n ↦ isFlasque_iff.mpr (hK n)) n I φ hφ

include hK in
/-- Applying sections on `W` supported in `S` to a comparison from a flasque
resolution to an injective resolution gives a quasi-isomorphism. -/
theorem quasiIso_map_supportedSubmoduleSectionsFunctor_of_isFlasque (W : Opens X)
    (I : InjectiveResolution F) (φ : K ⟶ I.cocomplex) (hφ : ι ≫ φ = I.ι) :
    QuasiIso (((supportedSubmoduleSectionsFunctor S W).mapHomologicalComplex _).map φ) :=
  InjectiveResolution.quasiIso_map_of_comp_eq _ (isFlasque X _)
    isFlasque_of_injective isFlasque_X₃_of_shortExact
    (shortExact_map_supportedSubmoduleSectionsFunctor_of_mem_isFlasque S W) ι
    (fun n ↦ isFlasque_iff.mpr (hK n)) I φ hφ

/-- A flasque resolution computes the module-valued right derived functor of
sections on `W` supported in `S`. -/
noncomputable def rightDerivedSupportedSubmoduleSectionsObjIsoOfIsFlasque
    (W : Opens X) (n : ℕ) :
    ((supportedSubmoduleSectionsFunctor S W).rightDerived n).obj F ≅
      (HomologicalComplex.homologyFunctor _ _ n).obj
        (((supportedSubmoduleSectionsFunctor S W).mapHomologicalComplex _).obj K) :=
  Functor.rightDerivedObjIsoOfResolution _ (isFlasque X _)
    isFlasque_of_injective isFlasque_X₃_of_shortExact
    (shortExact_map_supportedSubmoduleSectionsFunctor_of_mem_isFlasque S W) ι
    (fun n ↦ isFlasque_iff.mpr (hK n)) n

/-- Characterization of the module-valued flasque comparison through any
augmentation-preserving map to any injective resolution. -/
@[reassoc]
lemma rightDerivedSupportedSubmoduleSectionsObjIsoOfIsFlasque_hom_comp_homologyMap
    (W : Opens X) (n : ℕ) (I : InjectiveResolution F) (φ : K ⟶ I.cocomplex)
    (hφ : ι ≫ φ = I.ι) :
    (rightDerivedSupportedSubmoduleSectionsObjIsoOfIsFlasque S ι hK W n).hom ≫
      ((supportedSubmoduleSectionsFunctor S W).mapHomologicalComplex _ ⋙
        HomologicalComplex.homologyFunctor _ _ n).map φ =
      (I.isoRightDerivedObj (supportedSubmoduleSectionsFunctor S W) n).hom :=
  Functor.rightDerivedObjIsoOfResolution_hom_comp_homologyMap _ _ _ _ _ ι
    (fun n ↦ isFlasque_iff.mpr (hK n)) n I φ hφ

/-- The module-valued flasque comparison is the computation of the right derived functor by the
resolution `K` in the adapted class `isFlasque X (ModuleCat R)`
(`CategoryTheory.Functor.rightDerivedObjIsoOfResolution`), for any choice of the proofs that the
class is adapted. -/
lemma rightDerivedSupportedSubmoduleSectionsObjIsoOfIsFlasque_eq_rightDerivedObjIsoOfResolution
    (W : Opens X) (n : ℕ) (hinj : ∀ Y, Injective Y → isFlasque X (ModuleCat.{u} R) Y)
    (hP : ∀ T : ShortComplex (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)),
      T.ShortExact → isFlasque X _ T.X₁ → isFlasque X _ T.X₂ → isFlasque X _ T.X₃)
    (hF : ∀ T : ShortComplex (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)),
      T.ShortExact → isFlasque X _ T.X₁ → isFlasque X _ T.X₂ →
        (T.map (supportedSubmoduleSectionsFunctor S W)).ShortExact)
    (hK' : ∀ n, isFlasque X _ (K.X n)) :
    rightDerivedSupportedSubmoduleSectionsObjIsoOfIsFlasque S ι hK W n =
      Functor.rightDerivedObjIsoOfResolution _ (isFlasque X _) hinj hP hF ι hK' n :=
  -- the definition, up to the proofs `hinj`, `hP`, `hF` and `hK'`
  (rfl)

end CategoryTheory.Sheaf

namespace CategoryTheory.Sheaf

section Abelian

variable {X : TopCat.{u}} (S : Closeds X)

/-- The functor taking sections on an open supported in S. -/
abbrev supportedSectionsOnOpenFunctor (W : Opens X) :
    Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u} :=
  supportedSectionsFunctor S ⋙ sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op W)

/-- Taking supported sections on an open preserves short exact sequences with flasque kernel. -/
theorem shortExact_map_supportedSectionsOnOpenFunctor_of_isFlasque (W : Opens X)
    {T : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})}
    (hT : T.ShortExact) [TopCat.Presheaf.IsFlasque T.X₁.obj] :
    (T.map (supportedSectionsOnOpenFunctor S W)).ShortExact := by
  let E := T.map (supportedSectionsFunctor S)
  have hE : E.ShortExact := shortExact_map_supportedSectionsFunctor S hT
    (isZero_supportedHSheaf_succ_of_isFlasque T.X₁ S 0)
  have : TopCat.Presheaf.IsFlasque E.X₁.obj := isFlasque_supportedSectionsSheaf T.X₁ S
  have := hE.mono_f
  have hg : Epi (E.g.hom.app (op W)) := TopCat.Sheaf.IsFlasque.epi_of_shortExact hE
  exact shortExact_map_sheafSections_of_surjective hE W
    ((AddCommGrpCat.epi_iff_surjective _).1 hg)

private theorem abelianFlasque_X₃_of_shortExact
    (T : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}))
    (hT : T.ShortExact) (h₁ : isFlasque X _ T.X₁) (h₂ : isFlasque X _ T.X₂) :
    isFlasque X _ T.X₃ := by
  have : TopCat.Presheaf.IsFlasque T.X₁.obj := isFlasque_iff.mp h₁
  have : TopCat.Presheaf.IsFlasque T.X₂.obj := isFlasque_iff.mp h₂
  exact isFlasque_iff.mpr (TopCat.Sheaf.IsFlasque.of_shortExact_of_isFlasque₁₂ hT)

private theorem supportedSectionsOnOpen_exact_on_flasque (W : Opens X)
    (T : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}))
    (hT : T.ShortExact) (h₁ : isFlasque X _ T.X₁) (_ : isFlasque X _ T.X₂) :
    (T.map (supportedSectionsOnOpenFunctor S W)).ShortExact := by
  have : TopCat.Presheaf.IsFlasque T.X₁.obj := isFlasque_iff.mp h₁
  exact shortExact_map_supportedSectionsOnOpenFunctor_of_isFlasque S W hT

variable {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
  {K : CochainComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) ℕ}
  (ι : (single₀ _).obj F ⟶ K) [QuasiIso ι]
  (hK : ∀ n, TopCat.Presheaf.IsFlasque (K.X n).obj)

include hK in
/-- Applying supported sections to an augmentation-preserving comparison from a flasque
resolution to an injective resolution gives a quasi-isomorphism. -/
theorem quasiIso_map_supportedSectionsOnOpenFunctor_of_isFlasque (W : Opens X)
    (I : InjectiveResolution F) (φ : K ⟶ I.cocomplex) (hφ : ι ≫ φ = I.ι) :
    QuasiIso (((supportedSectionsOnOpenFunctor S W).mapHomologicalComplex _).map φ) :=
  InjectiveResolution.quasiIso_map_of_comp_eq (K := K) _ (isFlasque X _)
    (fun F hF => isFlasque_iff.mpr (@TauCeti.Topology.isFlasque_of_injective X F hF))
    (abelianFlasque_X₃_of_shortExact (X := X))
    (supportedSectionsOnOpen_exact_on_flasque S W) ι
    (fun n => isFlasque_iff.mpr (hK n)) I φ hφ

/-- A flasque resolution computes the right derived functor of supported sections on an open. -/
noncomputable def rightDerivedSupportedSectionsOnOpenObjIsoOfIsFlasque
    (W : Opens X) (n : ℕ) :
    ((supportedSectionsOnOpenFunctor S W).rightDerived n).obj F ≅
      (HomologicalComplex.homologyFunctor _ _ n).obj
        (((supportedSectionsOnOpenFunctor S W).mapHomologicalComplex _).obj K) :=
  Functor.rightDerivedObjIsoOfResolution _ (isFlasque X _)
    (fun F hF => isFlasque_iff.mpr (@TauCeti.Topology.isFlasque_of_injective X F hF))
    (abelianFlasque_X₃_of_shortExact (X := X))
    (supportedSectionsOnOpen_exact_on_flasque S W) ι
    (fun n => isFlasque_iff.mpr (hK n)) n

/-- The flasque comparison agrees with the map to any injective resolution over F. -/
@[reassoc]
lemma rightDerivedSupportedSectionsOnOpenObjIsoOfIsFlasque_hom_comp_homologyMap
    (W : Opens X) (n : ℕ) (I : InjectiveResolution F) (φ : K ⟶ I.cocomplex)
    (hφ : ι ≫ φ = I.ι) :
    (rightDerivedSupportedSectionsOnOpenObjIsoOfIsFlasque S ι hK W n).hom ≫
      ((supportedSectionsOnOpenFunctor S W).mapHomologicalComplex _ ⋙
        HomologicalComplex.homologyFunctor _ _ n).map φ =
      (I.isoRightDerivedObj (supportedSectionsOnOpenFunctor S W) n).hom :=
  Functor.rightDerivedObjIsoOfResolution_hom_comp_homologyMap _ _ _ _ _ ι
    (fun n => isFlasque_iff.mpr (hK n)) n I φ hφ

end Abelian

end CategoryTheory.Sheaf
