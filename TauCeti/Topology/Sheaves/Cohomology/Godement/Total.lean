/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.Plus
public import TauCeti.CategoryTheory.Sites.Homology
public import TauCeti.Topology.Sheaves.Flasque.Resolution
public import TauCeti.Topology.Sheaves.Godement.Total

/-!
# Derived global sections via Godement totals

For a bounded-below complex of module sheaves, the totalized Godement resolution computes
derived global sections. The comparison `TauCeti.Topology.rightDerivedΓPlusIsoGodementTotalAt`
uses the augmentation and the derived sections unit on the flasque total and is natural for
maps of complexes whose terms vanish below a common chosen bound `b`. Boundedness of
cohomology alone does not suffice: without this condition the total resolves the stupid
truncation at `b`. The unit is invertible by
`CategoryTheory.Sheaf.isIso_rightDerivedFunctorPlusUnit_app_Γ_of_isFlasque`.

The cohomology of the global sections `Γ(M)` of a bounded-below complex of module sheaves is read
off in the bounded-below derived category of modules
(`CochainComplex.Plus.sectionsHomologyIsoDerivedHomology`), naturally in `M`. Through it the
cohomology of the global sections of the Godement total computes the cohomology of `RΓ⁺`.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace

universe u

namespace TauCeti.Topology

variable {X : TopCat.{u}} {R : Type u} [CommRing R]

local notation "Sh" => X.Sheaf (ModuleCat R)
local notation "Γ" => CategoryTheory.Sheaf.Γ (Opens.grothendieckTopology X) (ModuleCat R)
local notation "G" => godementTotalAtPlus (ModuleCat R) X

section SectionsHomology

variable [HasDerivedCategory (ModuleCat.{u} R)]

variable (X R) in
/-- The cohomology of the global sections of bounded-below complexes of sheaves of modules, read
off from the derived category: the cohomology of the section complex over `⊤` is the cohomology
of the image of the complex of global sections in the bounded-below derived category. -/
def sectionsHomologyNatIsoDerivedHomology (n : ℤ) :
    CochainComplex.Plus.ι _ ⋙
        ((sheafSections (Opens.grothendieckTopology X) (ModuleCat.{u} R)).obj
          (op ⊤)).mapHomologicalComplex _ ⋙
        HomologicalComplex.homologyFunctor _ _ n ≅
      (Γ).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ⋙
        DerivedCategory.Plus.homologyFunctor _ n :=
  Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight
      (NatIso.mapHomologicalComplex (Sheaf.ΓNatIsoSheafSections _ _ isTerminalTop) _).symm _) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Γ).mapCochainComplexPlusCompι.symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    -- the homology functor on `D⁺` is induced by complex homology
    Functor.isoWhiskerLeft _
      (Functor.isoWhiskerRight (DerivedCategory.Plus.QCompιIso _)
          (DerivedCategory.homologyFunctor _ n) ≪≫
        Functor.isoWhiskerLeft (CochainComplex.Plus.ι _)
          (DerivedCategory.homologyFunctorFactors _ n)).symm

/-- The cohomology of the global sections of a bounded-below complex `M` of sheaves of modules is
the cohomology of the image in the bounded-below derived category of the complex `Γ(M)` of global
sections. -/
def _root_.CochainComplex.Plus.sectionsHomologyIsoDerivedHomology
    (M : CochainComplex.Plus (X.Sheaf (ModuleCat.{u} R))) (n : ℤ) :
    (M.obj.sheafPresheaf.obj (op ⊤)).homology n ≅
      (DerivedCategory.Plus.homologyFunctor _ n).obj
        (((Γ).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q).obj M) :=
  (sectionsHomologyNatIsoDerivedHomology X R n).app M

/-- The identification of the cohomology of global sections with derived cohomology is natural in
the bounded-below complex of sheaves. -/
@[reassoc]
lemma _root_.CochainComplex.Plus.sectionsHomologyIsoDerivedHomology_hom_naturality
    {M N : CochainComplex.Plus (X.Sheaf (ModuleCat.{u} R))} (g : M ⟶ N) (n : ℤ) :
    HomologicalComplex.homologyMap
        ((((Opens.grothendieckTopology X).complexToPresheaf _ _).map g.hom).app (op ⊤)) n ≫
      (N.sectionsHomologyIsoDerivedHomology n).hom =
    (M.sectionsHomologyIsoDerivedHomology n).hom ≫ (DerivedCategory.Plus.homologyFunctor _ n).map
      (((Γ).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q).map g) :=
  (sectionsHomologyNatIsoDerivedHomology X R n).hom.naturality g

end SectionsHomology

variable [HasDerivedCategory (X.Sheaf (ModuleCat.{u} R))]

variable (b : ℤ) (K : CochainComplex.Plus (X.Sheaf (ModuleCat.{u} R)))

private lemma isIso_Q_map_toGodementTotalAtPlus [K.obj.IsStrictlyGE b] :
    IsIso ((DerivedCategory.Plus.Q (C := Sh)).map (toGodementTotalAtPlus _ _ b K)) := by
  apply Localization.inverts _ (CochainComplex.Plus.quasiIso Sh)
  exact (CochainComplex.Plus.quasiIso_iff _ _).2
    (quasiIso_toGodementTotalAtPlus_hom _ _ b K (fun _ ↦ inferInstance))

variable [HasDerivedCategory (ModuleCat.{u} R)]

local notation "QΓ" => DerivedCategory.Plus.Q ⋙ Functor.rightDerivedFunctorPlus Γ
local notation "ΓQ" => Functor.mapCochainComplexPlus Γ ⋙ DerivedCategory.Plus.Q

private lemma isIso_rightDerivedFunctorPlusUnit_godementTotalAt :
    IsIso ((Γ).rightDerivedFunctorPlusUnit.app ((G b).obj K.obj)) :=
  CategoryTheory.Sheaf.isIso_rightDerivedFunctorPlusUnit_app_Γ_of_isFlasque _
    (isFlasque_godementTotalAt_obj_X (ModuleCat.{u} R) X b K.obj)

variable [K.obj.IsStrictlyGE b]

/-- The global sections of the bounded-below Godement total compute the native derived global
sections of a complex of module sheaves whose terms vanish below the chosen bound `b`.
Without this termwise bound, the total resolves the stupid truncation at `b` instead.
The isomorphism is induced by the augmentation and
the derived sections unit on the flasque total. -/
def rightDerivedΓPlusIsoGodementTotalAt :
    (QΓ).obj K ≅ (ΓQ).obj ((G b).obj K.obj) := by
  have := isIso_Q_map_toGodementTotalAtPlus b K
  have := isIso_rightDerivedFunctorPlusUnit_godementTotalAt b K
  exact (Γ).rightDerivedFunctorPlus.mapIso
      (asIso (DerivedCategory.Plus.Q.map (toGodementTotalAtPlus _ _ b K))) ≪≫
    (asIso ((Γ).rightDerivedFunctorPlusUnit.app ((G b).obj K.obj))).symm

/-- After the derived sections unit of the Godement total, the comparison is the native
derived map of the augmentation. -/
@[reassoc (attr := simp)]
lemma rightDerivedΓPlusIsoGodementTotalAt_hom_comp_unit :
    (rightDerivedΓPlusIsoGodementTotalAt b K).hom ≫
      (Γ).rightDerivedFunctorPlusUnit.app ((G b).obj K.obj) =
    (QΓ).map (toGodementTotalAtPlus _ _ b K) := by
  have := isIso_Q_map_toGodementTotalAtPlus b K
  have := isIso_rightDerivedFunctorPlusUnit_godementTotalAt b K
  simp [rightDerivedΓPlusIsoGodementTotalAt]

/-- The derived sections comparison is natural for maps of complexes with the same chosen
lower bound. -/
@[reassoc]
lemma rightDerivedΓPlusIsoGodementTotalAt_hom_naturality
    {L : CochainComplex.Plus (X.Sheaf (ModuleCat.{u} R))} [L.obj.IsStrictlyGE b] (f : K ⟶ L) :
    (QΓ).map f ≫ (rightDerivedΓPlusIsoGodementTotalAt b L).hom =
      (rightDerivedΓPlusIsoGodementTotalAt b K).hom ≫ (ΓQ).map ((G b).map f.hom) := by
  have := isIso_rightDerivedFunctorPlusUnit_godementTotalAt b L
  apply (cancel_mono ((Γ).rightDerivedFunctorPlusUnit.app ((G b).obj L.obj))).1
  simp only [Category.assoc, rightDerivedΓPlusIsoGodementTotalAt_hom_comp_unit,
    (Γ).rightDerivedFunctorPlusUnit.naturality]
  rw [rightDerivedΓPlusIsoGodementTotalAt_hom_comp_unit_assoc]
  simpa only [Functor.map_comp, Functor.comp_map] using
    congrArg (QΓ).map (toGodementTotalAtPlus_naturality _ _ b f)

end TauCeti.Topology
