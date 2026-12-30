/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sheaves.Cech.Hypercohomology.Derived

/-!
# Naturality of the Čech hypercohomology comparison

On a compact normal space, the comparison with derived global sections constructed in
`cechHypercohomologyIsoRightDerivedΓPlus` uses a Godement total starting at a chosen
lower bound on the terms of the complex. The resulting isomorphism is independent of
this choice. Thus `cechHypercohomologyNatIsoRightDerivedΓPlus` compares functors on the
entire category of bounded-below complexes, even when there is no lower bound common to
all the complexes under consideration.

The key point is that on complexes of flasque sheaves the augmentation from the
cohomology of sections is invertible. Compatibility with the derived sections unit
therefore determines the comparison there, and naturality for the map into a flasque
resolution determines it on every bounded-below complex.

For the total Čech construction and Godement resolutions see the Stacks Project,
Cohomology of Sheaves, §§20.25 and 20.30.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite

universe u

namespace TauCeti.Topology

variable {X : TopCat.{u}} {R : Type u} [CommRing R] [CompactSpace X] [NormalSpace X]
  [HasDerivedCategory (X.Sheaf (ModuleCat.{u} R))] [HasDerivedCategory (ModuleCat.{u} R)]

local notation "Sh" => X.Sheaf (ModuleCat R)
local notation "Γ" => Sheaf.Γ (Opens.grothendieckTopology X) (ModuleCat R)
local notation "Φ" => GrothendieckTopology.complexToPresheaf
  (Opens.grothendieckTopology X) (ModuleCat R) (ComplexShape.up ℤ)
local notation "RΓ" => DerivedCategory.Plus.Q ⋙ Functor.rightDerivedFunctorPlus Γ

-- A single naturality square and normalization on its flasque target suffice
-- to identify a candidate comparison at K.
private lemma comparison_eq_of_comm (b : ℤ) (K : CochainComplex.Plus Sh) [K.obj.IsStrictlyGE b]
    (n : ℤ) (f : (cechHypercohomology X (ModuleCat.{u} R) n).obj K.obj.sheafPresheaf ⟶
      (DerivedCategory.Plus.homologyFunctor _ n).obj ((RΓ).obj K)) :
    let G := (godementTotalAtPlus (ModuleCat.{u} R) X b).obj K.obj
    let ι := toGodementTotalAtPlus (ModuleCat.{u} R) X b K
    ∀ g : (cechHypercohomology X (ModuleCat.{u} R) n).obj G.obj.sheafPresheaf ⟶
        (DerivedCategory.Plus.homologyFunctor _ n).obj ((RΓ).obj G),
      (cechHypercohomology X (ModuleCat.{u} R) n).map ((Φ).map ι.hom) ≫ g =
        f ≫ (DerivedCategory.Plus.homologyFunctor _ n).map ((RΓ).map ι) →
      cechHypercohomologyAugmentation G.obj.sheafPresheaf n ≫ g =
        (G.sectionsHomologyIsoDerivedHomology n).hom ≫
          (DerivedCategory.Plus.homologyFunctor _ n).map ((Γ).rightDerivedFunctorPlusUnit.app G) →
      f = (cechHypercohomologyIsoRightDerivedΓPlus b K n).hom := by
  intro G ι g hι hg
  have he : g = (cechHypercohomologyIsoRightDerivedΓPlus b G n).hom := by
    let e := CochainComplex.cechHypercohomologyIsoOfFlasque G.obj b
      (isFlasque_godementTotalAt_obj_X _ _ b K.obj) n
    apply (cancel_epi e.hom).mp
    rw [CochainComplex.cechHypercohomologyIsoOfFlasque_hom_eq_augmentation, hg,
      cechHypercohomologyAugmentation_comp_cechHypercohomologyIsoRightDerivedΓPlus_hom]
  have : IsIso ((RΓ).map ι) :=
    MorphismProperty.IsInvertedBy.of_comp (CochainComplex.Plus.quasiIso Sh) _
      (Localization.inverts _ _) (Γ).rightDerivedFunctorPlus ι
      ((CochainComplex.Plus.quasiIso_iff _ ι).2
        (quasiIso_toGodementTotalAtPlus_hom _ _ b K (fun _ ↦ inferInstance)))
  apply (cancel_mono ((DerivedCategory.Plus.homologyFunctor _ n).map ((RΓ).map ι))).mp
  rw [← hι, he, cechHypercohomologyIsoRightDerivedΓPlus_hom_naturality]

private lemma comparison_eq_of_le (b c : ℤ) (h : b ≤ c) (K : CochainComplex.Plus Sh)
    [K.obj.IsStrictlyGE b] [K.obj.IsStrictlyGE c] (n : ℤ) :
    cechHypercohomologyIsoRightDerivedΓPlus b K n =
      cechHypercohomologyIsoRightDerivedΓPlus c K n := by
  let G := (godementTotalAtPlus (ModuleCat.{u} R) X c).obj K.obj
  have := G.obj.isStrictlyGE_of_ge b c h
  apply Iso.ext
  exact comparison_eq_of_comm c K n _ (cechHypercohomologyIsoRightDerivedΓPlus b G n).hom
    (cechHypercohomologyIsoRightDerivedΓPlus_hom_naturality b (toGodementTotalAtPlus _ _ c K) n)
    (cechHypercohomologyAugmentation_comp_cechHypercohomologyIsoRightDerivedΓPlus_hom b G n)

/-- The Čech comparison is independent of the lower bound used to form the Godement total. -/
theorem cechHypercohomologyIsoRightDerivedΓPlus_eq (b c : ℤ) (K : CochainComplex.Plus Sh)
    [K.obj.IsStrictlyGE b] [K.obj.IsStrictlyGE c] (n : ℤ) :
    cechHypercohomologyIsoRightDerivedΓPlus b K n =
      cechHypercohomologyIsoRightDerivedΓPlus c K n := by
  rcases le_total b c with h | h
  · exact comparison_eq_of_le b c h K n
  · exact (comparison_eq_of_le c b h K n).symm

/-- Naturality when the two Godement totals are taken at independently chosen lower bounds. -/
@[reassoc]
theorem cechHypercohomologyIsoRightDerivedΓPlus_hom_naturality_of_bounds (b c : ℤ)
    {K L : CochainComplex.Plus Sh} [K.obj.IsStrictlyGE b] [L.obj.IsStrictlyGE c]
    (f : K ⟶ L) (n : ℤ) :
    (cechHypercohomology X (ModuleCat.{u} R) n).map ((Φ).map f.hom) ≫
        (cechHypercohomologyIsoRightDerivedΓPlus c L n).hom =
      (cechHypercohomologyIsoRightDerivedΓPlus b K n).hom ≫
        (DerivedCategory.Plus.homologyFunctor _ n).map ((RΓ).map f) := by
  have := K.obj.isStrictlyGE_of_ge (min b c) b (min_le_left _ _)
  have := L.obj.isStrictlyGE_of_ge (min b c) c (min_le_right _ _)
  rw [cechHypercohomologyIsoRightDerivedΓPlus_eq c (min b c) L,
    cechHypercohomologyIsoRightDerivedΓPlus_eq b (min b c) K]
  exact cechHypercohomologyIsoRightDerivedΓPlus_hom_naturality _ f n

variable (X R) in
/-- For bounded-below complexes of sheaves of modules on a compact normal space,
Čech hypercohomology in degree `n` is naturally isomorphic to the degree `n` cohomology
of derived global sections. -/
def cechHypercohomologyNatIsoRightDerivedΓPlus (n : ℤ) :
    CochainComplex.Plus.ι Sh ⋙ Φ ⋙ cechHypercohomology X (ModuleCat.{u} R) n ≅
      (RΓ) ⋙ DerivedCategory.Plus.homologyFunctor _ n :=
  NatIso.ofComponents (fun K ↦
    have := K.property.choose_spec
    cechHypercohomologyIsoRightDerivedΓPlus K.property.choose K n) (by
      intro K L f
      have := K.property.choose_spec
      have := L.property.choose_spec
      exact cechHypercohomologyIsoRightDerivedΓPlus_hom_naturality_of_bounds
        K.property.choose L.property.choose f n)

/-- Evaluate the natural comparison using any lower bound on the terms of the complex. -/
theorem cechHypercohomologyNatIsoRightDerivedΓPlus_app (b : ℤ) (K : CochainComplex.Plus Sh)
    [K.obj.IsStrictlyGE b] (n : ℤ) :
    (cechHypercohomologyNatIsoRightDerivedΓPlus X R n).app K =
      cechHypercohomologyIsoRightDerivedΓPlus b K n := by
  have := K.property.choose_spec
  exact cechHypercohomologyIsoRightDerivedΓPlus_eq K.property.choose b K n

/-- The comparison carries the Čech augmentation to the map induced by the derived
global sections unit. -/
@[reassoc (attr := simp)]
theorem cechHypercohomologyAugmentation_comp_cechHypercohomologyNatIsoRightDerivedΓPlus_hom_app
    (K : CochainComplex.Plus Sh) (n : ℤ) :
    cechHypercohomologyAugmentation K.obj.sheafPresheaf n ≫
        (cechHypercohomologyNatIsoRightDerivedΓPlus X R n).hom.app K =
      (K.sectionsHomologyIsoDerivedHomology n).hom ≫
        (DerivedCategory.Plus.homologyFunctor _ n).map ((Γ).rightDerivedFunctorPlusUnit.app K) := by
  obtain ⟨b, _⟩ := K.property
  rw [← Iso.app_hom, cechHypercohomologyNatIsoRightDerivedΓPlus_app b]
  exact cechHypercohomologyAugmentation_comp_cechHypercohomologyIsoRightDerivedΓPlus_hom b K n

/-- The comparison is the unique natural transformation extending the derived sections unit.
It suffices to test this condition on complexes of flasque sheaves. -/
theorem cechHypercohomologyNatIsoRightDerivedΓPlus_hom_unique (n : ℤ)
    (α : CochainComplex.Plus.ι Sh ⋙ Φ ⋙ cechHypercohomology X (ModuleCat.{u} R) n ⟶
      (RΓ) ⋙ DerivedCategory.Plus.homologyFunctor _ n)
    (hα : ∀ K : CochainComplex.Plus Sh, (∀ q, (K.obj.X q).presheaf.IsFlasque) →
      cechHypercohomologyAugmentation K.obj.sheafPresheaf n ≫ α.app K =
        (K.sectionsHomologyIsoDerivedHomology n).hom ≫
          (DerivedCategory.Plus.homologyFunctor _ n).map ((Γ).rightDerivedFunctorPlusUnit.app K)) :
    α = (cechHypercohomologyNatIsoRightDerivedΓPlus X R n).hom := by
  apply NatTrans.ext
  funext K
  obtain ⟨b, _⟩ := K.property
  let G := (godementTotalAtPlus (ModuleCat.{u} R) X b).obj K.obj
  rw [← Iso.app_hom, cechHypercohomologyNatIsoRightDerivedΓPlus_app b]
  exact comparison_eq_of_comm b K n _ (α.app G) (α.naturality (toGodementTotalAtPlus _ _ b K))
    (hα G (isFlasque_godementTotalAt_obj_X _ _ b K.obj))

end TauCeti.Topology
