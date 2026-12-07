/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sheaves.Cech.Hypercohomology.Flasque
public import TauCeti.Topology.Sheaves.Cech.Hypercohomology.QuasiIso
public import TauCeti.Topology.Sheaves.Cohomology.Godement.Total

/-!
# Čech hypercohomology computes bounded-below derived global sections

Let `X` be a compact normal space, for instance a compact Hausdorff space, and `K` a complex of
sheaves of modules over a commutative ring `R` whose terms vanish below a fixed degree `b`. The
cover-colimit Čech hypercohomology of the presheaf of section complexes of `K`
(`TauCeti.Topology.cechHypercohomology`) is isomorphic to the cohomology of the native
bounded-below derived global sections `RΓ⁺(K)`
(`TauCeti.Topology.cechHypercohomologyIsoRightDerivedΓPlus`), naturally for maps of complexes
vanishing below `b` (`TauCeti.Topology.cechHypercohomologyIsoRightDerivedΓPlus_hom_naturality`).

Both sides are computed by the totalized Godement resolution `K ⟶ G(K)` at the bound `b`. Its
augmentation is a monomorphism and a quasi-isomorphism of complexes of sheaves, so it induces
isomorphisms on Čech hypercohomology
(`TauCeti.Topology.isIso_cechHypercohomology_complexToPresheaf_map_of_mono_of_quasiIso`). The
terms of `G(K)` are flasque, so its Čech hypercohomology is the cohomology of its global sections
(`CochainComplex.cechHypercohomologyIsoOfFlasque`), which computes `RΓ⁺(K)`
(`TauCeti.Topology.rightDerivedΓPlusIsoGodementTotalAt`).

As derived global sections invert quasi-isomorphisms, so does Čech hypercohomology of
bounded-below complexes of sheaves on such spaces
(`TauCeti.Topology.isIso_cechHypercohomology_complexToPresheaf_map_of_quasiIso`), although a
quasi-isomorphism of complexes of sheaves need not be one on the sections over a nonempty open, not
even on global sections.

## Main definitions

* `TauCeti.Topology.cechHypercohomologyIsoRightDerivedΓPlus`: `Hⁿ_Čech(X, K) ≅ Hⁿ(RΓ⁺(K))`.

## Main results

* `TauCeti.Topology.cechHypercohomologyIsoRightDerivedΓPlus_hom_naturality`: the comparison is
  natural for maps of complexes vanishing below the chosen bound.
* `TauCeti.Topology.isIso_cechHypercohomology_complexToPresheaf_map_of_quasiIso`: Čech
  hypercohomology inverts quasi-isomorphisms of bounded-below complexes of sheaves.

## References

* The Stacks Project, Cohomology of Sheaves, §20.25, Lemmas 20.25.1 and 20.25.2
  ([tag 08BN](https://stacks.math.columbia.edu/tag/08BN),
  [tag 0FLH](https://stacks.math.columbia.edu/tag/0FLH)), and Lemma 20.30.2
  ([tag 0FKT](https://stacks.math.columbia.edu/tag/0FKT)) for the Godement resolution.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite

universe u

namespace TauCeti.Topology

variable {X : TopCat.{u}} {R : Type u} [CommRing R] [CompactSpace X] [NormalSpace X]

/-- The Godement augmentation induces isomorphisms on Čech hypercohomology. -/
private lemma isIso_cechHypercohomology_map_toGodementTotalAtPlus (b : ℤ)
    (K : CochainComplex.Plus (X.Sheaf (ModuleCat.{u} R))) [K.obj.IsStrictlyGE b] (n : ℤ) :
    IsIso ((cechHypercohomology X (ModuleCat.{u} R) n).map
      (((Opens.grothendieckTopology X).complexToPresheaf _ _).map
        (toGodementTotalAtPlus (ModuleCat.{u} R) X b K).hom)) := by
  have := quasiIso_toGodementTotalAtPlus_hom _ _ b K (fun _ ↦ inferInstance)
  exact isIso_cechHypercohomology_complexToPresheaf_map_of_mono_of_quasiIso _ b n

section DerivedCategory

variable [HasDerivedCategory (X.Sheaf (ModuleCat.{u} R))] [HasDerivedCategory (ModuleCat.{u} R)]

/-- **Čech hypercohomology computes bounded-below derived global sections.** On a compact normal
space, for instance a compact Hausdorff space, the degree `n` cover-colimit Čech hypercohomology
of a complex `K` of sheaves of modules whose terms vanish below `b` is the degree `n` cohomology
of its native bounded-below derived global sections `RΓ⁺(K)`. It is induced by the totalized
Godement resolution `K ⟶ G(K)` at `b`: the augmentation, followed by the identification of the
Čech hypercohomology of the flasque complex `G(K)` with the cohomology of its global sections,
which compute `RΓ⁺(K)`. -/
def cechHypercohomologyIsoRightDerivedΓPlus (b : ℤ)
    (K : CochainComplex.Plus (X.Sheaf (ModuleCat.{u} R))) [K.obj.IsStrictlyGE b] (n : ℤ) :
    (cechHypercohomology X (ModuleCat.{u} R) n).obj K.obj.sheafPresheaf ≅
      (DerivedCategory.Plus.homologyFunctor _ n).obj ((DerivedCategory.Plus.Q ⋙
        (Sheaf.Γ (Opens.grothendieckTopology X)
          (ModuleCat.{u} R)).rightDerivedFunctorPlus).obj K) :=
  have := isIso_cechHypercohomology_map_toGodementTotalAtPlus b K n
  asIso ((cechHypercohomology X (ModuleCat.{u} R) n).map
      (((Opens.grothendieckTopology X).complexToPresheaf _ _).map
        (toGodementTotalAtPlus (ModuleCat.{u} R) X b K).hom)) ≪≫
    (CochainComplex.cechHypercohomologyIsoOfFlasque
      ((godementTotalAtPlus (ModuleCat.{u} R) X b).obj K.obj).obj b
      (isFlasque_godementTotalAt_obj_X (ModuleCat.{u} R) X b K.obj) n).symm ≪≫
    ((godementTotalAtPlus (ModuleCat.{u} R) X b).obj K.obj).sectionsHomologyIsoDerivedHomology n ≪≫
    (DerivedCategory.Plus.homologyFunctor _ n).mapIso
      (rightDerivedΓPlusIsoGodementTotalAt b K).symm

/-- The comparison as an explicit composite of the four maps it is built from: the augmentation
into the Godement total, the flasque comparison, the identification of the cohomology of global
sections with derived cohomology, and the derived Godement comparison. -/
lemma cechHypercohomologyIsoRightDerivedΓPlus_hom_eq (b : ℤ)
    (K : CochainComplex.Plus (X.Sheaf (ModuleCat.{u} R))) [K.obj.IsStrictlyGE b] (n : ℤ) :
    (cechHypercohomologyIsoRightDerivedΓPlus b K n).hom =
      (cechHypercohomology X (ModuleCat.{u} R) n).map
          (((Opens.grothendieckTopology X).complexToPresheaf _ _).map
            (toGodementTotalAtPlus (ModuleCat.{u} R) X b K).hom) ≫
        (CochainComplex.cechHypercohomologyIsoOfFlasque
          ((godementTotalAtPlus (ModuleCat.{u} R) X b).obj K.obj).obj b
          (isFlasque_godementTotalAt_obj_X (ModuleCat.{u} R) X b K.obj) n).inv ≫
        (((godementTotalAtPlus (ModuleCat.{u} R) X b).obj K.obj).sectionsHomologyIsoDerivedHomology
          n).hom ≫
        (DerivedCategory.Plus.homologyFunctor _ n).map
          (rightDerivedΓPlusIsoGodementTotalAt b K).inv :=
  (rfl)

/-- **Naturality of the Čech/derived comparison for complexes.** The comparison
`cechHypercohomologyIsoRightDerivedΓPlus` commutes with the maps induced by a morphism of
complexes of sheaves whose terms vanish below the same chosen bound. -/
@[reassoc]
theorem cechHypercohomologyIsoRightDerivedΓPlus_hom_naturality (b : ℤ)
    {K L : CochainComplex.Plus (X.Sheaf (ModuleCat.{u} R))} [K.obj.IsStrictlyGE b]
    [L.obj.IsStrictlyGE b] (f : K ⟶ L) (n : ℤ) :
    (cechHypercohomology X (ModuleCat.{u} R) n).map
        (((Opens.grothendieckTopology X).complexToPresheaf _ _).map f.hom) ≫
      (cechHypercohomologyIsoRightDerivedΓPlus b L n).hom =
    (cechHypercohomologyIsoRightDerivedΓPlus b K n).hom ≫
      (DerivedCategory.Plus.homologyFunctor _ n).map ((DerivedCategory.Plus.Q ⋙
        (Sheaf.Γ (Opens.grothendieckTopology X)
          (ModuleCat.{u} R)).rightDerivedFunctorPlus).map f) := by
  let H := cechHypercohomology X (ModuleCat.{u} R) n
  let Φ := (Opens.grothendieckTopology X).complexToPresheaf (ModuleCat.{u} R) (ComplexShape.up ℤ)
  let g := (godementTotalAtPlus (ModuleCat.{u} R) X b).map f.hom
  -- the squares for the augmentation, the flasque comparison and the derived comparison; the
  -- square for the sections is
  -- `CochainComplex.Plus.sectionsHomologyIsoDerivedHomology_hom_naturality`
  have h₁ : H.map (Φ.map f.hom) ≫ H.map (Φ.map (toGodementTotalAtPlus _ X b L).hom) =
      H.map (Φ.map (toGodementTotalAtPlus _ X b K).hom) ≫ H.map (Φ.map g.hom) := by
    rw [← H.map_comp, ← H.map_comp, ← Φ.map_comp, ← Φ.map_comp,
      ← ObjectProperty.FullSubcategory.comp_hom, ← ObjectProperty.FullSubcategory.comp_hom,
      toGodementTotalAtPlus_naturality]
  have h₂ := CochainComplex.cechHypercohomologyIsoOfFlasque_naturality
    ((godementTotalAtPlus (ModuleCat.{u} R) X b).obj K.obj).obj
    ((godementTotalAtPlus (ModuleCat.{u} R) X b).obj L.obj).obj b b
    (isFlasque_godementTotalAt_obj_X (ModuleCat.{u} R) X b K.obj)
    (isFlasque_godementTotalAt_obj_X (ModuleCat.{u} R) X b L.obj) g.hom n
  rw [← Iso.eq_inv_comp, ← Category.assoc, ← Iso.comp_inv_eq] at h₂
  have h₃ := rightDerivedΓPlusIsoGodementTotalAt_hom_naturality b K f
  replace h₃ : ((Sheaf.Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R)).mapCochainComplexPlus ⋙
      DerivedCategory.Plus.Q).map g ≫ (rightDerivedΓPlusIsoGodementTotalAt b L).inv =
      (rightDerivedΓPlusIsoGodementTotalAt b K).inv ≫ (DerivedCategory.Plus.Q ⋙
        (Sheaf.Γ (Opens.grothendieckTopology X)
          (ModuleCat.{u} R)).rightDerivedFunctorPlus).map f := by
    rw [Iso.comp_inv_eq, Category.assoc, h₃, Iso.inv_hom_id_assoc]
  rw [cechHypercohomologyIsoRightDerivedΓPlus_hom_eq,
    cechHypercohomologyIsoRightDerivedΓPlus_hom_eq,
    reassoc_of% h₁, reassoc_of% h₂,
    CochainComplex.Plus.sectionsHomologyIsoDerivedHomology_hom_naturality_assoc, Category.assoc,
    Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (fun φ ↦ _ ≫ _ ≫ _ ≫ (DerivedCategory.Plus.homologyFunctor _ n).map φ) h₃

/-- **The Čech/derived comparison extends the canonical map from global sections.** The map
from the cohomology of the global sections of `K` to its Čech hypercohomology, followed by the
comparison `cechHypercohomologyIsoRightDerivedΓPlus`, is the canonical map from the cohomology of
`Γ(K)` to that of `RΓ⁺(K)`, induced by the unit of the right derived functor. -/
@[reassoc]
theorem cechHypercohomologyAugmentation_comp_cechHypercohomologyIsoRightDerivedΓPlus_hom (b : ℤ)
    (K : CochainComplex.Plus (X.Sheaf (ModuleCat.{u} R))) [K.obj.IsStrictlyGE b] (n : ℤ) :
    cechHypercohomologyAugmentation K.obj.sheafPresheaf n ≫
        (cechHypercohomologyIsoRightDerivedΓPlus b K n).hom =
      (K.sectionsHomologyIsoDerivedHomology n).hom ≫ (DerivedCategory.Plus.homologyFunctor _ n).map
        ((Sheaf.Γ (Opens.grothendieckTopology X)
          (ModuleCat.{u} R)).rightDerivedFunctorPlusUnit.app K) := by
  let Γ := Sheaf.Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R)
  let ι := toGodementTotalAtPlus (ModuleCat.{u} R) X b K
  let G := (godementTotalAtPlus (ModuleCat.{u} R) X b).obj K.obj
  have : IsIso (Γ.rightDerivedFunctorPlusUnit.app G) :=
    CategoryTheory.Sheaf.isIso_rightDerivedFunctorPlusUnit_app_Γ_of_isFlasque _
      (isFlasque_godementTotalAt_obj_X (ModuleCat.{u} R) X b K.obj)
  -- on the Godement total, the unit identifies the derived comparison with the derived map of the
  -- augmentation
  have hunit : (Γ.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q).map ι ≫
      (rightDerivedΓPlusIsoGodementTotalAt b K).inv = Γ.rightDerivedFunctorPlusUnit.app K := by
    rw [Iso.comp_inv_eq, ← cancel_mono (Γ.rightDerivedFunctorPlusUnit.app G), Category.assoc,
      rightDerivedΓPlusIsoGodementTotalAt_hom_comp_unit]
    exact Γ.rightDerivedFunctorPlusUnit.naturality ι
  rw [cechHypercohomologyIsoRightDerivedΓPlus_hom_eq,
    cechHypercohomologyAugmentation_naturality_assoc,
    ← CochainComplex.cechHypercohomologyIsoOfFlasque_hom_eq_augmentation G.obj b
      (isFlasque_godementTotalAt_obj_X (ModuleCat.{u} R) X b K.obj) n,
    Iso.hom_inv_id_assoc,
    CochainComplex.Plus.sectionsHomologyIsoDerivedHomology_hom_naturality_assoc, ← Functor.map_comp]
  exact congrArg (fun φ ↦ _ ≫ (DerivedCategory.Plus.homologyFunctor _ n).map φ) hunit

end DerivedCategory

/-- **Čech hypercohomology inverts quasi-isomorphisms of bounded-below complexes.** On a compact
normal space, a quasi-isomorphism of bounded-below complexes of sheaves of modules induces
isomorphisms on the cover-colimit Čech hypercohomology of the presheaves of section complexes,
although it need not be a quasi-isomorphism on the sections over a nonempty open, not even on
global sections. -/
theorem isIso_cechHypercohomology_complexToPresheaf_map_of_quasiIso
    {K L : CochainComplex.Plus (X.Sheaf (ModuleCat.{u} R))} (f : K ⟶ L) [QuasiIso f.hom]
    (n : ℤ) :
    IsIso ((cechHypercohomology X (ModuleCat.{u} R) n).map
      (((Opens.grothendieckTopology X).complexToPresheaf _ _).map f.hom)) := by
  let := HasDerivedCategory.standard (X.Sheaf (ModuleCat.{u} R))
  let := HasDerivedCategory.standard (ModuleCat.{u} R)
  obtain ⟨bK, _⟩ := K.property
  obtain ⟨bL, _⟩ := L.property
  have := K.obj.isStrictlyGE_of_ge (min bK bL) bK (min_le_left _ _)
  have := L.obj.isStrictlyGE_of_ge (min bK bL) bL (min_le_right _ _)
  have : IsIso (DerivedCategory.Plus.Q.map f) := Localization.inverts _
    (CochainComplex.Plus.quasiIso _) f ((CochainComplex.Plus.quasiIso_iff _ f).2 inferInstance)
  have : IsIso ((DerivedCategory.Plus.Q ⋙
      (Sheaf.Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R)).rightDerivedFunctorPlus).map f) :=
    inferInstanceAs (IsIso ((Sheaf.Γ (Opens.grothendieckTopology X)
      (ModuleCat.{u} R)).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map f)))
  have h := cechHypercohomologyIsoRightDerivedΓPlus_hom_naturality (min bK bL) f n
  rw [← Iso.eq_comp_inv] at h
  rw [h]
  infer_instance

end TauCeti.Topology
