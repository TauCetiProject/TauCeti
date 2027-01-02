/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FilteredColimits
public import TauCeti.Algebra.Homology.ModuleCat.Perfect.Basic
public import TauCeti.CategoryTheory.ObjectProperty.Shift
public import TauCeti.Topology.Sheaves.DerivedPullback
public import TauCeti.Topology.Sheaves.Stalks.OnePoint
public import TauCeti.Topology.Stratification.Constructible
public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
import TauCeti.Topology.ContinuousMap.CodRestrict

/-!
# Perfect-constructible complexes of sheaves

Let `Λ` be a ring and `X` a topological space. An object `K` of the derived category of sheaves
of `Λ`-modules on `X` is *perfect-constant* (`DerivedCategory.IsPerfectConstant`) when it is
isomorphic to the constant complex associated with a perfect complex of `Λ`-modules, and
*perfect-constant on* a subset `Z` (`DerivedCategory.IsPerfectConstantOn`) when its restriction
to `Z` is perfect-constant. It is *perfect-constructible*
(`DerivedCategory.IsPerfectConstructible`) when `X` is the disjoint union of finitely many
constructible locally closed subsets on each of which `K` is perfect-constant.
The fixed-subset predicate needs derived categories only for `X` and `Z`. For stratifications
we choose a derived category for each subset of `X`.

Inverse images, constant sheaves and stalks are exact functors, and they act on the derived
categories termwise, see `TauCeti.Topology.Sheaves.DerivedPullback`.

This is the notion for sheaves on a spectral space that defines perfect-constructible complexes on
diamonds, where the étale sheaves on a strictly totally disconnected perfectoid space are the
sheaves on its underlying spectral space. The definitions make sense on every topological space;
spectrality enters only through the preimages of constructible subsets.

## Main declarations

* `DerivedCategory.IsPerfectConstant`, `DerivedCategory.IsPerfectConstantOn`,
  `DerivedCategory.IsPerfectConstructible`: the definitions.
* `DerivedCategory.IsPerfectConstantOn.mono`: perfect-constancy passes to smaller subsets, so a
  stratification can be refined.
* `DerivedCategory.isConstructible_and_isPerfectConstantOn_of_le`: a constructible refinement of a
  witnessing stratification is a witness.
* `DerivedCategory.IsPerfectConstructible.hasConstructibleStratification_and`: two
  perfect-constructible complexes are perfect-constant on the strata of one stratification.
* `DerivedCategory.IsPerfectConstructible.pullback`: the inverse image along a spectral map from a
  quasi-separated space to a quasi-compact space is perfect-constructible.
* `DerivedCategory.IsPerfectConstructible.isPerfect_stalk`: the stalks are perfect complexes.
* `DerivedCategory.isPerfectConstant_constantSheaf_iff`,
  `DerivedCategory.isPerfectConstructible_constantSheaf_iff`: on a nonempty space, a constant
  complex is perfect-constant, and perfect-constructible, exactly when its value is perfect.
* `DerivedCategory.isPerfectConstructible_iff_isPerfect_stalk`: on an indiscrete space, for instance
  a point, perfect-constructibility is perfectness of the stalk.

## References

* P. Scholze, *Étale cohomology of diamonds*, arXiv:1709.07343, Definition 20.11.

The definitions follow those of constructible sheaves of modules in
`TauCeti.Topology.Sheaves.Constructible.Basic`.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Topology Function TauCeti.DerivedDeRham

universe w w' w'' w''' u v vY vSubY

namespace DerivedCategory

open TopCat TopCat.Sheaf

variable {Λ : Type v} [Ring Λ] [HasDerivedCategory.{w'} (ModuleCat.{u} Λ)] {X Y : TopCat.{u}}

section PerfectConstant

variable [HasDerivedCategory.{w} (X.Sheaf (ModuleCat.{u} Λ))]

/-- An object of the derived category of sheaves of `Λ`-modules is *perfect-constant* when it is
isomorphic to the constant complex associated with a perfect complex of `Λ`-modules. -/
def IsPerfectConstant (K : DerivedCategory (X.Sheaf (ModuleCat.{u} Λ))) : Prop :=
  ObjectProperty.map (IsPerfect Λ) (constantSheaf (Opens.grothendieckTopology X)
    (ModuleCat.{u} Λ)).mapDerivedCategory K

theorem isPerfectConstant_iff {K : DerivedCategory (X.Sheaf (ModuleCat.{u} Λ))} :
    IsPerfectConstant K ↔ ∃ P : DerivedCategory (ModuleCat.{u} Λ), IsPerfect Λ P ∧
      Nonempty ((constantSheaf (Opens.grothendieckTopology X)
        (ModuleCat.{u} Λ)).mapDerivedCategory.obj P ≅ K) :=
  ObjectProperty.prop_map_iff _ _ _

instance : ObjectProperty.IsClosedUnderIsomorphisms (IsPerfectConstant (Λ := Λ) (X := X)) :=
  inferInstanceAs (ObjectProperty.IsClosedUnderIsomorphisms (ObjectProperty.map (IsPerfect Λ)
    (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} Λ)).mapDerivedCategory))

instance : ObjectProperty.IsStableUnderShift (IsPerfectConstant (Λ := Λ) (X := X)) ℤ :=
  inferInstanceAs (ObjectProperty.IsStableUnderShift (ObjectProperty.map (IsPerfect Λ)
    (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} Λ)).mapDerivedCategory) ℤ)

/-- An integral shift preserves and reflects perfect-constancy. -/
@[simp]
theorem isPerfectConstant_shift_iff (K : DerivedCategory (X.Sheaf (ModuleCat.{u} Λ)))
    (n : ℤ) : IsPerfectConstant (K⟦n⟧) ↔ IsPerfectConstant K :=
  ObjectProperty.prop_shift_iff_of_isStableUnderShift IsPerfectConstant K n

instance : ObjectProperty.ContainsZero (IsPerfectConstant (Λ := Λ) (X := X)) := by
  -- With distinct ring and module universes, countable limits use small diagram shapes.
  have : HasCountableLimits (ModuleCat.{u} Λ) :=
    ⟨fun _ _ _ ↦ ModuleCat.hasLimitsOfShape⟩
  exact inferInstanceAs (ObjectProperty.ContainsZero (ObjectProperty.map (IsPerfect Λ)
    (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} Λ)).mapDerivedCategory))

/-- The constant complex associated with a perfect complex is perfect-constant. -/
theorem isPerfectConstant_constantSheaf {P : DerivedCategory (ModuleCat.{u} Λ)}
    (hP : IsPerfect Λ P) :
    IsPerfectConstant ((constantSheaf (Opens.grothendieckTopology X)
      (ModuleCat.{u} Λ)).mapDerivedCategory.obj P) :=
  ObjectProperty.prop_map_obj _ _ hP

/-- Perfect-constancy is invariant under isomorphism in the derived category. -/
theorem IsPerfectConstant.of_iso {K L : DerivedCategory (X.Sheaf (ModuleCat.{u} Λ))} (e : K ≅ L)
    (hK : IsPerfectConstant K) : IsPerfectConstant L :=
  ObjectProperty.prop_of_iso _ e hK

theorem isPerfectConstant_iff_of_iso {K L : DerivedCategory (X.Sheaf (ModuleCat.{u} Λ))}
    (e : K ≅ L) : IsPerfectConstant K ↔ IsPerfectConstant L :=
  ObjectProperty.prop_iff_of_iso _ e

/-- A zero object is perfect-constant. -/
theorem isPerfectConstant_of_isZero {K : DerivedCategory (X.Sheaf (ModuleCat.{u} Λ))}
    (hK : IsZero K) : IsPerfectConstant K :=
  ObjectProperty.prop_of_isZero _ hK

/-- The inverse image of a perfect-constant complex is perfect-constant, with the same value. -/
theorem IsPerfectConstant.pullback [HasDerivedCategory.{w''} (Y.Sheaf (ModuleCat.{u} Λ))]
    {K : DerivedCategory (X.Sheaf (ModuleCat.{u} Λ))}
    (hK : IsPerfectConstant K) (f : Y ⟶ X) :
    IsPerfectConstant ((derivedPullback (ModuleCat.{u} Λ) f).obj K) :=
  let ⟨P, hP, ⟨e⟩⟩ := hK
  ⟨P, hP, ⟨((constantSheafCompDerivedPullbackIso (ModuleCat.{u} Λ) f).app P).symm ≪≫
    (derivedPullback (ModuleCat.{u} Λ) f).mapIso e⟩⟩

/-- The stalks of a perfect-constant complex are perfect. -/
theorem IsPerfectConstant.isPerfect_stalk {K : DerivedCategory (X.Sheaf (ModuleCat.{u} Λ))}
    (hK : IsPerfectConstant K) (x : X) :
    IsPerfect Λ ((forget (ModuleCat.{u} Λ) X ⋙
      Presheaf.stalkFunctor (ModuleCat.{u} Λ) x).mapDerivedCategory.obj K) :=
  let ⟨P, hP, ⟨e⟩⟩ := hK
  hP.of_iso (((constantSheafCompDerivedStalkIso (ModuleCat.{u} Λ) x).app P).symm ≪≫
    (forget (ModuleCat.{u} Λ) X ⋙
      Presheaf.stalkFunctor (ModuleCat.{u} Λ) x).mapDerivedCategory.mapIso e)

/-- On a nonempty space, the constant complex associated with a complex `P` of modules is
perfect-constant exactly when `P` is perfect. -/
@[simp]
theorem isPerfectConstant_constantSheaf_iff [Nonempty X] {P : DerivedCategory (ModuleCat.{u} Λ)} :
    IsPerfectConstant ((constantSheaf (Opens.grothendieckTopology X)
      (ModuleCat.{u} Λ)).mapDerivedCategory.obj P) ↔ IsPerfect Λ P :=
  ⟨fun h ↦ (h.isPerfect_stalk (Classical.arbitrary X)).of_iso
    ((constantSheafCompDerivedStalkIso (ModuleCat.{u} Λ) (Classical.arbitrary X)).app P),
    isPerfectConstant_constantSheaf⟩

/-- The stalk of an inverse image at `y` is perfect exactly when the stalk at `f y` is. -/
@[simp]
theorem isPerfect_stalk_derivedPullback_iff [HasDerivedCategory.{w''} (Y.Sheaf (ModuleCat.{u} Λ))]
    (f : Y ⟶ X) (y : Y)
    (K : DerivedCategory (X.Sheaf (ModuleCat.{u} Λ))) :
    IsPerfect Λ ((forget (ModuleCat.{u} Λ) Y ⋙ Presheaf.stalkFunctor (ModuleCat.{u} Λ)
      y).mapDerivedCategory.obj ((derivedPullback (ModuleCat.{u} Λ) f).obj K)) ↔
    IsPerfect Λ ((forget (ModuleCat.{u} Λ) X ⋙ Presheaf.stalkFunctor (ModuleCat.{u} Λ)
      (f y)).mapDerivedCategory.obj K) :=
  let e := (derivedPullbackCompStalkIso (ModuleCat.{u} Λ) f y).app K
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

end PerfectConstant

variable [HasDerivedCategory.{w} (X.Sheaf (ModuleCat.{u} Λ))]

section PerfectConstantOn

/-- An object of the derived category of sheaves of `Λ`-modules is *perfect-constant on* a subset
`Z` when its restriction to `Z`, with the subspace topology, is isomorphic to the constant complex
associated with a perfect complex of `Λ`-modules. -/
def IsPerfectConstantOn (K : DerivedCategory (X.Sheaf (ModuleCat.{u} Λ))) (Z : Set X)
    [HasDerivedCategory.{w''} ((TopCat.of Z).Sheaf (ModuleCat.{u} Λ))] : Prop :=
  ObjectProperty.inverseImage IsPerfectConstant (derivedPullback (ModuleCat.{u} Λ)
    (TopCat.ofHom (ContinuousMap.subtypeVal Z) : TopCat.of Z ⟶ X)) K

variable {K L : DerivedCategory (X.Sheaf (ModuleCat.{u} Λ))} {Z Z' : Set X}

section FixedSubset

variable [HasDerivedCategory.{w''} ((TopCat.of Z).Sheaf (ModuleCat.{u} Λ))]

theorem isPerfectConstantOn_iff :
    IsPerfectConstantOn K Z ↔ IsPerfectConstant
      ((derivedPullback (ModuleCat.{u} Λ)
        (TopCat.ofHom (ContinuousMap.subtypeVal Z) : TopCat.of Z ⟶ X)).obj K) :=
  Iff.rfl

/-- An integral shift preserves and reflects perfect-constancy on a fixed subset. -/
@[simp]
theorem isPerfectConstantOn_shift_iff (n : ℤ) :
    IsPerfectConstantOn (K⟦n⟧) Z ↔ IsPerfectConstantOn K Z :=
  have h (Y : TopCat.{u}) [HasDerivedCategory.{w''} (Y.Sheaf (ModuleCat.{u} Λ))]
      (F : DerivedCategory (X.Sheaf (ModuleCat.{u} Λ)) ⥤
        DerivedCategory (Y.Sheaf (ModuleCat.{u} Λ))) [F.CommShift ℤ] :
      IsPerfectConstant (F.obj (K⟦n⟧)) ↔ IsPerfectConstant (F.obj K) :=
    ObjectProperty.prop_shift_iff_of_isStableUnderShift
      (ObjectProperty.inverseImage IsPerfectConstant F) K n
  h (TopCat.of Z) (derivedPullback (ModuleCat.{u} Λ)
    (TopCat.ofHom (ContinuousMap.subtypeVal Z) : TopCat.of Z ⟶ X))

/-- A shift preserves perfect-constancy on the same subset. -/
theorem IsPerfectConstantOn.shift (hK : IsPerfectConstantOn K Z) (n : ℤ) :
    IsPerfectConstantOn (K⟦n⟧) Z :=
  (isPerfectConstantOn_shift_iff n).mpr hK

/-- Perfect-constancy on a subset is invariant under isomorphism in the derived category. -/
theorem IsPerfectConstantOn.of_iso (e : K ≅ L) (hK : IsPerfectConstantOn K Z) :
    IsPerfectConstantOn L Z :=
  IsPerfectConstant.of_iso (Functor.mapIso _ e) hK

theorem isPerfectConstantOn_iff_of_iso (e : K ≅ L) :
    IsPerfectConstantOn K Z ↔ IsPerfectConstantOn L Z :=
  ⟨.of_iso e, .of_iso e.symm⟩

/-- If `K` is perfect-constant on `Z`, then its inverse image along any continuous map with values
in `Z` is perfect-constant. -/
theorem IsPerfectConstantOn.isPerfectConstant_pullback (hK : IsPerfectConstantOn K Z)
    {T : TopCat.{u}} [HasDerivedCategory.{w'''} (T.Sheaf (ModuleCat.{u} Λ))]
    (φ : T ⟶ X) (hφ : ∀ t, φ t ∈ Z) :
    IsPerfectConstant ((derivedPullback (ModuleCat.{u} Λ) φ).obj K) :=
  -- `φ` factors through the inclusion of `Z`.
  let i : TopCat.of Z ⟶ X := TopCat.ofHom (ContinuousMap.subtypeVal Z)
  let ψ : T ⟶ TopCat.of Z := TopCat.ofHom (φ.hom.codRestrict Z hφ)
  (IsPerfectConstant.pullback hK ψ).of_iso
    ((derivedPullbackCompIsoOfEq (ModuleCat.{u} Λ) (g := ψ) (f := i) (h := φ)
      (TopCat.ext fun t ↦ φ.hom.coe_codRestrict_apply Z hφ t)).app K)

/-- A complex that is perfect-constant on `Z` is perfect-constant on every subset of `Z`. -/
theorem IsPerfectConstantOn.mono
    [HasDerivedCategory.{w'''} ((TopCat.of Z').Sheaf (ModuleCat.{u} Λ))]
    (hK : IsPerfectConstantOn K Z) (hZ : Z' ⊆ Z) :
    IsPerfectConstantOn K Z' :=
  hK.isPerfectConstant_pullback _ fun z ↦ hZ z.property

end FixedSubset

section Refinement

variable [∀ s : Set X, HasDerivedCategory.{w''} ((TopCat.of s).Sheaf (ModuleCat.{u} Λ))]

/-- A constructible refinement `S` of a stratification `T` on whose strata `K` is perfect-constant
witnesses the perfect-constructibility of `K`. -/
theorem isConstructible_and_isPerfectConstantOn_of_le {S T : TauCeti.FiniteStratification X}
    (hST : S ≤ T) (hS : ∀ s ∈ S.parts, Topology.IsConstructible s)
    (hT : ∀ t ∈ T.parts, IsPerfectConstantOn K t) :
    ∀ s ∈ S.parts, Topology.IsConstructible s ∧ IsPerfectConstantOn K s :=
  TauCeti.FiniteStratification.isConstructible_and_of_le hST hS (fun _ _ h h' ↦ h'.mono h) hT

end Refinement

/-- The inverse image along `f` of a complex that is perfect-constant on `Z` is perfect-constant on
`f ⁻¹' Z`. -/
theorem IsPerfectConstantOn.pullback
    [HasDerivedCategory.{w''} ((TopCat.of Z).Sheaf (ModuleCat.{u} Λ))]
    [HasDerivedCategory.{vY} (Y.Sheaf (ModuleCat.{u} Λ))]
    (hK : IsPerfectConstantOn K Z) (f : Y ⟶ X)
    [HasDerivedCategory.{vSubY} ((TopCat.of ↑(f ⁻¹' Z)).Sheaf (ModuleCat.{u} Λ))] :
    IsPerfectConstantOn ((derivedPullback (ModuleCat.{u} Λ) f).obj K) (f ⁻¹' Z) :=
  let j : TopCat.of ↑(f ⁻¹' Z) ⟶ Y := TopCat.ofHom (ContinuousMap.subtypeVal _)
  (hK.isPerfectConstant_pullback (j ≫ f) fun y ↦ y.property).of_iso
    ((derivedPullbackCompIsoOfEq (ModuleCat.{u} Λ) rfl).app K).symm

/-- A perfect-constant complex is perfect-constant on every subset. -/
theorem IsPerfectConstant.isPerfectConstantOn (hK : IsPerfectConstant K) (Z : Set X)
    [HasDerivedCategory.{w''} ((TopCat.of Z).Sheaf (ModuleCat.{u} Λ))] :
    IsPerfectConstantOn K Z :=
  hK.pullback _

/-- A complex is perfect-constant on the whole space exactly when it is perfect-constant. -/
@[simp]
theorem isPerfectConstantOn_univ_iff
    [HasDerivedCategory.{w''} ((TopCat.of (Set.univ : Set X)).Sheaf (ModuleCat.{u} Λ))] :
    IsPerfectConstantOn K Set.univ ↔ IsPerfectConstant K :=
  ⟨fun hK ↦ (hK.isPerfectConstant_pullback (𝟙 X) fun _ ↦ Set.mem_univ _).of_iso
    ((derivedPullbackIdIso (ModuleCat.{u} Λ) X).app K),
    fun hK ↦ hK.isPerfectConstantOn _⟩

/-- If `K` is perfect-constant on `Z`, its stalks at the points of `Z` are perfect. -/
theorem IsPerfectConstantOn.isPerfect_stalk
    [HasDerivedCategory.{w''} ((TopCat.of Z).Sheaf (ModuleCat.{u} Λ))]
    (hK : IsPerfectConstantOn K Z) {x : X} (hx : x ∈ Z) :
    IsPerfect Λ ((forget (ModuleCat.{u} Λ) X ⋙
      Presheaf.stalkFunctor (ModuleCat.{u} Λ) x).mapDerivedCategory.obj K) := by
  let j : TopCat.of Z ⟶ X := TopCat.ofHom (ContinuousMap.subtypeVal Z)
  exact (isPerfect_stalk_derivedPullback_iff j ⟨x, hx⟩ K).1
    (IsPerfectConstant.isPerfect_stalk hK ⟨x, hx⟩)

end PerfectConstantOn

section PerfectConstructible

variable [∀ s : Set X, HasDerivedCategory.{w''} ((TopCat.of s).Sheaf (ModuleCat.{u} Λ))]

/-- An object of the derived category of sheaves of `Λ`-modules is *perfect-constructible* when the
space is the union of finitely many pairwise disjoint constructible locally closed subsets on each
of which the object is perfect-constant. -/
def IsPerfectConstructible (K : DerivedCategory (X.Sheaf (ModuleCat.{u} Λ))) : Prop :=
  TauCeti.HasConstructibleStratification (fun s ↦ IsPerfectConstantOn K s)

variable {K L : DerivedCategory (X.Sheaf (ModuleCat.{u} Λ))}

/-- Perfect-constructibility is the existence of a finite constructible stratification on whose
strata the complex is perfect-constant. -/
theorem isPerfectConstructible_def :
    IsPerfectConstructible K ↔
      TauCeti.HasConstructibleStratification (fun s ↦ IsPerfectConstantOn K s) :=
  Iff.rfl

/-- Perfect-constructibility in terms of a finite family of strata, some of which may be empty. -/
theorem isPerfectConstructible_iff :
    IsPerfectConstructible K ↔ ∃ (n : ℕ) (Z : Fin n → Set X),
      (∀ i, Topology.IsConstructible (Z i) ∧ IsLocallyClosed (Z i)) ∧
      Pairwise (Disjoint on Z) ∧ ⋃ i, Z i = Set.univ ∧ ∀ i, IsPerfectConstantOn K (Z i) :=
  TauCeti.hasConstructibleStratification_iff_exists_fin (P := fun s ↦ IsPerfectConstantOn K s)

/-- Perfect-constructibility is invariant under isomorphism in the derived category. -/
theorem IsPerfectConstructible.of_iso (e : K ≅ L) (hK : IsPerfectConstructible K) :
    IsPerfectConstructible L :=
  hK.mono fun _ h ↦ h.of_iso e

theorem isPerfectConstructible_iff_of_iso (e : K ≅ L) :
    IsPerfectConstructible K ↔ IsPerfectConstructible L :=
  ⟨.of_iso e, .of_iso e.symm⟩

instance : ObjectProperty.IsClosedUnderIsomorphisms
    (IsPerfectConstructible (Λ := Λ) (X := X)) where
  of_iso e hK := hK.of_iso e

/-- Every integral shift of a perfect-constructible complex is perfect-constructible. -/
theorem IsPerfectConstructible.shift (hK : IsPerfectConstructible K) (n : ℤ) :
    IsPerfectConstructible (K⟦n⟧) :=
  TauCeti.HasConstructibleStratification.mono hK fun _ h ↦ h.shift n

instance : ObjectProperty.IsStableUnderShift (IsPerfectConstructible (Λ := Λ) (X := X)) ℤ where
  isStableUnderShiftBy n := ⟨fun _ h ↦ h.shift n⟩

/-- An integral shift preserves and reflects perfect-constructibility. -/
@[simp]
theorem isPerfectConstructible_shift_iff (K : DerivedCategory (X.Sheaf (ModuleCat.{u} Λ)))
    (n : ℤ) : IsPerfectConstructible (K⟦n⟧) ↔ IsPerfectConstructible K :=
  ObjectProperty.prop_shift_iff_of_isStableUnderShift IsPerfectConstructible K n

/-- A perfect-constant complex is perfect-constructible, using the trivial stratification.
It has one stratum when the space is nonempty and none otherwise. -/
theorem IsPerfectConstant.isPerfectConstructible (hK : IsPerfectConstant K) :
    IsPerfectConstructible K :=
  TauCeti.HasConstructibleStratification.of_univ (hK.isPerfectConstantOn _)

/-- A zero object is perfect-constructible. -/
theorem isPerfectConstructible_of_isZero (hK : IsZero K) : IsPerfectConstructible K :=
  (isPerfectConstant_of_isZero hK).isPerfectConstructible

/-- Two perfect-constructible complexes have a common stratification: both are perfect-constant on
each stratum. -/
theorem IsPerfectConstructible.hasConstructibleStratification_and (hK : IsPerfectConstructible K)
    (hL : IsPerfectConstructible L) : TauCeti.HasConstructibleStratification fun Z ↦
      IsPerfectConstantOn K Z ∧ IsPerfectConstantOn L Z :=
  hK.and hL (fun _ _ h h' ↦ h'.mono h) fun _ _ h h' ↦ h'.mono h

/-- The stalks of a perfect-constructible complex are perfect. -/
theorem IsPerfectConstructible.isPerfect_stalk (hK : IsPerfectConstructible K) (x : X) :
    IsPerfect Λ ((forget (ModuleCat.{u} Λ) X ⋙
      Presheaf.stalkFunctor (ModuleCat.{u} Λ) x).mapDerivedCategory.obj K) :=
  let ⟨_, hx, h⟩ := TauCeti.HasConstructibleStratification.exists_mem hK x
  h.isPerfect_stalk hx

/-- The inverse image of a perfect-constructible complex along a spectral map from a quasi-separated
space to a quasi-compact space, for instance a spectral map of spectral spaces, is
perfect-constructible. The nonempty preimages of the strata stratify the source. -/
theorem IsPerfectConstructible.pullback [CompactSpace X] [QuasiSeparatedSpace Y]
    [HasDerivedCategory.{vY} (Y.Sheaf (ModuleCat.{u} Λ))]
    [∀ s : Set Y, HasDerivedCategory.{vSubY} ((TopCat.of s).Sheaf (ModuleCat.{u} Λ))]
    (hK : IsPerfectConstructible K) (f : Y ⟶ X) (hf : IsSpectralMap f) :
    IsPerfectConstructible ((derivedPullback (ModuleCat.{u} Λ) f).obj K) :=
  hK.preimage_of_isSpectralMap hf fun _ h ↦ h.pullback f

/-- On a nonempty space, the constant complex associated with a complex `P` of modules is
perfect-constructible exactly when `P` is perfect. -/
@[simp]
theorem isPerfectConstructible_constantSheaf_iff [Nonempty X]
    {P : DerivedCategory (ModuleCat.{u} Λ)} :
    IsPerfectConstructible ((constantSheaf (Opens.grothendieckTopology X)
      (ModuleCat.{u} Λ)).mapDerivedCategory.obj P) ↔ IsPerfect Λ P :=
  ⟨fun h ↦ (h.isPerfect_stalk (Classical.arbitrary X)).of_iso
    ((constantSheafCompDerivedStalkIso (ModuleCat.{u} Λ) (Classical.arbitrary X)).app P),
    fun h ↦ (isPerfectConstant_constantSheaf h).isPerfectConstructible⟩

/-- On an indiscrete space, for instance on a space with only the point `x`, a complex of sheaves is
perfect-constructible exactly when its stalk at `x` is a perfect complex of modules. -/
theorem isPerfectConstructible_iff_isPerfect_stalk [IndiscreteTopology X] (x : X) :
    IsPerfectConstructible K ↔ IsPerfect Λ ((forget (ModuleCat.{u} Λ) X ⋙
      Presheaf.stalkFunctor (ModuleCat.{u} Λ) x).mapDerivedCategory.obj K) :=
  ⟨fun h ↦ h.isPerfect_stalk x, fun h ↦ (isPerfectConstant_constantSheaf h).isPerfectConstructible
    |>.of_iso ((Functor.mapDerivedCategoryCompIso _ _ ≪≫
      NatIso.mapDerivedCategoryToId
        (stalkFunctorCompConstantSheafIso (ModuleCat.{u} Λ) x)).app K)⟩

end PerfectConstructible

end DerivedCategory
