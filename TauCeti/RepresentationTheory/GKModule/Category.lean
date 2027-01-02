/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GKModule.Compatible
public import TauCeti.RepresentationTheory.GKModule.Hom
public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# The category of `(𝔤, K)`-modules

`TauCeti.GKModule Ad V` is a `(𝔤, K)`-module structure on a given `𝔤`-module `V`. This file bundles
the structure with its carrier. The bundled `(𝔤, K)`-modules form a category, with the morphisms
`TauCeti.GKModule.Hom`. When `K` is a Lie group with a map `ι : Lie K → 𝔤`, the modules compatible
with `ι` form a full subcategory. For a real reductive group with maximal compact subgroup `K`, this
is the category of `(𝔤, K)`-modules of harmonic analysis.

## Main definitions

* `TauCeti.GKModuleCat Ad`: the category of `(𝔤, K)`-modules.
* `TauCeti.GKModuleCat.isoOfBijective`: a bijective morphism as an isomorphism.
* `TauCeti.GKModuleCat.compatibleProperty ι`: the property of being compatible with `ι`.
* `TauCeti.CompatibleGKMod Ad ι`: the full subcategory of the compatible `(𝔤, K)`-modules.

## References

* A. W. Knapp and D. A. Vogan, *Cohomological Induction and Unitary Representations*, Princeton
  University Press (1995), Chapter I.
-/

public section

open CategoryTheory Representation
open scoped ContDiff Manifold

universe v u₁ u₂ u₃

namespace TauCeti

section Category

variable {k : Type u₁} {𝔤 : Type u₂} {K : Type u₃} [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤] [Monoid K]

/-- The category of **`(𝔤, K)`-modules**, for a monoid `K` acting on the Lie algebra `𝔤` through
`Ad`. The morphisms are the maps of `𝔤`-modules which commute with `K`. -/
structure GKModuleCat (Ad : Representation k K 𝔤) [IsLieAction Ad] where
  /-- The underlying vector space. -/
  carrier : Type v
  [addCommGroup : AddCommGroup carrier]
  [module : Module k carrier]
  [lieRingModule : LieRingModule 𝔤 carrier]
  [lieModule : LieModule k 𝔤 carrier]
  /-- The `(𝔤, K)`-module structure. -/
  gkModule : GKModule Ad carrier

namespace GKModuleCat

attribute [instance] addCommGroup module lieRingModule lieModule

variable {Ad : Representation k K 𝔤} [IsLieAction Ad]

instance : CoeSort (GKModuleCat.{v} Ad) (Type v) :=
  ⟨carrier⟩

/-- Bundle a `(𝔤, K)`-module. -/
abbrev of {V : Type v} [AddCommGroup V] [Module k V] [LieRingModule 𝔤 V] [LieModule k 𝔤 V]
    (M : GKModule Ad V) : GKModuleCat.{v} Ad :=
  ⟨V, M⟩

/-- A morphism of bundled `(𝔤, K)`-modules. -/
@[ext]
structure Hom (M N : GKModuleCat.{v} Ad) where
  /-- The underlying morphism. Use `TauCeti.GKModuleCat.Hom.hom` to access it. -/
  hom' : M.gkModule.Hom N.gkModule

instance : Category (GKModuleCat.{v} Ad) where
  Hom M N := Hom M N
  id M := ⟨GKModule.Hom.id M.gkModule⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

instance : ConcreteCategory (GKModuleCat.{v} Ad) fun M N ↦ M.gkModule.Hom N.gkModule where
  hom := Hom.hom'
  ofHom := Hom.mk
  id_apply v := GKModule.Hom.id_apply v
  comp_apply f g v := GKModule.Hom.comp_apply g.hom' f.hom' v

variable {M N P : GKModuleCat.{v} Ad}

/-- The morphism of `(𝔤, K)`-modules underlying a morphism of the category. -/
abbrev Hom.hom (f : M ⟶ N) : M.gkModule.Hom N.gkModule :=
  ConcreteCategory.hom f

/-- A morphism of `(𝔤, K)`-modules as a morphism of the category. -/
abbrev ofHom (f : M.gkModule.Hom N.gkModule) : M ⟶ N :=
  ConcreteCategory.ofHom f

@[simp]
theorem hom_id : (𝟙 M : M ⟶ M).hom = GKModule.Hom.id M.gkModule :=
  (rfl)

@[simp]
theorem hom_comp (f : M ⟶ N) (g : N ⟶ P) : (f ≫ g).hom = g.hom.comp f.hom :=
  (rfl)

@[simp]
theorem ofHom_id : ofHom (GKModule.Hom.id M.gkModule) = 𝟙 M :=
  (rfl)

@[simp]
theorem ofHom_comp (f : M.gkModule.Hom N.gkModule) (g : N.gkModule.Hom P.gkModule) :
    ofHom (g.comp f) = ofHom f ≫ ofHom g :=
  (rfl)

/-- A bijective morphism of `(𝔤, K)`-modules is an isomorphism of the category. -/
noncomputable def isoOfBijective (φ : M.gkModule.Hom N.gkModule) (h : Function.Bijective φ) :
    M ≅ N where
  hom := ofHom φ
  inv := ofHom (φ.inverse h)
  hom_inv_id := by ext v; simp
  inv_hom_id := by ext v; simp

@[simp]
theorem isoOfBijective_hom (φ : M.gkModule.Hom N.gkModule) (h : Function.Bijective φ) :
    (isoOfBijective φ h).hom = ofHom φ :=
  (rfl)

@[simp]
theorem isoOfBijective_inv (φ : M.gkModule.Hom N.gkModule) (h : Function.Bijective φ) :
    (isoOfBijective φ h).inv = ofHom (φ.inverse h) :=
  (rfl)

end GKModuleCat

end Category

section Compatible

variable {k : Type u₁} [NontriviallyNormedField k] [NormedAlgebra ℝ k]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {K : Type u₃} [TopologicalSpace K] [ChartedSpace H K] [Group K]
  {𝔤 : Type u₂} [LieRing 𝔤] [LieAlgebra k 𝔤] [Module ℝ 𝔤]
  (Ad : Representation k K 𝔤) [IsLieAction Ad] (ι : GroupLieAlgebra I K →ₗ[ℝ] 𝔤)

/-- The property of a `(𝔤, K)`-module of being **compatible** with a linear map `ι : Lie K → 𝔤`:
`K` acts smoothly on the finite-dimensional stable subspaces, and the differential of its action is
the action of `𝔤` through `ι`. -/
def GKModuleCat.compatibleProperty : ObjectProperty (GKModuleCat.{v} Ad) :=
  fun M ↦ M.gkModule.IsCompatible ι

/-- The category of **compatible `(𝔤, K)`-modules**. -/
abbrev CompatibleGKMod := (GKModuleCat.compatibleProperty.{v} Ad ι).FullSubcategory

variable {Ad ι}

@[simp]
theorem GKModuleCat.compatibleProperty_iff (M : GKModuleCat.{v} Ad) :
    compatibleProperty Ad ι M ↔ M.gkModule.IsCompatible ι :=
  Iff.rfl

/-- The `(𝔤, K)`-module underlying an object of `CompatibleGKMod Ad ι` is compatible. -/
theorem CompatibleGKMod.isCompatible (M : CompatibleGKMod.{v} Ad ι) :
    M.obj.gkModule.IsCompatible ι :=
  M.property

end Compatible

end TauCeti
