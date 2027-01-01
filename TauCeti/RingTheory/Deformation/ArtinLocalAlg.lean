/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.RingTheory.DualNumber
public import Mathlib.RingTheory.LocalRing.Pullback
public import TauCeti.Algebra.Category.CommAlgCat.FirstOrderThickening
public import TauCeti.Algebra.DualNumber.Basic
public import TauCeti.RingTheory.Artinian.RestrictScalars
public import TauCeti.RingTheory.Ideal.PrincipalUnitGroup

import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.RingTheory.HopkinsLevitzki
import TauCeti.RingTheory.Pullback

/-!
# The Artinian coefficient category

Fix a commutative ring `Λ` and a field `k` with a `Λ`-algebra structure. The *Artinian coefficient
category* `C_Λ` has as objects the Artinian local `Λ`-algebras `A` together with a surjective
`Λ`-algebra map `A → k`, and as morphisms the `Λ`-algebra maps compatible with these maps to `k`
(Stacks, Definition 90.3.1 (06GC), in the setting of Section 90.2 (06G9)). It is the source
category of the deformation functors of formal deformation theory: a deformation problem over `k`
is a functor `C_Λ ⥤ Type` recording the deformations over each Artinian thickening of `k`.

Since `A` is local and `A → k` is a surjection onto a field, the kernel of the augmentation is the
maximal ideal of `A` (`TauCeti.Deformation.ArtinLocalAlg.ker_augmentation`), so the augmentation
identifies the residue field of `A` with `k`. It follows that every morphism of `C_Λ` is a local
homomorphism (`TauCeti.Deformation.ArtinLocalAlg.isLocalHom`). We realise `C_Λ` as a full
subcategory of `Over (CommAlgCat.of Λ k)`.

The test objects of deformation theory are small extensions: surjections `A' → A` in `C_Λ` whose
kernel is a nonzero principal ideal killed by the maximal ideal of `A'` (Stacks, Definition 90.3.2
(06GD)). The basic one is the augmentation `k[ε] → k` of the dual numbers, the source of the
tangent space of a deformation functor.

Schlessinger's conditions compare the values of a deformation functor on a fibre product
`A' ×_A A''` with those on `A'` and `A''`. For `A'' → A` surjective this fibre product is again an
object of `C_Λ` (Stacks, Lemma 90.3.8 (06GH)): the subalgebra `AlgHom.pullback` of `A' × A''` is
local (`AlgHom.isLocalRing_pullback`), and it is Artinian, as it maps onto the residue fields of
the Artinian local rings `A'` and `A''`
(`TauCeti.isArtinian_of_isNilpotent_of_surjective_algebraMap_quotient`).

The Stacks Project assumes moreover that `Λ` is Noetherian and `k` is finite over `Λ`. Neither
hypothesis is needed for the definitions and results here, except that `k` is assumed to be finite
over `Λ` in `TauCeti.Deformation.ArtinLocalAlg.finite` and
`TauCeti.Deformation.ArtinLocalAlg.finite_forget_obj`.

## Main definitions

* `TauCeti.Deformation.IsArtinLocalAug Λ k`: the property of an object of
  `Over (CommAlgCat.of Λ k)` of being an Artinian local algebra with surjective augmentation.
* `TauCeti.Deformation.ArtinLocalAlg Λ k`: the Artinian coefficient category `C_Λ`.
* `TauCeti.Deformation.ArtinLocalAlg.augmentation`: the augmentation `A → k` of an object.
* `TauCeti.Deformation.ArtinLocalAlg.forget Λ k`: the functor to commutative `Λ`-algebras which
  forgets the augmentation.
* `TauCeti.Deformation.ArtinLocalAlg.residue Λ k`: the object `k`, augmented by the identity.
* `TauCeti.Deformation.ArtinLocalAlg.toResidue A`: the augmentation as a morphism `A ⟶ k`.
* `TauCeti.Deformation.ArtinLocalAlg.dualNumbers Λ k`: the dual numbers `k[ε]`, augmented by
  `ε ↦ 0`.
* `TauCeti.Deformation.ArtinLocalAlg.IsSmallExtension f`: the morphism `f` is a small extension.
* `TauCeti.Deformation.ArtinLocalAlg.pullback f g hg`: the fibre product `A' ×_A A''` of
  `f : A' ⟶ A` and a surjective `g : A'' ⟶ A`, with projections
  `TauCeti.Deformation.ArtinLocalAlg.pullbackFst` and
  `TauCeti.Deformation.ArtinLocalAlg.pullbackSnd`.
* `TauCeti.Deformation.ArtinLocalAlg.quotient A I hI`: the quotient `A ⧸ I` by a proper ideal,
  with the quotient morphism `TauCeti.Deformation.ArtinLocalAlg.toQuotient` and the factorisation
  `TauCeti.Deformation.ArtinLocalAlg.quotientLift` of a morphism whose kernel contains `I`.
* `TauCeti.Deformation.ArtinLocalAlg.pullbackLeftPullbackSndIso`: the iterated fibre product
  `(A' ×_A B) ×_B A''` along surjections `A'' ⟶ B ⟶ A` is the fibre product `A' ×_A A''`.
* `TauCeti.Deformation.ArtinLocalAlg.liftResidue φ ψ`: the morphism `B ⟶ A' ×_k A''` with
  components `φ` and `ψ`; the fibre product over `k` is a product in `C_Λ`.
* `TauCeti.Deformation.ArtinLocalAlg.dualNumbersAdd`: the addition map
  `k[ε] ×_k k[ε] → k[ε]`, `(a + bε, a + b'ε) ↦ a + (b + b')ε`, together with the scalings
  `TauCeti.Deformation.ArtinLocalAlg.dualNumbersSMul c` (`ε ↦ cε`) and the inclusion
  `TauCeti.Deformation.ArtinLocalAlg.residueToDualNumbers` of `k`. These maps make the tangent
  space of a deformation functor a `k`-vector space.
* `TauCeti.Deformation.ArtinLocalAlg.epsCoeff`: the `ε`-coefficient on the carrier of `k[ε]`;
  morphisms into `k[ε]` are determined by it (`dualNumbers_hom_ext`).

## Main results

* `TauCeti.Deformation.ArtinLocalAlg.ker_augmentation`: the kernel of the augmentation is the
  maximal ideal.
* `TauCeti.Deformation.ArtinLocalAlg.mem_principalUnitGroup_maximalIdeal_iff`: the principal
  units are the units reducing to one under the augmentation.
* `TauCeti.Deformation.ArtinLocalAlg.finite`: the objects of `C_Λ` are finite `Λ`-modules if `k` is.
* `TauCeti.Deformation.ArtinLocalAlg.isLocalHom`: morphisms of `C_Λ` are local homomorphisms.
* `TauCeti.Deformation.ArtinLocalAlg.isTerminalResidue`: `k` is a terminal object of `C_Λ`.
* `TauCeti.Deformation.ArtinLocalAlg.isSmallExtension_iff`: a morphism is a small extension
  exactly when it is surjective with kernel spanned by a nonzero element killed by the maximal
  ideal.
* `TauCeti.Deformation.ArtinLocalAlg.isSmallExtension_toResidue_dualNumbers`: the augmentation
  `k[ε] → k` is a small extension.
* `TauCeti.Deformation.ArtinLocalAlg.isFirstOrderThickening_toResidue_dualNumbers`: it is a
  first-order thickening with parameter `ε`, in the sense of `CommAlgCat.IsFirstOrderThickening`.
* `TauCeti.Deformation.ArtinLocalAlg.not_isSmallExtension_toResidue_residue`: the identity of
  `k` is not a small extension, as its kernel is zero.
* `TauCeti.Deformation.ArtinLocalAlg.isArtinianRing_pullback`: the fibre product of
  Artinian local rings along a surjection, over a common residue field, is Artinian.
* `TauCeti.Deformation.ArtinLocalAlg.isPullback`: `A' ×_A A''` is a pullback in `C_Λ`.
* `TauCeti.Deformation.ArtinLocalAlg.ker_quotientLift`: the kernel of the factorisation
  `A ⧸ I ⟶ B` of `f` is the image of the kernel of `f`.
* `TauCeti.Deformation.ArtinLocalAlg.isPullback_hom`: `A' ×_A A''` is moreover a pullback in
  `Over (CommAlgCat.of Λ k)`.

## References

* [Stacks Project, Section 90.3 (06GB)](https://stacks.math.columbia.edu/tag/06GB)
* M. Schlessinger, *Functors of Artin rings*, Trans. Amer. Math. Soc. 130 (1968), 208–222.
-/

public section

open CategoryTheory Limits IsLocalRing

universe u v

namespace TauCeti.Deformation

variable (Λ : Type u) [CommRing Λ] (k : Type v) [Field k] [Algebra Λ k]

/-- An object `A → k` of `Over (CommAlgCat.of Λ k)` is an *Artinian local augmented algebra* if
`A` is an Artinian local ring and the augmentation `A → k` is surjective. The augmentation then
identifies the residue field of `A` with `k` as a `Λ`-algebra. Stacks, Definition 90.3.1 (06GC). -/
structure IsArtinLocalAug (A : Over (CommAlgCat.of Λ k)) : Prop where
  /-- The underlying ring is Artinian. -/
  isArtinianRing : IsArtinianRing A.left
  /-- The underlying ring is local. -/
  isLocalRing : IsLocalRing A.left
  /-- The augmentation `A → k` is surjective. -/
  surjective : Function.Surjective A.hom.hom

/-- The *Artinian coefficient category* `C_Λ`: Artinian local `Λ`-algebras `A` with a surjective
`Λ`-algebra map `A → k`, and `Λ`-algebra maps compatible with these maps. Stacks,
Definition 90.3.1 (06GC). -/
abbrev ArtinLocalAlg := ObjectProperty.FullSubcategory (IsArtinLocalAug Λ k)

namespace ArtinLocalAlg

variable {Λ k}

instance (A : ArtinLocalAlg Λ k) : IsArtinianRing A.obj.left := A.property.isArtinianRing

instance (A : ArtinLocalAlg Λ k) : IsLocalRing A.obj.left := A.property.isLocalRing

/-- The augmentation `A → k` of an object `A` of `C_Λ`. -/
def augmentation (A : ArtinLocalAlg Λ k) : A.obj.left →ₐ[Λ] k :=
  A.obj.hom.hom

/-- The augmentation of an object `A` of `C_Λ` is the structure map `A → k` of `A` as an object of
`Over (CommAlgCat.of Λ k)`. -/
theorem augmentation_def (A : ArtinLocalAlg Λ k) : A.augmentation = A.obj.hom.hom :=
  (rfl)

/-- The augmentation of an object of `C_Λ` is surjective. -/
theorem augmentation_surjective (A : ArtinLocalAlg Λ k) : Function.Surjective A.augmentation :=
  A.property.surjective

/-- The kernel of the augmentation of an object of `C_Λ` is its maximal ideal. -/
theorem ker_augmentation (A : ArtinLocalAlg Λ k) :
    RingHom.ker (A.augmentation : A.obj.left →+* k) = maximalIdeal A.obj.left :=
  ker_eq_maximalIdeal _ A.augmentation_surjective

/-- The principal units of an Artinian coefficient algebra are the units reducing to one. -/
theorem mem_principalUnitGroup_maximalIdeal_iff {A : ArtinLocalAlg Λ k} {u : A.obj.leftˣ} :
    u ∈ (maximalIdeal A.obj.left).principalUnitGroup ↔
      Units.map (A.augmentation : A.obj.left →* k) u = 1 := by
  rw [← A.ker_augmentation]
  exact (SetLike.ext_iff.mp
    (Ideal.principalUnitGroup_ker (A.augmentation : A.obj.left →+* k)) u).trans MonoidHom.mem_ker

/-- An element of an object of `C_Λ` has augmentation zero exactly when it lies in the maximal
ideal. -/
@[simp]
theorem augmentation_eq_zero_iff {A : ArtinLocalAlg Λ k} {a : A.obj.left} :
    A.augmentation a = 0 ↔ a ∈ maximalIdeal A.obj.left := by
  rw [← ker_augmentation, RingHom.mem_ker, RingHom.coe_coe]

/-- An element of an object of `C_Λ` is a unit exactly when its augmentation is nonzero. -/
theorem isUnit_iff_augmentation_ne_zero {A : ArtinLocalAlg Λ k} {a : A.obj.left} :
    IsUnit a ↔ A.augmentation a ≠ 0 := by
  rw [Ne, augmentation_eq_zero_iff, notMem_maximalIdeal]

/-- Morphisms of `C_Λ` are determined by their underlying `Λ`-algebra maps. -/
@[ext]
theorem hom_ext {A B : ArtinLocalAlg Λ k} {f g : A ⟶ B}
    (h : f.hom.left.hom = g.hom.left.hom) : f = g :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (CommAlgCat.hom_ext h))

variable (Λ k) in
/-- The functor from `C_Λ` to commutative `Λ`-algebras which forgets the augmentation. -/
-- Exposed so that the algebra underlying `(forget Λ k).obj A` is `A.obj.left` by definition.
@[expose] def forget : ArtinLocalAlg Λ k ⥤ CommAlgCat.{v} Λ :=
  ObjectProperty.ι (IsArtinLocalAug Λ k) ⋙ Over.forget (CommAlgCat.of Λ k)

@[simp]
theorem forget_obj (A : ArtinLocalAlg Λ k) : (forget Λ k).obj A = A.obj.left :=
  rfl

@[simp]
theorem forget_map {A B : ArtinLocalAlg Λ k} (f : A ⟶ B) : (forget Λ k).map f = f.hom.left :=
  rfl

instance : (forget Λ k).Faithful :=
  inferInstanceAs
    (ObjectProperty.ι (IsArtinLocalAug Λ k) ⋙ Over.forget (CommAlgCat.of Λ k)).Faithful

instance : (forget Λ k).ReflectsIsomorphisms :=
  inferInstanceAs
    (ObjectProperty.ι (IsArtinLocalAug Λ k) ⋙ Over.forget (CommAlgCat.of Λ k)).ReflectsIsomorphisms

/-- If `k` is finite over `Λ`, for instance if `Λ = k`, then every object of `C_Λ` is a finite
`Λ`-module. -/
instance finite [Module.Finite Λ k] (A : ArtinLocalAlg Λ k) : Module.Finite Λ A.obj.left := by
  have : Module.Finite Λ (A.obj.left ⧸ Ring.jacobson A.obj.left) := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal, ← A.ker_augmentation]
    exact .equiv
      (Ideal.quotientKerAlgEquivOfSurjective A.augmentation_surjective).symm.toLinearEquiv
  exact IsSemiprimaryRing.finite_of_isArtinian Λ A.obj.left A.obj.left

instance finite_forget_obj [Module.Finite Λ k] (A : ArtinLocalAlg Λ k) :
    Module.Finite Λ ((forget Λ k).obj A) :=
  A.finite

/-- A morphism of Artinian coefficient algebras with a bijective underlying map is an
isomorphism. -/
theorem isIso_of_bijective {A B : ArtinLocalAlg Λ k} (f : A ⟶ B)
    (hf : Function.Bijective f.hom.left.hom) : IsIso f := by
  have : IsIso ((forget Λ k).map f) :=
    (CommAlgCat.isoMk (AlgEquiv.ofBijective f.hom.left.hom hf)).isIso_hom
  exact isIso_of_reflects_iso f (forget Λ k)

/-- An isomorphism of Artinian coefficient algebras has a bijective underlying map. -/
theorem bijective_of_isIso {A B : ArtinLocalAlg Λ k} (f : A ⟶ B) [IsIso f] :
    Function.Bijective f.hom.left.hom :=
  ConcreteCategory.bijective_of_isIso ((forget Λ k).map f)

/-- Morphisms of `C_Λ` are compatible with the augmentations. -/
@[simp]
theorem augmentation_comp {A B : ArtinLocalAlg Λ k} (f : A ⟶ B) :
    B.augmentation.comp f.hom.left.hom = A.augmentation :=
  congrArg CommAlgCat.Hom.hom f.hom.w

/-- The elementwise form of `augmentation_comp`. -/
@[simp]
theorem augmentation_hom_apply {A B : ArtinLocalAlg Λ k} (f : A ⟶ B) (a : A.obj.left) :
    B.augmentation (f.hom.left.hom a) = A.augmentation a :=
  DFunLike.congr_fun (augmentation_comp f) a

/-- Every morphism of `C_Λ` is a local homomorphism. -/
instance isLocalHom {A B : ArtinLocalAlg Λ k} (f : A ⟶ B) : IsLocalHom f.hom.left.hom where
  map_nonunit a ha := by
    rw [isUnit_iff_augmentation_ne_zero, augmentation_hom_apply] at ha
    exact isUnit_iff_augmentation_ne_zero.mpr ha

/-- The object of `C_Λ` given by an Artinian local `Λ`-algebra `A` and a surjective `Λ`-algebra
map `π : A → k`. -/
-- Exposed because the carrier of `mk' A π hπ` is `A` by definitional unfolding.
@[expose] def mk' (A : Type v) [CommRing A] [Algebra Λ A] [IsArtinianRing A] [IsLocalRing A]
    (π : A →ₐ[Λ] k) (hπ : Function.Surjective π) : ArtinLocalAlg Λ k :=
  ⟨Over.mk (CommAlgCat.ofHom π), ⟨‹_›, ‹_›, hπ⟩⟩

/-- The augmentation of `mk' A π hπ` is `π`. -/
@[simp]
theorem augmentation_mk' (A : Type v) [CommRing A] [Algebra Λ A] [IsArtinianRing A]
    [IsLocalRing A] (π : A →ₐ[Λ] k) (hπ : Function.Surjective π) :
    (mk' A π hπ).augmentation = π :=
  (rfl)

/-- The morphism of `C_Λ` given by a `Λ`-algebra map compatible with the augmentations. -/
def homMk' {A B : ArtinLocalAlg Λ k} (f : A.obj.left →ₐ[Λ] B.obj.left)
    (h : B.augmentation.comp f = A.augmentation) : A ⟶ B :=
  ObjectProperty.homMk (Over.homMk (CommAlgCat.ofHom f) (CommAlgCat.hom_ext h))

/-- The underlying algebra map of `homMk' f h` is `f`. -/
@[simp]
theorem homMk'_hom_left_hom {A B : ArtinLocalAlg Λ k} (f : A.obj.left →ₐ[Λ] B.obj.left)
    (h : B.augmentation.comp f = A.augmentation) : (homMk' f h).hom.left.hom = f :=
  (rfl)

section Residue

variable (Λ k) in
/-- The residue field `k` as an object of `C_Λ`, augmented by the identity. -/
-- Exposed because the carrier of `residue Λ k` is `k` by definitional unfolding.
@[expose] def residue : ArtinLocalAlg Λ k :=
  mk' k (AlgHom.id Λ k) Function.surjective_id

/-- The augmentation of `residue Λ k` is the identity. -/
@[simp]
theorem augmentation_residue : (residue Λ k).augmentation = AlgHom.id Λ k :=
  (rfl)

variable (k) in
/-- For `Λ = k`, the structure map of the residue field as an object of `C_Λ` is bijective. -/
theorem algebraMap_forget_residue_bijective :
    Function.Bijective (algebraMap k ((forget k k).obj (residue k k))) :=
  -- The algebra underlying the residue field is `k` over itself, by definition.
  Function.bijective_id

/-- The augmentation of an object `A` of `C_Λ`, as a morphism `A ⟶ residue Λ k`. -/
def toResidue (A : ArtinLocalAlg Λ k) : A ⟶ residue Λ k :=
  homMk' A.augmentation (AlgHom.id_comp _)

/-- The underlying algebra map of `toResidue A` is the augmentation of `A`. -/
@[simp]
theorem toResidue_hom_left_hom (A : ArtinLocalAlg Λ k) :
    (toResidue A).hom.left.hom = A.augmentation :=
  (rfl)

/-- The augmentation morphism `A ⟶ residue Λ k` is surjective. -/
theorem toResidue_surjective (A : ArtinLocalAlg Λ k) :
    Function.Surjective (toResidue A).hom.left.hom :=
  A.augmentation_surjective

/-- Every morphism to `residue Λ k` is the augmentation. -/
theorem eq_toResidue {A : ArtinLocalAlg Λ k} (f : A ⟶ residue Λ k) : f = toResidue A := by
  ext a
  exact augmentation_hom_apply f a

variable (Λ k) in
/-- The residue field `k` is a terminal object of `C_Λ`. -/
def isTerminalResidue : IsTerminal (residue Λ k) :=
  IsTerminal.ofUniqueHom toResidue fun _ f ↦ eq_toResidue f

instance : HasTerminal (ArtinLocalAlg Λ k) :=
  (isTerminalResidue Λ k).hasTerminal

end Residue

section DualNumbers

open DualNumber _root_.TrivSqZeroExt

variable (Λ k) in
/-- The dual numbers `k[ε]` as an object of `C_Λ`, augmented by `a + bε ↦ a`. -/
-- Exposed because the carrier of `dualNumbers Λ k` is `k[ε]` by definitional unfolding.
@[expose] def dualNumbers : ArtinLocalAlg Λ k :=
  mk' k[ε] (fstHom Λ k k) fun a ↦ ⟨inl a, fst_inl k a⟩

/-- The augmentation of `dualNumbers Λ k` takes `a + bε` to `a`. -/
@[simp]
theorem augmentation_dualNumbers : (dualNumbers Λ k).augmentation = fstHom Λ k k :=
  (rfl)

variable (Λ k) in
/-- The algebra map underlying the augmentation morphism of the dual numbers is `a + bε ↦ a`. -/
theorem forget_map_toResidue_dualNumbers_hom :
    ((forget Λ k).map (toResidue (dualNumbers Λ k))).hom = fstHom Λ k k :=
  -- The first step is `forget_map`, by definition. After rewriting with it, the source and target
  -- of the map are those in `toResidue_hom_left_hom` by definition only, so `rw` does not apply.
  (toResidue_hom_left_hom _).trans augmentation_dualNumbers

variable (Λ k) in
/-- The augmentation `k[ε] → k` of the dual numbers is a first-order thickening of commutative
`Λ`-algebras, with parameter `ε`. -/
theorem isFirstOrderThickening_toResidue_dualNumbers :
    CommAlgCat.IsFirstOrderThickening ((forget Λ k).map (toResidue (dualNumbers Λ k)))
      (ε : k[ε]) where
  -- The algebra underlying `dualNumbers Λ k` is `k[ε]`, and the map underlying a morphism is its
  -- image under `forget Λ k`, by definition.
  surjective := toResidue_surjective _
  map_eq_zero_iff r := (Eq.congr_left (AlgHom.congr_fun
    (forget_map_toResidue_dualNumbers_hom Λ k) r)).trans fst_eq_zero_iff_eps_dvd
  mul_self := eps_mul_eps

end DualNumbers

section SmallExtension

open DualNumber _root_.TrivSqZeroExt

/-- A morphism `f : A' ⟶ A` of `C_Λ` is a *small extension* if it is surjective and its kernel is a
nonzero principal ideal annihilated by the maximal ideal of `A'`. Stacks, Definition 90.3.2
(06GD). -/
structure IsSmallExtension {A' A : ArtinLocalAlg Λ k} (f : A' ⟶ A) : Prop where
  /-- A small extension is surjective. -/
  surjective : Function.Surjective f.hom.left.hom
  /-- The kernel of a small extension is nonzero. -/
  ker_ne_bot : RingHom.ker (f.hom.left.hom : A'.obj.left →+* A.obj.left) ≠ ⊥
  /-- The kernel of a small extension is principal. -/
  ker_isPrincipal : (RingHom.ker (f.hom.left.hom : A'.obj.left →+* A.obj.left)).IsPrincipal
  /-- The kernel of a small extension is annihilated by the maximal ideal. -/
  maximalIdeal_mul_ker :
    maximalIdeal A'.obj.left * RingHom.ker (f.hom.left.hom : A'.obj.left →+* A.obj.left) = ⊥

/-- A morphism of `C_Λ` is a small extension exactly when it is surjective and its kernel is
spanned by a nonzero element annihilated by the maximal ideal. -/
theorem isSmallExtension_iff {A' A : ArtinLocalAlg Λ k} (f : A' ⟶ A) :
    IsSmallExtension f ↔ Function.Surjective f.hom.left.hom ∧
      ∃ t : A'.obj.left, t ≠ 0 ∧
        RingHom.ker (f.hom.left.hom : A'.obj.left →+* A.obj.left) = Ideal.span {t} ∧
        ∀ x ∈ maximalIdeal A'.obj.left, x * t = 0 := by
  refine ⟨fun ⟨hsurj, hne, ⟨t, ht⟩, hmul⟩ ↦ ⟨hsurj, t, ?_, ht, fun x hx ↦ ?_⟩,
    fun ⟨hsurj, t, ht0, ht, hmul⟩ ↦ ⟨hsurj, ?_, ⟨t, ht⟩, ?_⟩⟩
  · rintro rfl
    exact hne (by simpa using ht)
  · rw [← Ideal.mem_bot, ← hmul, ht]
    exact Ideal.mul_mem_mul hx (Ideal.mem_span_singleton_self t)
  · rwa [ht, Ne, Ideal.span_singleton_eq_bot]
  · rw [ht, eq_bot_iff, Ideal.mul_le]
    intro x hx y hy
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    rw [Ideal.mem_bot, mul_left_comm, hmul x hx, mul_zero]

/-- The augmentation `k[ε] → k` of the dual numbers is a small extension: its kernel is spanned by
`ε`, and `ε` is annihilated by the maximal ideal `(ε)`. -/
theorem isSmallExtension_toResidue_dualNumbers :
    IsSmallExtension (toResidue (dualNumbers Λ k)) := by
  have hker : RingHom.ker ((dualNumbers Λ k).augmentation : (dualNumbers Λ k).obj.left →+* k) =
      Ideal.span {ε} := by
    rw [ker_augmentation]
    exact DualNumber.maximalIdeal_eq_span_singleton_eps
  have hε : (ε : k[ε]) ≠ 0 := fun h ↦ by simpa using congrArg snd h
  have hmul (c : k[ε]) : c * ε * ε = 0 := by rw [mul_assoc, eps_mul_eps, mul_zero]
  refine (isSmallExtension_iff _).mpr ⟨(dualNumbers Λ k).augmentation_surjective, ε, hε,
    by rwa [toResidue_hom_left_hom], fun x hx ↦ ?_⟩
  rw [← ker_augmentation, hker] at hx
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  exact hmul c

/-- The identity of `k` is not a small extension, as its kernel is zero. -/
theorem not_isSmallExtension_toResidue_residue :
    ¬ IsSmallExtension (toResidue (residue Λ k)) := fun h ↦
  h.ker_ne_bot ((RingHom.injective_iff_ker_eq_bot _).mp fun _ _ h ↦ h)

end SmallExtension

section Pullback

variable {A' A'' A : ArtinLocalAlg Λ k} (f : A' ⟶ A) (g : A'' ⟶ A)

/-- The underlying algebra map of an identity in `C_Λ`. -/
@[simp]
theorem id_hom_left_hom_apply {B : ArtinLocalAlg Λ k} (b : B.obj.left) :
    (𝟙 B : B ⟶ B).hom.left.hom b = b :=
  (rfl)

/-- The underlying algebra map of a composite in `C_Λ`. -/
@[simp]
theorem comp_hom_left_hom_apply {B : ArtinLocalAlg Λ k} (φ : A' ⟶ A) (ψ : A ⟶ B)
    (a : A'.obj.left) : (φ ≫ ψ).hom.left.hom a = ψ.hom.left.hom (φ.hom.left.hom a) :=
  (rfl)

/-- The kernel of a morphism of `C_Λ` is contained in the kernel of its composite with any
morphism. -/
theorem ker_le_ker_comp {B : ArtinLocalAlg Λ k} (φ : A' ⟶ A) (ψ : A ⟶ B) :
    RingHom.ker (φ.hom.left.hom : A'.obj.left →+* A.obj.left) ≤
      RingHom.ker ((φ ≫ ψ).hom.left.hom : A'.obj.left →+* B.obj.left) := fun a ha ↦ by
  simp only [RingHom.mem_ker, RingHom.coe_coe] at ha ⊢
  rw [comp_hom_left_hom_apply, ha, map_zero]

/-- The augmentation of the fibre product `AlgHom.pullback f g` of the underlying algebra maps,
through its first component. -/
def pullbackAugmentation : AlgHom.pullback f.hom.left.hom g.hom.left.hom →ₐ[Λ] k :=
  A'.augmentation.comp (AlgHom.pullbackFst _ _)

/-- The augmentation of the fibre product is that of its first component. -/
@[simp]
theorem pullbackAugmentation_apply (x : AlgHom.pullback f.hom.left.hom g.hom.left.hom) :
    pullbackAugmentation f g x = A'.augmentation x.val.1 :=
  (rfl)

/-- The two components of a point of the fibre product have the same augmentation. -/
theorem augmentation_snd_pullback (x : AlgHom.pullback f.hom.left.hom g.hom.left.hom) :
    A''.augmentation x.val.2 = A'.augmentation x.val.1 := by
  have hx : f.hom.left.hom x.val.1 = g.hom.left.hom x.val.2 :=
    AlgHom.congr_fun (AlgHom.pullback_comm_sq _ _) x
  rw [← augmentation_hom_apply g, ← hx, augmentation_hom_apply]

variable {f g}

/-- If `g` is surjective, the augmentation of the fibre product is surjective. -/
theorem pullbackAugmentation_surjective (hg : Function.Surjective g.hom.left.hom) :
    Function.Surjective (pullbackAugmentation f g) :=
  A'.augmentation_surjective.comp (AlgHom.surjective_pullbackFst_of_surjective _ _ hg)

/-- For a ring `R` mapping to an object `B` of `C_Λ` compatibly with a surjection `R → k`, the
composite `R → B → B ⧸ 𝔪_B` is surjective. -/
private theorem surjective_mk_maximalIdeal_comp {B : ArtinLocalAlg Λ k} {R : Type*} [CommRing R]
    (φ : R →+* B.obj.left) {π : R → k} (hπ : Function.Surjective π)
    (h : ∀ x, B.augmentation (φ x) = π x) :
    Function.Surjective ((Ideal.Quotient.mk (maximalIdeal B.obj.left)).comp φ) := fun y ↦ by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨x, hx⟩ := hπ (B.augmentation b)
  refine ⟨x, Ideal.Quotient.eq.mpr ?_⟩
  rw [← augmentation_eq_zero_iff, map_sub, h, hx, sub_self]

/-- If `g` is surjective, the fibre product of `f` and `g` is an Artinian ring: it maps onto the
residue fields of the Artinian local rings `A'` and `A''`, so these are Artinian modules over it,
and it is a submodule of their product. Stacks, Lemma 90.3.8 (06GH). -/
theorem isArtinianRing_pullback (hg : Function.Surjective g.hom.left.hom) :
    IsArtinianRing (AlgHom.pullback f.hom.left.hom g.hom.left.hom) := by
  set P := AlgHom.pullback f.hom.left.hom g.hom.left.hom
  have hP := pullbackAugmentation_surjective (f := f) hg
  let : Algebra P A'.obj.left := (AlgHom.pullbackFst _ _).toRingHom.toAlgebra
  let : Algebra P A''.obj.left := (AlgHom.pullbackSnd _ _).toRingHom.toAlgebra
  have : IsArtinian P A'.obj.left :=
    isArtinian_of_isNilpotent_of_surjective_algebraMap_quotient
      ((isArtinianRing_iff_isNilpotent_maximalIdeal A'.obj.left).mp inferInstance)
      (surjective_mk_maximalIdeal_comp _ hP fun _ ↦ rfl)
  have : IsArtinian P A''.obj.left :=
    isArtinian_of_isNilpotent_of_surjective_algebraMap_quotient
      ((isArtinianRing_iff_isNilpotent_maximalIdeal A''.obj.left).mp inferInstance)
      (surjective_mk_maximalIdeal_comp _ hP (augmentation_snd_pullback f g))
  let ι : P →ₗ[P] A'.obj.left × A''.obj.left :=
    { toFun := Subtype.val
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have : IsArtinian P (A'.obj.left × A''.obj.left) := isArtinian_prod
  exact isArtinian_of_injective ι Subtype.val_injective

/-- The fibre product `A' ×_A A''` in `C_Λ` of morphisms `f : A' ⟶ A` and `g : A'' ⟶ A` with `g`
surjective. Stacks, Lemma 90.3.8 (06GH). -/
-- Exposed because the carrier of `pullback f g hg` is
-- `AlgHom.pullback f.hom.left.hom g.hom.left.hom` by definitional unfolding.
@[expose] def pullback (f : A' ⟶ A) (g : A'' ⟶ A) (hg : Function.Surjective g.hom.left.hom) :
    ArtinLocalAlg Λ k :=
  have := isArtinianRing_pullback (f := f) hg
  have := AlgHom.isLocalRing_pullback f.hom.left.hom g.hom.left.hom
  mk' (AlgHom.pullback f.hom.left.hom g.hom.left.hom) (pullbackAugmentation f g)
    (pullbackAugmentation_surjective hg)

variable (f g) (hg : Function.Surjective g.hom.left.hom)

/-- The augmentation of the fibre product is that of its first component. -/
@[simp]
theorem augmentation_pullback : (pullback f g hg).augmentation = pullbackAugmentation f g :=
  (rfl)

/-- The first projection `A' ×_A A'' ⟶ A'`. -/
def pullbackFst : pullback f g hg ⟶ A' :=
  homMk' (AlgHom.pullbackFst f.hom.left.hom g.hom.left.hom) (rfl)

/-- The second projection `A' ×_A A'' ⟶ A''`. -/
def pullbackSnd : pullback f g hg ⟶ A'' :=
  homMk' (AlgHom.pullbackSnd f.hom.left.hom g.hom.left.hom)
    (AlgHom.ext (augmentation_snd_pullback f g))

/-- The first projection takes a pair to its first component. -/
@[simp]
theorem pullbackFst_hom_left_hom_apply (x : (pullback f g hg).obj.left) :
    (pullbackFst f g hg).hom.left.hom x = x.val.1 :=
  (rfl)

/-- The second projection takes a pair to its second component. -/
@[simp]
theorem pullbackSnd_hom_left_hom_apply (x : (pullback f g hg).obj.left) :
    (pullbackSnd f g hg).hom.left.hom x = x.val.2 :=
  (rfl)

/-- The first projection of `A' ×_A A''` is the first projection of the algebra pullback. -/
theorem pullbackFst_hom_left_hom :
    (pullbackFst f g hg).hom.left.hom = f.hom.left.hom.pullbackFst g.hom.left.hom :=
  (rfl)

/-- The second projection of `A' ×_A A''` is the second projection of the algebra pullback. -/
theorem pullbackSnd_hom_left_hom :
    (pullbackSnd f g hg).hom.left.hom = f.hom.left.hom.pullbackSnd g.hom.left.hom :=
  (rfl)

/-- An element of the fibre product is determined by its two projections. -/
theorem pullback_ext {x y : (pullback f g hg).obj.left}
    (h₁ : (pullbackFst f g hg).hom.left.hom x = (pullbackFst f g hg).hom.left.hom y)
    (h₂ : (pullbackSnd f g hg).hom.left.hom x = (pullbackSnd f g hg).hom.left.hom y) : x = y :=
  Subtype.ext (Prod.ext h₁ h₂)

/-- The fibre product square commutes. -/
theorem pullback_condition : pullbackFst f g hg ≫ f = pullbackSnd f g hg ≫ g := by
  ext x
  simp only [comp_hom_left_hom_apply, pullbackFst_hom_left_hom_apply,
    pullbackSnd_hom_left_hom_apply]
  exact AlgHom.congr_fun (AlgHom.pullback_comm_sq _ _) x

/-- The fibre product square of `f` and `g` is a pullback square in `Over (CommAlgCat.of Λ k)`,
not only in its full subcategory `C_Λ`: a pair of maps from any `Λ`-algebra over `k` to `A'` and
`A''` agreeing in `A` factors through `A' ×_A A''`. Stacks, Lemma 90.3.8 (06GH). -/
theorem isPullback_hom :
    IsPullback (pullbackFst f g hg).hom (pullbackSnd f g hg).hom f.hom g.hom := by
  refine .of_isLimit (PullbackCone.IsLimit.mk (congrArg (·.hom) (pullback_condition f g hg))
    (fun s ↦ Over.homMk (CommAlgCat.ofHom
      (AlgHom.pullbackLift _ _ s.fst.left.hom s.snd.left.hom (AlgHom.ext fun t ↦ ?_))) ?_)
    (fun s ↦ ?_) (fun s ↦ ?_) fun s m hfst hsnd ↦ ?_)
  · simpa using congrArg (fun φ ↦ φ.left.hom t) s.condition
  · ext t
    rw [← congrArg (fun φ ↦ φ.hom t) (Over.w s.fst)]
    exact congrArg A'.augmentation (AlgHom.pullbackFst_pullbackLift_apply ..)
  · ext t
    exact AlgHom.pullbackFst_pullbackLift_apply ..
  · ext t
    exact AlgHom.pullbackSnd_pullbackLift_apply ..
  · ext t
    have h₁ := congrArg (fun φ ↦ φ.left.hom t) hfst
    have h₂ := congrArg (fun φ ↦ φ.left.hom t) hsnd
    exact AlgHom.pullback_ext (h₁.trans (AlgHom.pullbackFst_pullbackLift_apply ..).symm)
      (h₂.trans (AlgHom.pullbackSnd_pullbackLift_apply ..).symm)

/-- The fibre product of `f` and `g` along the two projections is a pullback square in `C_Λ`.
Stacks, Lemma 90.3.8 (06GH). -/
theorem isPullback : IsPullback (pullbackFst f g hg) (pullbackSnd f g hg) f g :=
  (isPullback_hom f g hg).of_map (ObjectProperty.ι _) (pullback_condition f g hg)

section Paste

variable {B : ArtinLocalAlg Λ k} (g₁ : A'' ⟶ B) (g₂ : B ⟶ A)
  (hg₁ : Function.Surjective g₁.hom.left.hom) (hg₂ : Function.Surjective g₂.hom.left.hom)
  (hg : Function.Surjective (g₁ ≫ g₂).hom.left.hom)

/-- The fibre product `A' ×_A A''` along a composite `g₁ ≫ g₂` of surjections is the iterated
fibre product `(A' ×_A B) ×_B A''`, by pasting the fibre product squares of `g₂` and of its base
change along `g₁`. -/
noncomputable def pullbackLeftPullbackSndIso :
    pullback (pullbackSnd f g₂ hg₂) g₁ hg₁ ≅ pullback f (g₁ ≫ g₂) hg :=
  ((isPullback _ g₁ hg₁).paste_horiz (isPullback f g₂ hg₂)).isoIsPullback _ _
    (isPullback f (g₁ ≫ g₂) hg)

/-- The isomorphism `(A' ×_A B) ×_B A'' ≅ A' ×_A A''` is compatible with the projections to
`A'`. -/
@[reassoc (attr := simp)]
theorem pullbackLeftPullbackSndIso_hom_fst :
    (pullbackLeftPullbackSndIso f g₁ g₂ hg₁ hg₂ hg).hom ≫ pullbackFst f (g₁ ≫ g₂) hg =
      pullbackFst _ g₁ hg₁ ≫ pullbackFst f g₂ hg₂ :=
  IsPullback.isoIsPullback_hom_fst ..

/-- The isomorphism `(A' ×_A B) ×_B A'' ≅ A' ×_A A''` is compatible with the projections to
`A''`. -/
@[reassoc (attr := simp)]
theorem pullbackLeftPullbackSndIso_hom_snd :
    (pullbackLeftPullbackSndIso f g₁ g₂ hg₁ hg₂ hg).hom ≫ pullbackSnd f (g₁ ≫ g₂) hg =
      pullbackSnd _ g₁ hg₁ :=
  IsPullback.isoIsPullback_hom_snd ..

/-- The inverse of `(A' ×_A B) ×_B A'' ≅ A' ×_A A''` is compatible with the projections to
`A'`. -/
@[reassoc (attr := simp)]
theorem pullbackLeftPullbackSndIso_inv_fst_fst :
    (pullbackLeftPullbackSndIso f g₁ g₂ hg₁ hg₂ hg).inv ≫ pullbackFst _ g₁ hg₁ ≫
      pullbackFst f g₂ hg₂ = pullbackFst f (g₁ ≫ g₂) hg :=
  IsPullback.isoIsPullback_inv_fst ..

/-- The inverse of `(A' ×_A B) ×_B A'' ≅ A' ×_A A''` is compatible with the projections to
`A''`. -/
@[reassoc (attr := simp)]
theorem pullbackLeftPullbackSndIso_inv_snd :
    (pullbackLeftPullbackSndIso f g₁ g₂ hg₁ hg₂ hg).inv ≫ pullbackSnd _ g₁ hg₁ =
      pullbackSnd f (g₁ ≫ g₂) hg :=
  IsPullback.isoIsPullback_inv_snd ..

/-- The inverse of `(A' ×_A B) ×_B A'' ≅ A' ×_A A''` is compatible with the projections to
`B`. -/
@[reassoc (attr := simp)]
theorem pullbackLeftPullbackSndIso_inv_fst_snd :
    (pullbackLeftPullbackSndIso f g₁ g₂ hg₁ hg₂ hg).inv ≫ pullbackFst _ g₁ hg₁ ≫
      pullbackSnd f g₂ hg₂ = pullbackSnd f (g₁ ≫ g₂) hg ≫ g₁ := by
  rw [pullback_condition (pullbackSnd f g₂ hg₂) g₁ hg₁, pullbackLeftPullbackSndIso_inv_snd_assoc]

end Paste

end Pullback

section Quotient

variable (A : ArtinLocalAlg Λ k) (I : Ideal A.obj.left)

/-- The augmentation of an object of `C_Λ` vanishes on every proper ideal. -/
theorem augmentation_eq_zero_of_mem (hI : I ≠ ⊤) {a : A.obj.left} (ha : a ∈ I) :
    A.augmentation a = 0 :=
  augmentation_eq_zero_iff.mpr (le_maximalIdeal hI ha)

/-- The quotient `A ⧸ I` of an object `A` of `C_Λ` by a proper ideal `I`, augmented by the map
induced by the augmentation of `A`. -/
-- Exposed because the carrier of `quotient A I hI` is `A ⧸ I` by definitional unfolding.
@[expose] def quotient (hI : I ≠ ⊤) : ArtinLocalAlg Λ k :=
  have : Nontrivial (A.obj.left ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  have : IsLocalRing (A.obj.left ⧸ I) := .of_surjective' _ Ideal.Quotient.mk_surjective
  mk' (A.obj.left ⧸ I)
    (Ideal.Quotient.liftₐ I A.augmentation fun _ ↦ augmentation_eq_zero_of_mem A I hI)
    (Function.Surjective.of_comp (g := Ideal.Quotient.mkₐ Λ I) <| by
      rw [← AlgHom.coe_comp, Ideal.Quotient.liftₐ_comp]
      exact A.augmentation_surjective)

/-- The augmentation of `A ⧸ I` is the map induced by the augmentation of `A`. -/
@[simp]
theorem augmentation_quotient (hI : I ≠ ⊤) :
    (A.quotient I hI).augmentation =
      Ideal.Quotient.liftₐ I A.augmentation fun _ ↦ augmentation_eq_zero_of_mem A I hI :=
  (rfl)

/-- The quotient morphism `A ⟶ A ⧸ I` of `C_Λ`. -/
def toQuotient (hI : I ≠ ⊤) : A ⟶ A.quotient I hI :=
  homMk' (Ideal.Quotient.mkₐ Λ I) (Ideal.Quotient.liftₐ_comp _ _ _)

/-- The underlying algebra map of `toQuotient A I hI` is the quotient map. -/
@[simp]
theorem toQuotient_hom_left_hom (hI : I ≠ ⊤) :
    (A.toQuotient I hI).hom.left.hom = Ideal.Quotient.mkₐ Λ I :=
  (rfl)

/-- The quotient morphism `A ⟶ A ⧸ I` is surjective. -/
theorem toQuotient_surjective (hI : I ≠ ⊤) : Function.Surjective (A.toQuotient I hI).hom.left.hom :=
  Ideal.Quotient.mkₐ_surjective Λ I

/-- The kernel of the quotient morphism `A ⟶ A ⧸ I` is `I`. -/
theorem ker_toQuotient (hI : I ≠ ⊤) :
    RingHom.ker ((A.toQuotient I hI).hom.left.hom :
      A.obj.left →+* (A.quotient I hI).obj.left) = I :=
  Ideal.Quotient.mkₐ_ker Λ I

variable {A I} {hI : I ≠ ⊤}

/-- Two morphisms out of `A ⧸ I` agree if they agree after composing with the quotient
morphism. -/
theorem quotient_hom_ext {B : ArtinLocalAlg Λ k} {g g' : A.quotient I hI ⟶ B}
    (h : A.toQuotient I hI ≫ g = A.toQuotient I hI ≫ g') : g = g' := by
  ext x
  obtain ⟨a, rfl⟩ := A.toQuotient_surjective I hI x
  simpa only [comp_hom_left_hom_apply] using congrArg (fun φ ↦ φ.hom.left.hom a) h

variable (hI)

/-- A morphism `f : A ⟶ B` of `C_Λ` whose kernel contains `I` factors through `A ⧸ I`. -/
def quotientLift {B : ArtinLocalAlg Λ k} (f : A ⟶ B)
    (hf : I ≤ RingHom.ker (f.hom.left.hom : A.obj.left →+* B.obj.left)) :
    A.quotient I hI ⟶ B :=
  homMk' (Ideal.Quotient.liftₐ I f.hom.left.hom fun _ ha ↦ hf ha) <| by
    ext x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact augmentation_hom_apply f a

/-- The factorisation `quotientLift hI f hf` sends the class of `a` to `f a`. -/
@[simp]
theorem quotientLift_hom_left_hom_apply {B : ArtinLocalAlg Λ k} (f : A ⟶ B)
    (hf : I ≤ RingHom.ker (f.hom.left.hom : A.obj.left →+* B.obj.left)) (a : A.obj.left) :
    (quotientLift hI f hf).hom.left.hom (Ideal.Quotient.mk I a) = f.hom.left.hom a :=
  (rfl)

/-- The factorisation `quotientLift hI f hf` composed with the quotient morphism is `f`. -/
@[reassoc (attr := simp)]
theorem toQuotient_comp_quotientLift {B : ArtinLocalAlg Λ k} (f : A ⟶ B)
    (hf : I ≤ RingHom.ker (f.hom.left.hom : A.obj.left →+* B.obj.left)) :
    A.toQuotient I hI ≫ quotientLift hI f hf = f :=
  (rfl)

/-- The factorisation of a surjective morphism through `A ⧸ I` is surjective. -/
theorem quotientLift_surjective {B : ArtinLocalAlg Λ k} {f : A ⟶ B}
    (hf : I ≤ RingHom.ker (f.hom.left.hom : A.obj.left →+* B.obj.left))
    (hsurj : Function.Surjective f.hom.left.hom) :
    Function.Surjective (quotientLift hI f hf).hom.left.hom :=
  fun b ↦ let ⟨a, ha⟩ := hsurj b
    ⟨(A.toQuotient I hI).hom.left.hom a, by rwa [← comp_hom_left_hom_apply,
      toQuotient_comp_quotientLift]⟩

/-- The factorisation of `f` through `A ⧸ I` is injective when `I` contains the kernel of `f`. -/
theorem quotientLift_injective {B : ArtinLocalAlg Λ k} {f : A ⟶ B}
    (hf : I ≤ RingHom.ker (f.hom.left.hom : A.obj.left →+* B.obj.left))
    (h : RingHom.ker (f.hom.left.hom : A.obj.left →+* B.obj.left) ≤ I) :
    Function.Injective (quotientLift hI f hf).hom.left.hom :=
  RingHom.lift_injective_of_ker_le_ideal I (f := f.hom.left.hom.toRingHom) _ h

/-- The kernel of the factorisation of `f` through `A ⧸ I` is the image of the kernel of `f`. -/
theorem ker_quotientLift {B : ArtinLocalAlg Λ k} (f : A ⟶ B)
    (hf : I ≤ RingHom.ker (f.hom.left.hom : A.obj.left →+* B.obj.left)) :
    RingHom.ker ((quotientLift hI f hf).hom.left.hom : (A.quotient I hI).obj.left →+* B.obj.left) =
      (RingHom.ker (f.hom.left.hom : A.obj.left →+* B.obj.left)).map
        ((A.toQuotient I hI).hom.left.hom : A.obj.left →+* (A.quotient I hI).obj.left) :=
  Ideal.ker_quotient_lift _ hf

end Quotient

section LiftResidue

variable {B A' A'' : ArtinLocalAlg Λ k} (φ : B ⟶ A') (ψ : B ⟶ A'')

/-- The morphism `B ⟶ A' ×_k A''` with components `φ` and `ψ`. As `k` is terminal, any two
morphisms out of `B` agree over `k`, so `A' ×_k A''` is a product of `A'` and `A''` in `C_Λ`. -/
noncomputable def liftResidue :
    B ⟶ pullback (toResidue A') (toResidue A'') (toResidue_surjective A'') :=
  (isPullback _ _ _).lift φ ψ ((isTerminalResidue Λ k).hom_ext _ _)

/-- The first projection recovers the first component of `liftResidue φ ψ`. -/
@[reassoc (attr := simp)]
theorem liftResidue_pullbackFst : liftResidue φ ψ ≫ pullbackFst _ _ _ = φ :=
  IsPullback.lift_fst _ _ _ _

/-- The second projection recovers the second component of `liftResidue φ ψ`. -/
@[reassoc (attr := simp)]
theorem liftResidue_pullbackSnd : liftResidue φ ψ ≫ pullbackSnd _ _ _ = ψ :=
  IsPullback.lift_snd _ _ _ _

/-- The first component of `liftResidue φ ψ b` is `φ b`. -/
@[simp]
theorem liftResidue_hom_left_hom_apply_fst (b : B.obj.left) :
    ((liftResidue φ ψ).hom.left.hom b).val.1 = φ.hom.left.hom b := by
  rw [← pullbackFst_hom_left_hom_apply, ← comp_hom_left_hom_apply, liftResidue_pullbackFst]

/-- The second component of `liftResidue φ ψ b` is `ψ b`. -/
@[simp]
theorem liftResidue_hom_left_hom_apply_snd (b : B.obj.left) :
    ((liftResidue φ ψ).hom.left.hom b).val.2 = ψ.hom.left.hom b := by
  rw [← pullbackSnd_hom_left_hom_apply, ← comp_hom_left_hom_apply, liftResidue_pullbackSnd]

end LiftResidue

section DualNumbersPullback

open DualNumber _root_.TrivSqZeroExt

/-- A morphism `B ⟶ k[ε]` of `C_Λ` takes `b` to a dual number with first component the
augmentation of `b`. -/
@[simp]
theorem fst_dualNumbers_hom_apply {B : ArtinLocalAlg Λ k} (ψ : B ⟶ dualNumbers Λ k)
    (b : B.obj.left) : fst (ψ.hom.left.hom b : k[ε]) = B.augmentation b :=
  augmentation_hom_apply ψ b

/-- The `ε`-coefficient `a + bε ↦ b` on the carrier of `dualNumbers Λ k`. That carrier is `k[ε]`
only after unfolding `dualNumbers`, so this names the coefficient on it directly, which lets
`simp` compute the `ε`-coefficients of values of morphisms into `k[ε]`. -/
def epsCoeff (x : (dualNumbers Λ k).obj.left) : k :=
  snd (x : k[ε])

/-- The `ε`-coefficient of a dual number is its second component. -/
theorem epsCoeff_def (x : (dualNumbers Λ k).obj.left) : epsCoeff x = snd (x : k[ε]) :=
  (rfl)

/-- An element of `k[ε]` is determined by its augmentation and its `ε`-coefficient. -/
theorem dualNumbers_ext {x y : (dualNumbers Λ k).obj.left}
    (h₁ : (dualNumbers Λ k).augmentation x = (dualNumbers Λ k).augmentation y)
    (h₂ : epsCoeff x = epsCoeff y) : x = y :=
  TrivSqZeroExt.ext h₁ h₂

/-- The `ε`-coefficient of `0` is `0`. -/
@[simp]
theorem epsCoeff_zero : epsCoeff (0 : (dualNumbers Λ k).obj.left) = 0 :=
  snd_zero

/-- The `ε`-coefficient of `1` is `0`. -/
@[simp]
theorem epsCoeff_one : epsCoeff (1 : (dualNumbers Λ k).obj.left) = 0 :=
  snd_one

/-- The `ε`-coefficient of a sum is the sum of the `ε`-coefficients. -/
@[simp]
theorem epsCoeff_add (x y : (dualNumbers Λ k).obj.left) :
    epsCoeff (x + y) = epsCoeff x + epsCoeff y :=
  snd_add (x : k[ε]) y

/-- The `ε`-coefficient of a finite sum is the sum of the `ε`-coefficients. -/
@[simp]
theorem epsCoeff_sum {ι : Type*} (s : Finset ι) (x : ι → (dualNumbers Λ k).obj.left) :
    epsCoeff (∑ i ∈ s, x i) = ∑ i ∈ s, epsCoeff (x i) :=
  snd_sum (M := k) s x

/-- The `ε`-coefficient of a product: `(a + bε)(a' + b'ε) = aa' + (ab' + ba')ε`, where `a` and
`a'` are the augmentations. -/
@[simp]
theorem epsCoeff_mul (x y : (dualNumbers Λ k).obj.left) :
    epsCoeff (x * y) = (dualNumbers Λ k).augmentation x * epsCoeff y +
      epsCoeff x * (dualNumbers Λ k).augmentation y :=
  DualNumber.snd_mul (x : k[ε]) y

/-- Morphisms `B ⟶ k[ε]` of `C_Λ` are determined by the `ε`-coefficients of their values. -/
theorem dualNumbers_hom_ext {B : ArtinLocalAlg Λ k} {ψ₁ ψ₂ : B ⟶ dualNumbers Λ k}
    (h : ∀ b, epsCoeff (ψ₁.hom.left.hom b) = epsCoeff (ψ₂.hom.left.hom b)) : ψ₁ = ψ₂ := by
  ext b
  exact TrivSqZeroExt.ext (by rw [fst_dualNumbers_hom_apply, fst_dualNumbers_hom_apply]) (h b)

variable (Λ k)

/-- The inclusion `k → k[ε]` of the constants, as a morphism of `C_Λ`. -/
def residueToDualNumbers : residue Λ k ⟶ dualNumbers Λ k :=
  homMk' (inlAlgHom Λ k k) (AlgHom.ext fun a ↦ fst_inl k a)

/-- The inclusion `k → k[ε]` takes `a` to the constant `a`. -/
theorem residueToDualNumbers_hom_left_hom_apply (a : k) :
    (residueToDualNumbers Λ k).hom.left.hom a = (inl a : k[ε]) :=
  (rfl)

/-- The constants are a section of the augmentation of the dual numbers. -/
@[reassoc (attr := simp)]
theorem residueToDualNumbers_comp_toResidue :
    residueToDualNumbers Λ k ≫ toResidue (dualNumbers Λ k) = 𝟙 (residue Λ k) :=
  (eq_toResidue _).trans (eq_toResidue _).symm

/-- The inclusion `k → k[ε]` takes values with `ε`-coefficient zero. -/
@[simp]
theorem epsCoeff_residueToDualNumbers_hom_left_hom_apply (a : (residue Λ k).obj.left) :
    epsCoeff ((residueToDualNumbers Λ k).hom.left.hom a) = 0 :=
  snd_inl k a

/-- A morphism `B ⟶ k[ε]` factoring through `k` takes values with `ε`-coefficient zero. Not a
`simp` lemma: `simp` first splits the composite with `ObjectProperty.FullSubcategory.comp_hom`. -/
theorem epsCoeff_comp_residueToDualNumbers_hom_left_hom_apply {B : ArtinLocalAlg Λ k}
    (ψ : B ⟶ residue Λ k) (b : B.obj.left) :
    epsCoeff ((ψ ≫ residueToDualNumbers Λ k).hom.left.hom b) = 0 :=
  epsCoeff_residueToDualNumbers_hom_left_hom_apply Λ k _

/-- The scaling `a + bε ↦ a + cbε` of the dual numbers by `c ∈ k`, as a morphism of `C_Λ`. -/
def dualNumbersSMul (c : k) : dualNumbers Λ k ⟶ dualNumbers Λ k :=
  homMk' ((TrivSqZeroExt.map (c • LinearMap.id : k →ₗ[k] k)).restrictScalars Λ)
    (AlgHom.ext fun x ↦ fst_map _ x)

/-- The scaling by `c` multiplies the `ε`-coefficient by `c`. -/
@[simp]
theorem epsCoeff_dualNumbersSMul_hom_left_hom_apply (c : k) (x : (dualNumbers Λ k).obj.left) :
    epsCoeff ((dualNumbersSMul Λ k c).hom.left.hom x) = c * epsCoeff x :=
  snd_map _ x

/-- The fibre product `k[ε] ×_k k[ε]`. -/
abbrev dualNumbersPullback : ArtinLocalAlg Λ k :=
  pullback (toResidue (dualNumbers Λ k)) (toResidue (dualNumbers Λ k)) (toResidue_surjective _)

/-- The addition map `k[ε] ×_k k[ε] → k[ε]` on the underlying algebras. -/
private def dualNumbersAddAlgHom :
    AlgHom.pullback (fstHom Λ k k) (fstHom Λ k k) →ₐ[Λ] k[ε] where
  toFun p := inl (fst p.val.1) + inr (snd p.val.1 + snd p.val.2)
  map_one' := TrivSqZeroExt.ext (by simp) (by simp)
  map_mul' p q := by
    have hp : fst p.val.1 = fst p.val.2 := AlgHom.congr_fun (AlgHom.pullback_comm_sq _ _) p
    have hq : fst q.val.1 = fst q.val.2 := AlgHom.congr_fun (AlgHom.pullback_comm_sq _ _) q
    refine TrivSqZeroExt.ext (by simp) ?_
    simp only [Subalgebra.coe_mul, Prod.fst_mul, Prod.snd_mul, DualNumber.snd_mul, fst_add,
      fst_inl, fst_inr, snd_add, snd_inl, snd_inr, add_zero, zero_add, ← hp, ← hq]
    ring
  map_zero' := TrivSqZeroExt.ext (by simp) (by simp)
  map_add' p q := TrivSqZeroExt.ext (by simp) (by simp [add_add_add_comm])
  commutes' r := TrivSqZeroExt.ext (by simp [algebraMap_eq_inl']) (by simp [algebraMap_eq_inl'])

/-- The addition map `k[ε] ×_k k[ε] → k[ε]`, `(a + bε, a + b'ε) ↦ a + (b + b')ε`. It induces the
addition on the tangent space of a deformation functor. -/
def dualNumbersAdd : dualNumbersPullback Λ k ⟶ dualNumbers Λ k :=
  -- Both sides reduce to the first component of the first factor, `fst p.1 + 0` and `fst p.1`.
  homMk' (dualNumbersAddAlgHom Λ k) (AlgHom.ext fun p ↦ add_zero (fst p.val.1))

variable {Λ k}

/-- The addition map adds the `ε`-coefficients. -/
@[simp]
theorem epsCoeff_dualNumbersAdd_hom_left_hom_apply (p : (dualNumbersPullback Λ k).obj.left) :
    epsCoeff ((dualNumbersAdd Λ k).hom.left.hom p) = epsCoeff p.val.1 + epsCoeff p.val.2 :=
  -- The left side unfolds to `0 + (snd p.1 + snd p.2)`.
  zero_add _

end DualNumbersPullback

end ArtinLocalAlg

end TauCeti.Deformation
