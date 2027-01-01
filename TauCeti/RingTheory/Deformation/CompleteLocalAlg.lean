/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Subfunctor.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.RingTheory.AdicCompletion.RingHom
public import TauCeti.RingTheory.Deformation.ArtinLocalAlg
public import TauCeti.RingTheory.Length
public import TauCeti.RingTheory.LocalRing.Quotient
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.AdicCompletion.Noetherian
import TauCeti.RingTheory.AdicCompletion.AlgHom

/-!
# The complete local coefficient category

Fix a commutative ring `Λ` and a field `k` with a `Λ`-algebra structure. The category `\hat{C}_Λ`
has as objects the complete Noetherian local `Λ`-algebras `A` together with a surjective
`Λ`-algebra map `A → k`, and as morphisms the `Λ`-algebra maps compatible with these maps to `k`
(Stacks, Definition 90.4.1 (06GW)). As for the Artinian coefficient category `C_Λ` of
`TauCeti.RingTheory.Deformation.ArtinLocalAlg`, the kernel of the augmentation is the maximal ideal,
so the augmentation identifies the residue field with `k`, and every morphism is local. We realise
`\hat{C}_Λ` as a full subcategory of `Over (CommAlgCat.of Λ k)`, the ambient category of `C_Λ`.

An Artinian local ring is Noetherian, and complete since its maximal ideal is nilpotent, so `C_Λ`
is a full subcategory of `\hat{C}_Λ` (`TauCeti.Deformation.ArtinLocalAlg.toCompleteLocalAlg`).
Conversely, every object `A` of `\hat{C}_Λ` is assembled from objects of `C_Λ`: its truncations
`A ⧸ 𝔪_A ^ (n + 1)` are Artinian local with the induced augmentation, so they are objects of `C_Λ`,
indexed so that level `0` is the residue field `k`. Completeness of `A` says exactly that `A` is
the limit in `\hat{C}_Λ` of its truncations: a morphism `B ⟶ A` is the same as a compatible family
of morphisms from `B` to all truncations of `A`. On the other side, a morphism from `A` to an
object of `C_Λ` kills a power of `𝔪_A`, as the maximal ideal of the target is nilpotent, and so
factors through a truncation of `A`. These are the two facts used to evaluate a functor on `C_Λ`
at an object of `\hat{C}_Λ` through its truncations (Stacks, Section 90.7).

## Main definitions

* `TauCeti.Deformation.IsCompleteLocalAug Λ k`: the property of an object of
  `Over (CommAlgCat.of Λ k)` of being a complete Noetherian local algebra with surjective
  augmentation.
* `TauCeti.Deformation.CompleteLocalAlg Λ k`: the complete local coefficient category `\hat{C}_Λ`.
* `TauCeti.Deformation.ArtinLocalAlg.toCompleteLocalAlg`: the fully faithful inclusion of `C_Λ` in
  `\hat{C}_Λ`.
* `TauCeti.Deformation.CompleteLocalAlg.truncation A n`: the object `A ⧸ 𝔪_A ^ (n + 1)` of `C_Λ`,
  with the quotient morphism `TauCeti.Deformation.CompleteLocalAlg.toTruncation` and the
  transition morphisms `TauCeti.Deformation.CompleteLocalAlg.truncationMap`.
* `TauCeti.Deformation.CompleteLocalAlg.truncationHom f h`: the morphism
  `A ⧸ 𝔪_A ^ (m + 1) ⟶ B ⧸ 𝔪_B ^ (m' + 1)` induced by a morphism `f : A ⟶ B`, for `m' ≤ m`,
  compatible with composition and with the transition morphisms.
* `TauCeti.Deformation.CompleteLocalAlg.truncationDiagram A`: the tower of truncations of `A`,
  and `TauCeti.Deformation.CompleteLocalAlg.truncationCone A`: the cone over it with vertex `A`.
* `TauCeti.Deformation.CompleteLocalAlg.homEquivTruncations` identifies morphisms `R ⟶ A` with
  compatible families of values on the truncations of `A` for an Artinian functor classified by `R`.
* `TauCeti.Deformation.CompleteLocalAlg.subfunctorTruncationEquiv` restricts such an equivalence
  to a condition detected on each truncation.
* `TauCeti.Deformation.CompleteLocalAlg.corepresentableByOfArtinian` extends an Artinian
  classification to a functor on complete algebras determined naturally by its truncations.
* `TauCeti.Deformation.CompleteLocalAlg.subfunctorCorepresentableByOfArtinian` gives this
  extension for a subfunctor whose membership is detected on truncations.

## Main results

* `TauCeti.Deformation.CompleteLocalAlg.ker_augmentation`: the kernel of the augmentation is the
  maximal ideal, and `TauCeti.Deformation.CompleteLocalAlg.isLocalHom`: morphisms of `\hat{C}_Λ` are
  local homomorphisms.
* `TauCeti.Deformation.CompleteLocalAlg.isLimitTruncationCone`: every object of `\hat{C}_Λ` is the
  limit of its truncations.
* `TauCeti.Deformation.CompleteLocalAlg.exists_forall_toTruncation_eq`: every compatible family of
  elements of the truncations of `A` comes from an element of `A`, which is unique by
  `TauCeti.Deformation.CompleteLocalAlg.eq_of_forall_toTruncation_eq`.
  For matrices, `TauCeti.Deformation.CompleteLocalAlg.exists_map_mk_eq` gives existence and
  `TauCeti.Deformation.CompleteLocalAlg.matrix_eq_of_forall_map_mk_eq` gives uniqueness.
* `TauCeti.Deformation.CompleteLocalAlg.exists_toTruncation_comp_eq`: a morphism from an object
  of `\hat{C}_Λ` to an object of `C_Λ` factors through a truncation.

## References

* [Stacks Project, Definition 90.4.1 (06GW)](https://stacks.math.columbia.edu/tag/06GW)
* M. Schlessinger, *Functors of Artin rings*, Trans. Amer. Math. Soc. 130 (1968), 208–222.
-/

public section

open CategoryTheory Limits IsLocalRing

universe u v w x

namespace TauCeti.Deformation

variable (Λ : Type u) [CommRing Λ] (k : Type v) [Field k] [Algebra Λ k]

/-- An object `A → k` of `Over (CommAlgCat.of Λ k)` is a *complete local augmented algebra* if
`A` is a Noetherian local ring, complete and separated for its maximal-ideal-adic topology, and
the augmentation `A → k` is surjective. The augmentation then identifies the residue field of `A`
with `k` as a `Λ`-algebra. Stacks, Definition 90.4.1 (06GW). -/
structure IsCompleteLocalAug (A : Over (CommAlgCat.of Λ k)) : Prop where
  /-- The underlying ring is Noetherian. -/
  isNoetherianRing : IsNoetherianRing A.left
  /-- The underlying ring is local. -/
  isLocalRing : IsLocalRing A.left
  /-- The underlying ring is complete and separated for the adic topology of its maximal ideal. -/
  isAdicComplete : IsAdicComplete (maximalIdeal A.left) A.left
  /-- The augmentation `A → k` is surjective. -/
  surjective : Function.Surjective A.hom.hom

/-- The *complete local coefficient category* `\hat{C}_Λ`: complete Noetherian local `Λ`-algebras
`A` with a surjective `Λ`-algebra map `A → k`, and `Λ`-algebra maps compatible with these maps.
Stacks, Definition 90.4.1 (06GW). -/
abbrev CompleteLocalAlg := ObjectProperty.FullSubcategory (IsCompleteLocalAug Λ k)

namespace CompleteLocalAlg

variable {Λ k}

instance (A : CompleteLocalAlg Λ k) : IsNoetherianRing A.obj.left := A.property.isNoetherianRing

instance (A : CompleteLocalAlg Λ k) : IsLocalRing A.obj.left := A.property.isLocalRing

instance (A : CompleteLocalAlg Λ k) : IsAdicComplete (maximalIdeal A.obj.left) A.obj.left :=
  A.property.isAdicComplete

/-- The augmentation `A → k` of an object `A` of `\hat{C}_Λ`. -/
def augmentation (A : CompleteLocalAlg Λ k) : A.obj.left →ₐ[Λ] k :=
  A.obj.hom.hom

/-- The augmentation of an object of `\hat{C}_Λ` is the structure map of its underlying object of
`Over (CommAlgCat.of Λ k)`. -/
theorem augmentation_def (A : CompleteLocalAlg Λ k) : A.augmentation = A.obj.hom.hom :=
  (rfl)

/-- The augmentation of an object of `\hat{C}_Λ` is surjective. -/
theorem augmentation_surjective (A : CompleteLocalAlg Λ k) :
    Function.Surjective A.augmentation :=
  A.property.surjective

/-- The kernel of the augmentation of an object of `\hat{C}_Λ` is its maximal ideal. -/
theorem ker_augmentation (A : CompleteLocalAlg Λ k) :
    RingHom.ker (A.augmentation : A.obj.left →+* k) = maximalIdeal A.obj.left :=
  ker_eq_maximalIdeal _ A.augmentation_surjective

/-- An element of an object of `\hat{C}_Λ` has augmentation zero exactly when it lies in the maximal
ideal. -/
@[simp]
theorem augmentation_eq_zero_iff {A : CompleteLocalAlg Λ k} {a : A.obj.left} :
    A.augmentation a = 0 ↔ a ∈ maximalIdeal A.obj.left := by
  rw [← ker_augmentation, RingHom.mem_ker, RingHom.coe_coe]

/-- An element of an object of `\hat{C}_Λ` is a unit exactly when its augmentation is nonzero. -/
theorem isUnit_iff_augmentation_ne_zero {A : CompleteLocalAlg Λ k} {a : A.obj.left} :
    IsUnit a ↔ A.augmentation a ≠ 0 := by
  rw [Ne, augmentation_eq_zero_iff, notMem_maximalIdeal]

/-- Morphisms of `\hat{C}_Λ` are determined by their underlying `Λ`-algebra maps. -/
@[ext]
theorem hom_ext {A B : CompleteLocalAlg Λ k} {f g : A ⟶ B}
    (h : f.hom.left.hom = g.hom.left.hom) : f = g :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (CommAlgCat.hom_ext h))

/-- Morphisms of `\hat{C}_Λ` are compatible with the augmentations. -/
@[simp]
theorem augmentation_comp {A B : CompleteLocalAlg Λ k} (f : A ⟶ B) :
    B.augmentation.comp f.hom.left.hom = A.augmentation :=
  congrArg CommAlgCat.Hom.hom f.hom.w

/-- The elementwise form of `augmentation_comp`. -/
@[simp]
theorem augmentation_hom_apply {A B : CompleteLocalAlg Λ k} (f : A ⟶ B) (a : A.obj.left) :
    B.augmentation (f.hom.left.hom a) = A.augmentation a :=
  DFunLike.congr_fun (augmentation_comp f) a

/-- A map `R → A` of augmented algebras into an object `A` of `\hat{C}_Λ` is compatible with the
augmentations. -/
theorem augmentation_comp_left_hom {R : Over (CommAlgCat.of Λ k)} {A : CompleteLocalAlg Λ k}
    (f : R ⟶ A.obj) : A.augmentation.comp f.left.hom = R.hom.hom :=
  congrArg CommAlgCat.Hom.hom (Over.w f)

/-- The elementwise form of `augmentation_comp_left_hom`. -/
theorem augmentation_left_hom_apply {R : Over (CommAlgCat.of Λ k)} {A : CompleteLocalAlg Λ k}
    (f : R ⟶ A.obj) (x : R.left) : A.augmentation (f.left.hom x) = R.hom.hom x :=
  DFunLike.congr_fun (augmentation_comp_left_hom f) x

/-- Every morphism of `\hat{C}_Λ` is a local homomorphism. -/
instance isLocalHom {A B : CompleteLocalAlg Λ k} (f : A ⟶ B) : IsLocalHom f.hom.left.hom where
  map_nonunit a ha := by
    rw [isUnit_iff_augmentation_ne_zero, augmentation_hom_apply] at ha
    exact isUnit_iff_augmentation_ne_zero.mpr ha

/-- The object of `\hat{C}_Λ` given by a complete Noetherian local `Λ`-algebra `A` and a surjective
`Λ`-algebra map `π : A → k`. -/
-- Exposed because the carrier of `mk' A π hπ` is `A` by definitional unfolding.
@[expose] def mk' (A : Type v) [CommRing A] [Algebra Λ A] [IsNoetherianRing A] [IsLocalRing A]
    [IsAdicComplete (maximalIdeal A) A] (π : A →ₐ[Λ] k) (hπ : Function.Surjective π) :
    CompleteLocalAlg Λ k :=
  ⟨Over.mk (CommAlgCat.ofHom π), ⟨‹_›, ‹_›, ‹_›, hπ⟩⟩

/-- The augmentation of `mk' A π hπ` is `π`. -/
@[simp]
theorem augmentation_mk' (A : Type v) [CommRing A] [Algebra Λ A] [IsNoetherianRing A]
    [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A] (π : A →ₐ[Λ] k)
    (hπ : Function.Surjective π) : (mk' A π hπ).augmentation = π :=
  (rfl)

/-- The underlying algebra map of a composite in `\hat{C}_Λ`. -/
@[simp]
theorem comp_hom_left_hom_apply {A B C : CompleteLocalAlg Λ k} (f : A ⟶ B) (g : B ⟶ C)
    (a : A.obj.left) : (f ≫ g).hom.left.hom a = g.hom.left.hom (f.hom.left.hom a) :=
  (rfl)

/-- The morphism of `\hat{C}_Λ` given by a `Λ`-algebra map compatible with the augmentations. -/
def homMk' {A B : CompleteLocalAlg Λ k} (f : A.obj.left →ₐ[Λ] B.obj.left)
    (h : B.augmentation.comp f = A.augmentation) : A ⟶ B :=
  ObjectProperty.homMk (Over.homMk (CommAlgCat.ofHom f) (CommAlgCat.hom_ext h))

/-- The underlying algebra map of `homMk' f h` is `f`. -/
@[simp]
theorem homMk'_hom_left_hom {A B : CompleteLocalAlg Λ k} (f : A.obj.left →ₐ[Λ] B.obj.left)
    (h : B.augmentation.comp f = A.augmentation) : (homMk' f h).hom.left.hom = f :=
  (rfl)

end CompleteLocalAlg

section Artinian

variable {Λ k}

/-- An Artinian local augmented algebra is a complete local augmented algebra: an Artinian ring is
Noetherian, and it is complete for its maximal ideal, which is nilpotent (a Mathlib instance). -/
theorem IsArtinLocalAug.isCompleteLocalAug {A : Over (CommAlgCat.of Λ k)}
    (hA : IsArtinLocalAug Λ k A) : IsCompleteLocalAug Λ k A :=
  have := hA.isArtinianRing
  have := hA.isLocalRing
  ⟨inferInstance, inferInstance, inferInstance, hA.surjective⟩

variable (Λ k) in
/-- The Artinian coefficient category `C_Λ` is contained in `\hat{C}_Λ`. -/
theorem isArtinLocalAug_le_isCompleteLocalAug : IsArtinLocalAug Λ k ≤ IsCompleteLocalAug Λ k :=
  fun _ hA ↦ hA.isCompleteLocalAug

variable (Λ k) in
/-- The inclusion of the Artinian coefficient category `C_Λ` in `\hat{C}_Λ`. -/
-- Exposed because an object of `C_Λ` and its image in `\hat{C}_Λ` have the same underlying object
-- of `Over (CommAlgCat.of Λ k)` by definitional unfolding.
@[expose] def ArtinLocalAlg.toCompleteLocalAlg : ArtinLocalAlg Λ k ⥤ CompleteLocalAlg Λ k :=
  ObjectProperty.ιOfLE (isArtinLocalAug_le_isCompleteLocalAug Λ k)

variable (Λ k) in
/-- The inclusion of `C_Λ` in `\hat{C}_Λ` is fully faithful, as both are full subcategories of
`Over (CommAlgCat.of Λ k)`. -/
def ArtinLocalAlg.fullyFaithfulToCompleteLocalAlg : (toCompleteLocalAlg Λ k).FullyFaithful :=
  ObjectProperty.fullyFaithfulιOfLE _

instance : (ArtinLocalAlg.toCompleteLocalAlg Λ k).Full :=
  (ArtinLocalAlg.fullyFaithfulToCompleteLocalAlg Λ k).full

instance : (ArtinLocalAlg.toCompleteLocalAlg Λ k).Faithful :=
  (ArtinLocalAlg.fullyFaithfulToCompleteLocalAlg Λ k).faithful

/-- The augmentation of an object of `C_Λ`, regarded as an object of `\hat{C}_Λ`, is its
augmentation in `C_Λ`. -/
@[simp]
theorem ArtinLocalAlg.augmentation_toCompleteLocalAlg_obj (A : ArtinLocalAlg Λ k) :
    ((toCompleteLocalAlg Λ k).obj A).augmentation = A.augmentation := by
  rw [CompleteLocalAlg.augmentation_def, ArtinLocalAlg.augmentation_def]
  -- `ObjectProperty.ιOfLE_obj_obj` turns the left side into `A.obj.hom.hom` as well, but the
  -- two sides still differ in the carrier `((toCompleteLocalAlg Λ k).obj A).obj.left`, which is
  -- `A.obj.left` only by unfolding `toCompleteLocalAlg`; `rfl` checks exactly that unfolding.
  rfl

/-- The inclusion into complete local algebras preserves the underlying morphism
in the over category. -/
theorem ArtinLocalAlg.toCompleteLocalAlg_map_hom {A B : ArtinLocalAlg Λ k} (f : A ⟶ B) :
    ((toCompleteLocalAlg Λ k).map f).hom = f.hom :=
  -- The inclusion wraps the same underlying morphism with `ObjectProperty.homMk`.
  (rfl)

/-- The underlying algebra map of a morphism of `C_Λ`, regarded as a morphism of `\hat{C}_Λ`, is
unchanged. -/
@[simp]
theorem ArtinLocalAlg.toCompleteLocalAlg_map_hom_left_hom {A B : ArtinLocalAlg Λ k}
    (f : A ⟶ B) : ((toCompleteLocalAlg Λ k).map f).hom.left.hom = f.hom.left.hom :=
  (rfl)

end Artinian

namespace CompleteLocalAlg

open ArtinLocalAlg

variable {Λ k} (A : CompleteLocalAlg Λ k)

section Truncation

/-- The augmentation of `A` kills every power `𝔪_A ^ (n + 1)` of its maximal ideal. -/
theorem augmentation_eq_zero_of_mem_maximalIdeal_pow (n : ℕ) {a : A.obj.left}
    (ha : a ∈ maximalIdeal A.obj.left ^ (n + 1)) : A.augmentation a = 0 :=
  augmentation_eq_zero_iff.mpr (Ideal.pow_le_self n.succ_ne_zero ha)

/-- The truncation `A ⧸ 𝔪_A ^ (n + 1)` of an object `A` of `\hat{C}_Λ`, an object of `C_Λ` with the
augmentation induced by that of `A`. Level `0` is the residue field `k`. -/
-- Exposed because the carrier of `truncation A n` is `A ⧸ 𝔪_A ^ (n + 1)` by definitional
-- unfolding.
@[expose] noncomputable def truncation (n : ℕ) : ArtinLocalAlg Λ k :=
  ArtinLocalAlg.mk' (A.obj.left ⧸ maximalIdeal A.obj.left ^ (n + 1))
    (Ideal.Quotient.liftₐ _ A.augmentation fun _ ↦ A.augmentation_eq_zero_of_mem_maximalIdeal_pow n)
    fun c ↦ by
      obtain ⟨a, rfl⟩ := A.augmentation_surjective c
      exact ⟨Ideal.Quotient.mk _ a, rfl⟩

/-- The augmentation of the truncation `A ⧸ 𝔪_A ^ (n + 1)` takes the class of `a` to the
augmentation of `a`. -/
@[simp]
theorem augmentation_truncation_mk (n : ℕ) (a : A.obj.left) :
    (A.truncation n).augmentation (Ideal.Quotient.mk (maximalIdeal A.obj.left ^ (n + 1)) a) =
      A.augmentation a := by
  -- The augmentation of `truncation A n` is by construction the map induced by that of `A`.
  rw [ArtinLocalAlg.augmentation_def]
  rfl

/-- The quotient morphism `A ⟶ A ⧸ 𝔪_A ^ (n + 1)` of `\hat{C}_Λ`. -/
noncomputable def toTruncation (n : ℕ) : A ⟶ (toCompleteLocalAlg Λ k).obj (A.truncation n) :=
  homMk' (Ideal.Quotient.mkₐ Λ (maximalIdeal A.obj.left ^ (n + 1))) <| by
    ext a
    rw [augmentation_toCompleteLocalAlg_obj]
    exact A.augmentation_truncation_mk n a

/-- The quotient morphism `A ⟶ A ⧸ 𝔪_A ^ (n + 1)` takes `a` to its class. -/
@[simp]
theorem toTruncation_hom_left_hom_apply (n : ℕ) (a : A.obj.left) :
    (A.toTruncation n).hom.left.hom a = Ideal.Quotient.mk (maximalIdeal A.obj.left ^ (n + 1)) a :=
  DFunLike.congr_fun (homMk'_hom_left_hom _ _) a

/-- The quotient morphism `A ⟶ A ⧸ 𝔪_A ^ (n + 1)` is surjective. -/
theorem toTruncation_surjective (n : ℕ) :
    Function.Surjective (A.toTruncation n).hom.left.hom := fun x ↦ by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨a, A.toTruncation_hom_left_hom_apply n a⟩

/-- Maps from a truncation to an Artinian coefficient algebra agree if they agree after
precomposition with the quotient morphism. -/
theorem toTruncation_cancel {B : ArtinLocalAlg Λ k} {n : ℕ} {f g : A.truncation n ⟶ B}
    (h : A.toTruncation n ≫ (toCompleteLocalAlg Λ k).map f =
      A.toTruncation n ≫ (toCompleteLocalAlg Λ k).map g) : f = g := by
  apply ArtinLocalAlg.hom_ext
  apply (AlgHom.cancel_right (A.toTruncation_surjective n)).mp
  have h' := congrArg (fun φ ↦ φ.hom.left.hom) h
  simp only [ObjectProperty.FullSubcategory.comp_hom, Over.comp_left, CommAlgCat.hom_comp,
    toCompleteLocalAlg_map_hom_left_hom] at h'
  -- The inclusion into complete local algebras preserves the carrier of the target.
  exact h'

variable {A} in
/-- An element of an object of `\hat{C}_Λ` is determined by its images in all truncations. -/
theorem eq_of_forall_toTruncation_eq {a b : A.obj.left}
    (h : ∀ n, (A.toTruncation n).hom.left.hom a = (A.toTruncation n).hom.left.hom b) : a = b := by
  refine (IsHausdorff.eq_iff_smodEq (I := maximalIdeal A.obj.left)).mpr fun n ↦ ?_
  rcases n with - | n
  · simp [SModEq, Ideal.Quotient.eq]
  · simp only [toTruncation_hom_left_hom_apply] at h
    simpa [SModEq.sub_mem] using Ideal.Quotient.eq.mp (h n)

/-- The quotient map `A → A ⧸ 𝔪_A ^ (n + 1)` as a map of `Λ`-algebras to the ring underlying the
object `A.truncation n` of `C_Λ`. The target of `toTruncation` is instead the image of that object
in `\hat{C}_Λ`. -/
theorem exists_algHom_truncation_apply_eq_mk (n : ℕ) :
    ∃ f : A.obj.left →ₐ[Λ] (A.truncation n).obj.left,
      ∀ x, f x = Ideal.Quotient.mk (maximalIdeal A.obj.left ^ (n + 1)) x :=
  -- The inclusion of `C_Λ` in `\hat{C}_Λ` preserves the carrier and the algebra structure.
  ⟨(A.toTruncation n).hom.left.hom, A.toTruncation_hom_left_hom_apply n⟩

variable {A} in
/-- An element of an object `A` of `\hat{C}_Λ` is determined by its classes, as elements of the
objects `A.truncation n` of `C_Λ`. In contrast to `eq_of_forall_toTruncation_eq`, the quotient maps
are `Λ`-algebra maps `f` to `(A.truncation n).obj.left` itself, so the images under `f` of sums,
products and scalars are formed in the ring over which lifts to `A.truncation n` are defined. -/
theorem eq_of_forall_algHom_truncation_eq {a b : A.obj.left}
    (h : ∀ (n : ℕ) (f : A.obj.left →ₐ[Λ] (A.truncation n).obj.left),
      (∀ x, f x = Ideal.Quotient.mk (maximalIdeal A.obj.left ^ (n + 1)) x) → f a = f b) : a = b :=
  -- The inclusion of `C_Λ` in `\hat{C}_Λ` preserves the carrier and the algebra structure.
  eq_of_forall_toTruncation_eq fun n ↦
    h n (A.toTruncation n).hom.left.hom (A.toTruncation_hom_left_hom_apply n)

/-- The transition morphism `A ⧸ 𝔪_A ^ (n + 1) ⟶ A ⧸ 𝔪_A ^ (m + 1)` of `C_Λ`, for `m ≤ n`. -/
noncomputable def truncationMap {m n : ℕ} (h : m ≤ n) : A.truncation n ⟶ A.truncation m :=
  ArtinLocalAlg.homMk' (Ideal.Quotient.factorₐ Λ
      (Ideal.pow_le_pow_right (I := maximalIdeal A.obj.left) (Nat.succ_le_succ h))) <| by
    ext x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (A.augmentation_truncation_mk m a).trans (A.augmentation_truncation_mk n a).symm

/-- The transition morphism takes the class of `a` to the class of `a`. -/
@[simp]
theorem truncationMap_hom_left_hom_mk {m n : ℕ} (h : m ≤ n) (a : A.obj.left) :
    (A.truncationMap h).hom.left.hom (Ideal.Quotient.mk (maximalIdeal A.obj.left ^ (n + 1)) a) =
      Ideal.Quotient.mk (maximalIdeal A.obj.left ^ (m + 1)) a :=
  DFunLike.congr_fun (ArtinLocalAlg.homMk'_hom_left_hom _ _) _

/-- The transition morphisms between truncations are surjective. -/
theorem truncationMap_surjective {m n : ℕ} (h : m ≤ n) :
    Function.Surjective (A.truncationMap h).hom.left.hom := fun x ↦ by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨_, A.truncationMap_hom_left_hom_mk h a⟩

/-- The transition morphism from a truncation to itself is the identity. -/
@[simp]
theorem truncationMap_refl (n : ℕ) : A.truncationMap le_rfl = 𝟙 (A.truncation n) := by
  ext : 1
  exact (ArtinLocalAlg.homMk'_hom_left_hom _ _).trans (Ideal.Quotient.factorₐ_refl _)

/-- Transition morphisms between truncations compose. -/
@[reassoc (attr := simp)]
theorem truncationMap_comp_truncationMap {l m n : ℕ} (hlm : l ≤ m) (hmn : m ≤ n) :
    A.truncationMap hmn ≫ A.truncationMap hlm = A.truncationMap (hlm.trans hmn) := by
  ext : 1
  exact ((congrArg₂ AlgHom.comp (ArtinLocalAlg.homMk'_hom_left_hom _ _)
    (ArtinLocalAlg.homMk'_hom_left_hom _ _)).trans (Ideal.Quotient.factorₐ_comp (R₁ := Λ)
      (Ideal.pow_le_pow_right (I := maximalIdeal A.obj.left) (Nat.succ_le_succ hmn))
      (Ideal.pow_le_pow_right (Nat.succ_le_succ hlm)))).trans
    (ArtinLocalAlg.homMk'_hom_left_hom _ _).symm

/-- The quotient morphisms of `A` are compatible with the transition morphisms. -/
@[reassoc (attr := simp)]
theorem toTruncation_comp_truncationMap {m n : ℕ} (h : m ≤ n) :
    A.toTruncation n ≫ (toCompleteLocalAlg Λ k).map (A.truncationMap h) = A.toTruncation m := by
  ext : 1
  exact (congrArg₂ AlgHom.comp (ArtinLocalAlg.homMk'_hom_left_hom _ _)
    (homMk'_hom_left_hom _ _)).trans (Ideal.Quotient.factorₐ_comp_mk (R₁ := Λ)
      (Ideal.pow_le_pow_right (I := maximalIdeal A.obj.left) (Nat.succ_le_succ h)))

/-- The tower `⋯ ⟶ A ⧸ 𝔪_A ^ 3 ⟶ A ⧸ 𝔪_A ^ 2 ⟶ A ⧸ 𝔪_A = k` of truncations of `A` in `C_Λ`. -/
-- Exposed so that its objects and maps are the truncations and transition morphisms by
-- definitional unfolding, as recorded by the generated `simps` lemmas.
@[expose, simps]
noncomputable def truncationDiagram : ℕᵒᵖ ⥤ ArtinLocalAlg Λ k where
  obj n := A.truncation n.unop
  map f := A.truncationMap (leOfHom f.unop)
  map_id _ := A.truncationMap_refl _
  map_comp _ _ := (A.truncationMap_comp_truncationMap _ _).symm

/-- The cone over the tower of truncations of `A`, regarded in `\hat{C}_Λ`, with vertex `A` and the
quotient morphisms as legs. -/
-- Exposed so that its vertex and legs are `A` and the quotient morphisms by definitional
-- unfolding, as recorded by the generated `simps` lemmas.
@[expose, simps]
noncomputable def truncationCone : Cone (A.truncationDiagram ⋙ toCompleteLocalAlg Λ k) where
  pt := A
  π :=
    { app n := A.toTruncation n.unop
      naturality _ _ f :=
        (Category.id_comp _).trans (A.toTruncation_comp_truncationMap (leOfHom f.unop)).symm }

variable {A} {B : CompleteLocalAlg Λ k}

/-- A morphism `f : A ⟶ B` of `\hat{C}_Λ` maps `𝔪_A ^ (m + 1)` into `𝔪_B ^ (m' + 1)` for
`m' ≤ m`, since it is a local homomorphism. -/
theorem map_mem_maximalIdeal_pow (f : A ⟶ B) {m m' : ℕ} (h : m' ≤ m) {a : A.obj.left}
    (ha : a ∈ maximalIdeal A.obj.left ^ (m + 1)) :
    f.hom.left.hom a ∈ maximalIdeal B.obj.left ^ (m' + 1) := by
  have hmap := Ideal.mem_map_of_mem (f.hom.left.hom : A.obj.left →+* B.obj.left) ha
  rw [Ideal.map_pow] at hmap
  exact Ideal.pow_le_pow_right (by omega) (Ideal.pow_right_mono (map_maximalIdeal_le _) _ hmap)

/-- The morphism `A ⧸ 𝔪_A ^ (m + 1) ⟶ B ⧸ 𝔪_B ^ (m' + 1)` of `C_Λ` induced by a morphism
`f : A ⟶ B` of `\hat{C}_Λ`, for `m' ≤ m`. -/
noncomputable def truncationHom (f : A ⟶ B) {m m' : ℕ} (h : m' ≤ m) :
    A.truncation m ⟶ B.truncation m' :=
  ArtinLocalAlg.homMk' (Ideal.quotientMapₐ _ f.hom.left.hom
      fun _ ha ↦ Ideal.mem_comap.mpr (map_mem_maximalIdeal_pow f h ha)) <| by
    ext x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (B.augmentation_truncation_mk m' _).trans
      ((augmentation_hom_apply f a).trans (A.augmentation_truncation_mk m a).symm)

/-- The morphism `truncationHom f h` takes the class of `a` to the class of `f a`. -/
@[simp]
theorem truncationHom_hom_left_hom_mk (f : A ⟶ B) {m m' : ℕ} (h : m' ≤ m) (a : A.obj.left) :
    (truncationHom f h).hom.left.hom (Ideal.Quotient.mk (maximalIdeal A.obj.left ^ (m + 1)) a) =
      Ideal.Quotient.mk (maximalIdeal B.obj.left ^ (m' + 1)) (f.hom.left.hom a) :=
  (DFunLike.congr_fun (ArtinLocalAlg.homMk'_hom_left_hom _ _) _).trans
    (Ideal.quotient_map_mkₐ _ _ _)

/-- The morphism `truncationHom f h` is the morphism of truncations induced by `f`: it commutes
with the quotient morphisms. -/
@[reassoc (attr := simp)]
theorem toTruncation_comp_truncationHom (f : A ⟶ B) {m m' : ℕ} (h : m' ≤ m) :
    A.toTruncation m ≫ (toCompleteLocalAlg Λ k).map (truncationHom f h) =
      f ≫ B.toTruncation m' := by
  ext a
  simp only [comp_hom_left_hom_apply, toCompleteLocalAlg_map_hom_left_hom,
    toTruncation_hom_left_hom_apply]
  exact truncationHom_hom_left_hom_mk f h a

/-- The morphism of truncations induced by the identity is the transition morphism. -/
@[simp]
theorem truncationHom_id {m m' : ℕ} (h : m' ≤ m) : truncationHom (𝟙 A) h = A.truncationMap h := by
  apply toTruncation_cancel
  simp

/-- Morphisms of truncations induced by composable morphisms of `\hat{C}_Λ` compose. -/
@[reassoc (attr := simp)]
theorem truncationHom_comp_truncationHom {C : CompleteLocalAlg Λ k} (f : A ⟶ B) (g : B ⟶ C)
    {l m n : ℕ} (hmn : m ≤ n) (hlm : l ≤ m) :
    truncationHom f hmn ≫ truncationHom g hlm = truncationHom (f ≫ g) (hlm.trans hmn) := by
  apply toTruncation_cancel
  simp only [Functor.map_comp, toTruncation_comp_truncationHom_assoc,
    toTruncation_comp_truncationHom, Category.assoc]

/-- A transition morphism followed by a morphism of truncations is a morphism of truncations. -/
@[reassoc (attr := simp)]
theorem truncationMap_comp_truncationHom (f : A ⟶ B) {l m n : ℕ} (hmn : m ≤ n) (hlm : l ≤ m) :
    A.truncationMap hmn ≫ truncationHom f hlm = truncationHom f (hlm.trans hmn) := by
  apply toTruncation_cancel
  simp only [Functor.map_comp, toTruncation_comp_truncationMap_assoc,
    toTruncation_comp_truncationHom]

/-- A morphism of truncations followed by a transition morphism is a morphism of truncations. -/
@[reassoc (attr := simp)]
theorem truncationHom_comp_truncationMap (f : A ⟶ B) {l m n : ℕ} (hmn : m ≤ n) (hlm : l ≤ m) :
    truncationHom f hmn ≫ B.truncationMap hlm = truncationHom f (hlm.trans hmn) := by
  apply toTruncation_cancel
  simp only [Functor.map_comp, toTruncation_comp_truncationHom_assoc,
    toTruncation_comp_truncationMap, toTruncation_comp_truncationHom]

end Truncation

section Limit

variable {A} {B : CompleteLocalAlg Λ k} (s : Cone (A.truncationDiagram ⋙ toCompleteLocalAlg Λ k))

/-- The leg at level `n` of a cone over the tower of truncations of `A`, as an algebra map to
`A ⧸ 𝔪_A ^ (n + 1)`. -/
private noncomputable def coneLeg (n : ℕ) :
    s.pt.obj.left →ₐ[Λ] A.obj.left ⧸ maximalIdeal A.obj.left ^ (n + 1) :=
  (s.π.app (.op n)).hom.left.hom

private theorem coneLeg_compatible {m n : ℕ} (h : m ≤ n) :
    (Ideal.Quotient.factorₐ Λ
        (Ideal.pow_le_pow_right (I := maximalIdeal A.obj.left) (Nat.succ_le_succ h))).comp
      (coneLeg s n) = coneLeg s m := by
  ext x
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (coneLeg s n x)
  refine (congrArg _ ha.symm).trans ((A.truncationMap_hom_left_hom_mk h a).symm.trans ?_)
  exact (congrArg (A.truncationMap h).hom.left.hom ha).trans
    (congrArg (fun φ ↦ φ.hom.left.hom x) (s.w (homOfLE h).op))

/-- The algebra map from the vertex of a cone over the tower of truncations of `A` to `A`,
assembled from its legs by completeness of `A`. -/
private noncomputable def coneLift : s.pt.obj.left →ₐ[Λ] A.obj.left :=
  IsAdicComplete.liftAlgHomSucc (maximalIdeal A.obj.left) (coneLeg s) (coneLeg_compatible s)

private theorem mk_coneLift (n : ℕ) (x : s.pt.obj.left) :
    Ideal.Quotient.mk (maximalIdeal A.obj.left ^ (n + 1)) (coneLift s x) =
      (s.π.app (.op n)).hom.left.hom x :=
  IsAdicComplete.mk_liftAlgHomSucc _ _ _ n x

variable (A) in
/-- **Every object of `\hat{C}_Λ` is the limit of its truncations.** A compatible family of
morphisms from an object `B` of `\hat{C}_Λ` to the truncations `A ⧸ 𝔪_A ^ (n + 1)` comes from a
unique morphism `B ⟶ A`. -/
noncomputable def isLimitTruncationCone : IsLimit A.truncationCone where
  lift s := homMk' (coneLift s) <| by
    ext x
    exact (A.augmentation_truncation_mk 0 _).symm.trans
      ((congrArg (A.truncation 0).augmentation (mk_coneLift s 0 x)).trans
        ((DFunLike.congr_fun (augmentation_toCompleteLocalAlg_obj (A.truncation 0)).symm _).trans
          (augmentation_hom_apply (s.π.app (.op 0)) x)))
  fac s n := by
    ext x
    exact mk_coneLift s n.unop x
  uniq s f hf := by
    ext x
    refine eq_of_forall_toTruncation_eq fun n ↦ ?_
    exact (congrArg (fun φ ↦ φ.hom.left.hom x) (hf (.op n))).trans
      ((mk_coneLift s n x).symm.trans (A.toTruncation_hom_left_hom_apply n _).symm)

/-- Two morphisms into an object of `\hat{C}_Λ` agreeing after composition with every quotient
morphism to its truncations are equal. -/
theorem hom_ext_of_toTruncation {f g : B ⟶ A}
    (h : ∀ n, f ≫ A.toTruncation n = g ≫ A.toTruncation n) : f = g :=
  (isLimitTruncationCone A).hom_ext fun n ↦ h n.unop

variable (A) in
/-- **Gluing elements.** A family of elements of the truncations `A ⧸ 𝔪_A ^ (n + 1)` compatible with
the transition morphisms consists of the classes of an element of `A`. It is unique by
`TauCeti.Deformation.CompleteLocalAlg.eq_of_forall_toTruncation_eq`. -/
theorem exists_forall_toTruncation_eq (x : ∀ n, (A.truncation n).obj.left)
    (hx : ∀ ⦃m n : ℕ⦄ (h : m ≤ n), (A.truncationMap h).hom.left.hom (x n) = x m) :
    ∃ a : A.obj.left, ∀ n, (A.toTruncation n).hom.left.hom a = x n := by
  -- Glue the evaluations at `x n` of polynomials, and evaluate the result at the variable.
  let f (n : ℕ) := Polynomial.aeval (R := Λ)
    (A := A.obj.left ⧸ maximalIdeal A.obj.left ^ (n + 1)) (x n)
  have hf {m n : ℕ} (h : m ≤ n) :
      (Ideal.Quotient.factorₐ Λ
        (Ideal.pow_le_pow_right (I := maximalIdeal A.obj.left) (Nat.succ_le_succ h))).comp
          (f n) = f m :=
    Polynomial.algHom_ext <| (congrArg _ (Polynomial.aeval_X (x n))).trans <|
      (DFunLike.congr_fun (ArtinLocalAlg.homMk'_hom_left_hom _ _) (x n)).symm.trans <|
        (hx h).trans (Polynomial.aeval_X (x m)).symm
  refine ⟨IsAdicComplete.liftAlgHomSucc (maximalIdeal A.obj.left) f hf Polynomial.X, fun n ↦ ?_⟩
  rw [toTruncation_hom_left_hom_apply, IsAdicComplete.mk_liftAlgHomSucc]
  exact Polynomial.aeval_X (x n)

variable {n : Type*}

-- The ring underlying `A.truncation m` is `A ⧸ 𝔪_A ^ (m + 1)` by definition of `truncation`. The
-- steps below closed by `exact` or `rfl` across the two use only this identification.

/-- Matrices over `A` with the same reductions modulo all powers `𝔪_A ^ (m + 1)` are equal. -/
theorem matrix_eq_of_forall_map_mk_eq {M M' : Matrix n n A.obj.left}
    (h : ∀ m, M.map (Ideal.Quotient.mk (maximalIdeal A.obj.left ^ (m + 1))) =
      M'.map (Ideal.Quotient.mk (maximalIdeal A.obj.left ^ (m + 1)))) : M = M' :=
  Matrix.ext fun i j ↦ CompleteLocalAlg.eq_of_forall_toTruncation_eq fun m ↦ by
    rw [A.toTruncation_hom_left_hom_apply, A.toTruncation_hom_left_hom_apply]
    exact congrFun₂ (h m) i j

/-- A family of matrices over the truncations of `A` compatible with the transition morphisms
consists of the reductions of a matrix over `A`. -/
theorem exists_map_mk_eq (x : ∀ m, Matrix n n (A.truncation m).obj.left)
    (hx : ∀ ⦃m m' : ℕ⦄ (h : m ≤ m'), (x m').map (A.truncationMap h).hom.left.hom = x m) :
    ∃ M : Matrix n n A.obj.left,
      ∀ m, M.map (Ideal.Quotient.mk (maximalIdeal A.obj.left ^ (m + 1))) = x m := by
  choose a ha using fun i j ↦
    A.exists_forall_toTruncation_eq (fun m ↦ x m i j) fun _ _ h ↦ congrFun₂ (hx h) i j
  exact ⟨Matrix.of a, fun m ↦ Matrix.ext fun i j ↦
    (A.toTruncation_hom_left_hom_apply m (a i j)).symm.trans (ha i j m)⟩

end Limit

section Corepresentation

section Subfunctor

variable {F : ArtinLocalAlg Λ k ⥤ Type*}
    (P : Subfunctor F) {X : Type*} {A : CompleteLocalAlg Λ k}
    (t : X ≃ {c : ∀ m, F.obj (A.truncation m) //
      ∀ ⦃m l : ℕ⦄ (h : m ≤ l), F.map (A.truncationMap h) (c l) = c m})
    {S : Set X} (hs : ∀ x, x ∈ S ↔ ∀ m, (t x).val m ∈ P.obj (A.truncation m))

/-- Restrict an equivalence with compatible Artinian families to a condition detected
on each truncation. -/
noncomputable def subfunctorTruncationEquiv :
    S ≃ {c : ∀ m, P.toFunctor.obj (A.truncation m) //
      ∀ ⦃m l : ℕ⦄ (h : m ≤ l), P.toFunctor.map (A.truncationMap h) (c l) = c m} :=
  (t.subtypeEquiv (q := fun c ↦ ∀ m, c.val m ∈ P.obj (A.truncation m)) hs).trans
    { toFun := fun c ↦ ⟨fun m ↦ ⟨c.val.val m, c.property m⟩,
        fun _ _ h ↦ Subtype.ext (c.val.property h)⟩
      invFun := fun c ↦ ⟨⟨fun m ↦ (c.val m).val,
        fun _ _ h ↦ congrArg Subtype.val (c.property h)⟩, fun m ↦ (c.val m).property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

@[simp]
theorem subfunctorTruncationEquiv_apply (x : S) (m : ℕ) :
    ((subfunctorTruncationEquiv P t hs x).val m).val = (t x.val).val m := (rfl)

@[simp]
theorem subfunctorTruncationEquiv_symm_apply
    (c : {c : ∀ m, P.toFunctor.obj (A.truncation m) //
      ∀ ⦃m l : ℕ⦄ (h : m ≤ l), P.toFunctor.map (A.truncationMap h) (c l) = c m}) (m : ℕ) :
    (t ((subfunctorTruncationEquiv P t hs).symm c).val).val m = (c.val m).val := by
  rw [← subfunctorTruncationEquiv_apply P t hs, Equiv.apply_symm_apply]

end Subfunctor

variable {A R : CompleteLocalAlg Λ k} (P : ArtinLocalAlg Λ k ⥤ Type w)
  (e : ∀ C, (R ⟶ (toCompleteLocalAlg Λ k).obj C) ≃ P.obj C)
  (he : ∀ ⦃C C'⦄ (f : C ⟶ C') (φ : R ⟶ (toCompleteLocalAlg Λ k).obj C),
    e C' (φ ≫ (toCompleteLocalAlg Λ k).map f) = P.map f (e C φ))

/-- A natural Artinian classification identifies maps into a complete algebra with
compatible families of values on its truncations. -/
noncomputable def homEquivTruncations (A : CompleteLocalAlg Λ k) :
    (R ⟶ A) ≃ {c : ∀ m, P.obj (A.truncation m) //
      ∀ ⦃m l : ℕ⦄ (h : m ≤ l), P.map (A.truncationMap h) (c l) = c m} where
  toFun φ := ⟨fun m ↦ e _ (φ ≫ A.toTruncation m), fun _ _ h ↦ by
    rw [← he, Category.assoc, toTruncation_comp_truncationMap]⟩
  invFun c := A.isLimitTruncationCone.homEquiv.symm
    { app m := (e _).symm (c.val m.unop)
      naturality m l f := (Category.id_comp _).trans <| (Equiv.symm_apply_eq _).mpr <| by
        rw [Functor.comp_map, he]
        exact (c.property (leOfHom f.unop)).symm.trans
          (congrArg (P.map (A.truncationMap (leOfHom f.unop)))
            ((e _).apply_symm_apply (c.val m.unop)).symm) }
  left_inv φ := A.hom_ext_of_toTruncation fun m ↦
    (A.isLimitTruncationCone.homEquiv_symm_π_app _ (.op m)).trans ((e _).symm_apply_apply _)
  right_inv c := Subtype.ext <| funext fun m ↦ (Equiv.eq_symm_apply _).mp
    (A.isLimitTruncationCone.homEquiv_symm_π_app _ (.op m))

@[simp]
theorem homEquivTruncations_apply (φ : R ⟶ A) (m : ℕ) :
    (homEquivTruncations P e he A φ).val m = e _ (φ ≫ A.toTruncation m) := (rfl)

@[reassoc (attr := simp)]
theorem homEquivTruncations_symm_apply_comp_toTruncation
    (c : {c : ∀ m, P.obj (A.truncation m) //
      ∀ ⦃m l : ℕ⦄ (h : m ≤ l), P.map (A.truncationMap h) (c l) = c m}) (m : ℕ) :
    (homEquivTruncations P e he A).symm c ≫ A.toTruncation m = (e _).symm (c.val m) :=
  A.isLimitTruncationCone.homEquiv_symm_π_app _ (.op m)

variable (F : CompleteLocalAlg Λ k ⥤ Type x)
  (t : ∀ A : CompleteLocalAlg Λ k, F.obj A ≃ {c : ∀ m, P.obj (A.truncation m) //
    ∀ ⦃m l : ℕ⦄ (h : m ≤ l), P.map (A.truncationMap h) (c l) = c m})
  (ht : ∀ ⦃A B⦄ (f : A ⟶ B) (c : F.obj A) (m : ℕ),
    P.map (truncationHom f (le_refl m)) ((t A c).val m) = (t B (F.map f c)).val m)

/-- Extend an Artinian classification to a functor naturally identified with compatible
families over the truncations of each complete coefficient algebra. -/
noncomputable def corepresentableByOfArtinian : F.CorepresentableBy R where
  homEquiv {A} := (homEquivTruncations P e he A).trans (t A).symm
  homEquiv_comp {A B} f φ := by
    apply (t B).injective
    refine Subtype.ext (funext fun m ↦ ?_)
    rw [← ht]
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply, homEquivTruncations_apply]
    rw [← he, Category.assoc, Category.assoc, toTruncation_comp_truncationHom]

@[simp]
theorem corepresentableByOfArtinian_homEquiv_apply (φ : R ⟶ A) (m : ℕ) :
    (t A ((corepresentableByOfArtinian P e he F t ht).homEquiv φ)).val m =
      e _ (φ ≫ A.toTruncation m) := by
  rw [corepresentableByOfArtinian, Equiv.trans_apply, Equiv.apply_symm_apply,
    homEquivTruncations_apply]

@[reassoc (attr := simp)]
theorem corepresentableByOfArtinian_homEquiv_symm_apply_comp_toTruncation
    (c : F.obj A) (m : ℕ) :
    (corepresentableByOfArtinian P e he F t ht).homEquiv.symm c ≫ A.toTruncation m =
      (e _).symm ((t A c).val m) :=
  homEquivTruncations_symm_apply_comp_toTruncation P e he (t A c) m

end Corepresentation

section SubfunctorCorepresentation

variable {A R : CompleteLocalAlg Λ k} {P : ArtinLocalAlg Λ k ⥤ Type w}
  {F : CompleteLocalAlg Λ k ⥤ Type x} (Q : Subfunctor P) (S : Subfunctor F)
  (e : ∀ C, (R ⟶ (toCompleteLocalAlg Λ k).obj C) ≃ Q.obj C)
  (he : ∀ ⦃C C'⦄ (f : C ⟶ C') (φ : R ⟶ (toCompleteLocalAlg Λ k).obj C),
    (e C' (φ ≫ (toCompleteLocalAlg Λ k).map f)).val = P.map f (e C φ).val)
  (t : ∀ A : CompleteLocalAlg Λ k, F.obj A ≃ {c : ∀ m, P.obj (A.truncation m) //
    ∀ ⦃m l : ℕ⦄ (h : m ≤ l), P.map (A.truncationMap h) (c l) = c m})
  (ht : ∀ ⦃A B⦄ (f : A ⟶ B) (c : F.obj A) (m : ℕ),
    P.map (truncationHom f (le_refl m)) ((t A c).val m) = (t B (F.map f c)).val m)
  (hs : ∀ A c, c ∈ S.obj A ↔ ∀ m, (t A c).val m ∈ Q.obj (A.truncation m))

/-- If membership in `S` is detected by membership in `Q` at every truncation, a natural
Artinian classification of `Q` extends to a corepresentation of `S`. -/
noncomputable def subfunctorCorepresentableByOfArtinian : S.toFunctor.CorepresentableBy R :=
  corepresentableByOfArtinian Q.toFunctor e (fun _ _ f φ ↦ Subtype.ext (he f φ)) S.toFunctor
    (fun A ↦ subfunctorTruncationEquiv Q (t A) (hs A)) (fun _ _ f c m ↦ Subtype.ext (by
      simp only [Subfunctor.toFunctor_map, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk]
      -- The subfunctor object is the subtype on which the restricted equivalence acts.
      erw [subfunctorTruncationEquiv_apply, subfunctorTruncationEquiv_apply]
      exact ht f c.val m))

-- Normalize the implicit subfunctor object in both rules so simp matches the subtype.
@[simp]
theorem subfunctorCorepresentableByOfArtinian_homEquiv_apply (φ : R ⟶ A) (m : ℕ) :
    (t A (dsimp% only [Subfunctor.toFunctor_obj]
      ((subfunctorCorepresentableByOfArtinian Q S e he t ht hs).homEquiv φ).val)).val m =
      (e _ (φ ≫ A.toTruncation m)).val := by
  rw [← subfunctorTruncationEquiv_apply Q (t A) (hs A),
    subfunctorCorepresentableByOfArtinian]
  exact congrArg Subtype.val (corepresentableByOfArtinian_homEquiv_apply Q.toFunctor e
    (fun _ _ f ψ ↦ Subtype.ext (he f ψ)) S.toFunctor
    (fun B ↦ subfunctorTruncationEquiv Q (t B) (hs B)) _ φ m)

@[reassoc (attr := simp)]
theorem subfunctorCorepresentableByOfArtinian_homEquiv_symm_apply_comp_toTruncation
    (c : S.toFunctor.obj A) (m : ℕ) :
    (dsimp% only [Subfunctor.toFunctor_obj]
      (subfunctorCorepresentableByOfArtinian Q S e he t ht hs).homEquiv.symm c) ≫ A.toTruncation m =
      (e _).symm ⟨(t A c.val).val m, (hs A c.val).mp c.property m⟩ := by
  rw [subfunctorCorepresentableByOfArtinian,
    corepresentableByOfArtinian_homEquiv_symm_apply_comp_toTruncation]
  exact congrArg (e _).symm (Subtype.ext (subfunctorTruncationEquiv_apply Q (t A) (hs A) c m))

end SubfunctorCorepresentation

section Factorization

/-- A morphism of `\hat{C}_Λ` from `A` to an object of `C_Λ` kills a power of the maximal ideal of
`A`: it is local, and the maximal ideal of the Artinian target is nilpotent. -/
theorem exists_maximalIdeal_pow_le_ker {B : ArtinLocalAlg Λ k}
    (f : A ⟶ (toCompleteLocalAlg Λ k).obj B) :
    ∃ n, maximalIdeal A.obj.left ^ (n + 1) ≤
      RingHom.ker (f.hom.left.hom : A.obj.left →+* ((toCompleteLocalAlg Λ k).obj B).obj.left) :=
  have : IsArtinianRing ((toCompleteLocalAlg Λ k).obj B).obj.left := B.property.isArtinianRing
  TauCeti.IsLocalRing.exists_maximalIdeal_pow_le_ker
    (f.hom.left.hom : A.obj.left →+* ((toCompleteLocalAlg Λ k).obj B).obj.left)

/-- **Factorization through a truncation.** A morphism of `\hat{C}_Λ` from `A` to an object of `C_Λ`
factors through the quotient morphism to some truncation `A ⧸ 𝔪_A ^ (n + 1)`. -/
theorem exists_toTruncation_comp_eq {B : ArtinLocalAlg Λ k}
    (f : A ⟶ (toCompleteLocalAlg Λ k).obj B) :
    ∃ (n : ℕ) (g : A.truncation n ⟶ B), A.toTruncation n ≫ (toCompleteLocalAlg Λ k).map g = f := by
  obtain ⟨n, hn⟩ := A.exists_maximalIdeal_pow_le_ker f
  refine ⟨n, ArtinLocalAlg.homMk' (Ideal.Quotient.liftₐ _ f.hom.left.hom fun a ha ↦ hn ha) ?_, ?_⟩
  · ext x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (DFunLike.congr_fun (augmentation_toCompleteLocalAlg_obj B).symm _).trans
      ((augmentation_hom_apply f a).trans (A.augmentation_truncation_mk n a).symm)
  · ext a
    exact (congrArg _ (A.toTruncation_hom_left_hom_apply n a)).trans
      ((DFunLike.congr_fun (ArtinLocalAlg.homMk'_hom_left_hom _ _) _).trans
        (Ideal.Quotient.lift_mk _ _ _))

end Factorization

end CompleteLocalAlg

end TauCeti.Deformation
