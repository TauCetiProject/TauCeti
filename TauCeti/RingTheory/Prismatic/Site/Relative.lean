/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import TauCeti.CategoryTheory.Sites.InducedTopology
public import TauCeti.RingTheory.Prismatic.Site.Basic
import TauCeti.CategoryTheory.Comma.Over.Post

/-!
# The affine relative prismatic site

Let `(A, I)` be a bounded prism and `R` an algebra over `A ⧸ I`. The *relative prismatic site*
`(R/A)_Δ` (Bhatt and Scholze, Definition 4.1 and Notation 4.16) is the site of the formal scheme
`Spf R` over `Spf (A ⧸ I)`, in algebraic terms. Its objects are the bounded prisms `(B, J)` with a
map of prisms `(A, I) → (B, J)` and a homomorphism `R → B ⧸ J` of `A ⧸ I`-algebras, and its
morphisms are the maps of prisms under `(A, I)` that are compatible with the maps from `R`, with the
arrows reversed. By rigidity `J = I B` (`TauCeti.Prism.Hom.map_ideal_eq`), so an object consists of
`B`, its structure map, and the map from `R`.

`TauCeti.RelativePrismCat A R` is the category of these objects with the direction of the ring
homomorphisms; the site is its opposite. The topology is induced from the flat topology on bounded
prisms: a sieve on an object is covering exactly when its image generates a covering sieve in the
site of all bounded prisms. In particular a finite family of morphisms whose underlying family of
maps of prisms is jointly faithfully flat generates a covering sieve.

Nothing is assumed about the `A ⧸ I`-algebra `R`. If `R` is `p`-adically complete, the
homomorphisms `R → B ⧸ J` are the morphisms `Spf (B ⧸ J) → Spf R` of `p`-adic formal schemes. The
site of a formal scheme that is not affine is not treated here.

## Main definitions

* `TauCeti.RelativePrismCat A R`: the category of bounded prisms over `(A, I)` with a map from `R`.
* `TauCeti.RelativePrismCat.forget`, `TauCeti.RelativePrismCat.toUnder`,
  `TauCeti.RelativePrismCat.toOver`: the functors to bounded prisms, to bounded prisms under
  `(A, I)`, and from the site to the slice over `(A, I)` of the site of bounded prisms.
* `TauCeti.RelativePrismCat.flatTopology A R`: the induced flat topology.
* `TauCeti.RelativePrismCat.restrict φ`: restriction along a homomorphism `φ : R →ₐ S`.
* `TauCeti.RelativePrismCat.base A`: the object `(A, id, id)` for `R = A ⧸ I`.
* `TauCeti.RelativePrismCat.structurePresheaf A R`,
  `TauCeti.RelativePrismCat.reducedStructurePresheaf A R`: the presheaves `O(B) = B` of
  `A`-algebras and `Ō(B) = B ⧸ I B` of `R`-algebras.
* `TauCeti.RelativePrismCat.structurePresheafToReduced A R`: the quotient maps `B → B ⧸ I B`, as a
  map `O → Ō` of presheaves of rings.

## Main results

* `TauCeti.RelativePrismCat.mem_flatTopology_iff`: the covering sieves.
* `TauCeti.RelativePrismCat.ofArrows_mem_flatTopology`: finite jointly faithfully flat families
  generate covering sieves.
* `TauCeti.RelativePrismCat.flatTopology_eq_inducedTopology_toOver`,
  `TauCeti.RelativePrismCat.flatTopology_eq_inducedTopology_restrict_op`: the topology is also
  induced along the functors to the slice and along restriction, so these functors are continuous
  and cocontinuous. That they preserve covers is `CategoryTheory.CoverPreserving.of_isContinuous`.
* `TauCeti.RelativePrismCat.isInitialBase`: `(A, id, id)` is initial for `R = A ⧸ I`, hence final
  in the site.
* `TauCeti.RelativePrismCat.isEquivalence_toUnder`: for `R = A ⧸ I` the category is the category of
  bounded prisms under `(A, I)`.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022), §4,
  Definition 4.1 and Notation 4.16.
* J. Anschütz and A.-C. Le Bras, *Prismatic Dieudonné theory*, arXiv:1907.10525v4,
  Definition 3.1.1.
-/

public section

universe w v v' v'' u

open CategoryTheory Opposite

namespace TauCeti

variable {p : ℕ} [Fact p.Prime] (A : BoundedPrismCat.{u} p) (R : Type v) [CommRing R]
  [Algebra (A.obj ⧸ A.obj.prism.ideal) R]

/-- The category of **bounded prisms `(B, J)` over `(A, I)` with a map `R → B ⧸ J`** of
`A ⧸ I`-algebras, for a bounded prism `(A, I)` and an `A ⧸ I`-algebra `R`. Its opposite is the
category underlying the relative prismatic site `(R/A)_Δ` (Bhatt and Scholze, Definition 4.1 and
Notation 4.16). -/
structure RelativePrismCat where
  /-- The underlying bounded prism `(B, J)`. -/
  prism : BoundedPrismCat.{u} p
  /-- The structure map `(A, I) → (B, J)`. -/
  structureMap : A ⟶ prism
  /-- The homomorphism `R → B ⧸ J`. -/
  point : R →+* prism.obj ⧸ prism.obj.prism.ideal
  /-- The homomorphism `R → B ⧸ J` is a homomorphism of `A ⧸ I`-algebras. -/
  point_comp_algebraMap : point.comp (algebraMap (A.obj ⧸ A.obj.prism.ideal) R) =
    Prism.Hom.reductionMap structureMap.hom

namespace RelativePrismCat

variable {A R}

/-- A morphism of bounded prisms over `(A, I)` with a map from `R`: a map of prisms compatible with
the structure maps and with the maps from `R`. -/
@[ext]
structure Hom (X Y : RelativePrismCat A R) where
  /-- The underlying map of bounded prisms. -/
  hom : X.prism ⟶ Y.prism
  /-- The map of prisms is a map under `(A, I)`. -/
  structureMap_comp : X.structureMap ≫ hom = Y.structureMap := by cat_disch
  /-- The map of prisms is compatible with the maps from `R`. -/
  reductionMap_comp_point : (Prism.Hom.reductionMap hom.hom).comp X.point = Y.point

/-- Bounded prisms over `(A, I)` with a map from `R` form a category. -/
@[simps]
instance instCategory : Category (RelativePrismCat A R) where
  Hom := Hom
  id X :=
    { hom := 𝟙 X.prism
      reductionMap_comp_point := by simp }
  comp f g :=
    { hom := f.hom ≫ g.hom
      structureMap_comp := by
        rw [← Category.assoc, f.structureMap_comp, g.structureMap_comp]
      reductionMap_comp_point := by
        rw [ObjectProperty.FullSubcategory.comp_hom, PrismCat.reductionMap_comp, RingHom.comp_assoc,
          f.reductionMap_comp_point, g.reductionMap_comp_point] }

attribute [reassoc (attr := simp)] Hom.structureMap_comp
attribute [simp] Hom.reductionMap_comp_point

variable {X Y : RelativePrismCat A R}

/-- Morphisms with the same underlying map of bounded prisms are equal. -/
@[ext]
theorem hom_ext {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

/-- A morphism carries the value of `R → B ⧸ J` at `r` to the value of `R → C ⧸ K` at `r`. -/
@[simp]
theorem reductionMap_point_apply (f : X ⟶ Y) (r : R) :
    Prism.Hom.reductionMap f.hom.hom (X.point r) = Y.point r :=
  congr($(f.reductionMap_comp_point) r)

/-- The ring homomorphism underlying a morphism is compatible with the structure maps `A → B` and
`A → C`. -/
@[simp]
theorem toRingHom_comp_structureMap (f : X ⟶ Y) :
    (Prism.Hom.toRingHom f.hom.hom).comp (Prism.Hom.toRingHom X.structureMap.hom) =
      Prism.Hom.toRingHom Y.structureMap.hom := by
  rw [← PrismCat.comp_toRingHom, ← ObjectProperty.FullSubcategory.comp_hom, f.structureMap_comp]

/-- A morphism carries the value of the structure map `A → B` at `a` to the value of `A → C` at
`a`. -/
@[simp]
theorem hom_structureMap_apply (f : X ⟶ Y) (a : A.obj) :
    DFunLike.coe (F := Prism.Hom X.prism.obj.prism Y.prism.obj.prism) f.hom.hom
        (DFunLike.coe (F := Prism.Hom A.obj.prism X.prism.obj.prism) X.structureMap.hom a) =
      DFunLike.coe (F := Prism.Hom A.obj.prism Y.prism.obj.prism) Y.structureMap.hom a :=
  congr($(toRingHom_comp_structureMap f) a)

/-- The reduction of a morphism is compatible with the reduced structure maps `A ⧸ I → B ⧸ J` and
`A ⧸ I → C ⧸ K`. -/
@[simp]
theorem reductionMap_comp_structureMap (f : X ⟶ Y) :
    (Prism.Hom.reductionMap f.hom.hom).comp (Prism.Hom.reductionMap X.structureMap.hom) =
      Prism.Hom.reductionMap Y.structureMap.hom := by
  rw [← PrismCat.reductionMap_comp, ← ObjectProperty.FullSubcategory.comp_hom, f.structureMap_comp]

/-- The reduction of a morphism carries the value of `A ⧸ I → B ⧸ J` at `a` to the value of
`A ⧸ I → C ⧸ K` at `a`. -/
@[simp]
theorem reductionMap_structureMap_apply (f : X ⟶ Y) (a : A.obj ⧸ A.obj.prism.ideal) :
    Prism.Hom.reductionMap f.hom.hom (Prism.Hom.reductionMap X.structureMap.hom a) =
      Prism.Hom.reductionMap Y.structureMap.hom a :=
  congr($(reductionMap_comp_structureMap f) a)

/-- The map `R → B ⧸ J` is compatible with the maps from `A ⧸ I`. -/
@[simp]
theorem point_algebraMap (X : RelativePrismCat A R) (a : A.obj ⧸ A.obj.prism.ideal) :
    X.point (algebraMap _ R a) = Prism.Hom.reductionMap X.structureMap.hom a :=
  congr($(X.point_comp_algebraMap) a)

-- The body is exposed because the statements about the structure map of the pushforward, and about
-- morphisms into it, use that its underlying bounded prism is `B`.
/-- The pushforward of `X` along a map of bounded prisms `g : X → B`: the bounded prism `B` with
structure map the composite of that of `X` with `g`, and with the map from `R` given by that of `X`
followed by the reduction of `g`. -/
@[expose, simps]
def pushforward (X : RelativePrismCat A R) {B : BoundedPrismCat.{u} p} (g : X.prism ⟶ B) :
    RelativePrismCat A R where
  prism := B
  structureMap := X.structureMap ≫ g
  point := (Prism.Hom.reductionMap g.hom).comp X.point
  point_comp_algebraMap := by
    rw [RingHom.comp_assoc, X.point_comp_algebraMap, ObjectProperty.FullSubcategory.comp_hom,
      PrismCat.reductionMap_comp]

/-- The morphism from `X` to its pushforward along `g : X → B` with underlying map `g`. -/
def toPushforward (X : RelativePrismCat A R) {B : BoundedPrismCat.{u} p} (g : X.prism ⟶ B) :
    X ⟶ X.pushforward g where
  hom := g
  structureMap_comp := (pushforward_structureMap X g).symm
  reductionMap_comp_point := (pushforward_point X g).symm

@[simp]
theorem toPushforward_hom (X : RelativePrismCat A R) {B : BoundedPrismCat.{u} p}
    (g : X.prism ⟶ B) : (X.toPushforward g).hom = g :=
  (rfl)

/-- **Lifting of morphisms.** Let `f : X ⟶ Y` and `g : X ⟶ Z` be morphisms and `h` a map between the
prisms of `Y` and `Z` with `f ≫ h = g`. Then `h` underlies a morphism `Y ⟶ Z`. -/
def homOfComp {Z : RelativePrismCat A R} (f : X ⟶ Y) (g : X ⟶ Z) (h : Y.prism ⟶ Z.prism)
    (w : f.hom ≫ h = g.hom) : Y ⟶ Z where
  hom := h
  structureMap_comp := by
    rw [← f.structureMap_comp, Category.assoc, w, g.structureMap_comp]
  reductionMap_comp_point := by
    rw [← f.reductionMap_comp_point, ← RingHom.comp_assoc, ← PrismCat.reductionMap_comp,
      ← ObjectProperty.FullSubcategory.comp_hom, w, g.reductionMap_comp_point]

@[simp]
theorem homOfComp_hom {Z : RelativePrismCat A R} (f : X ⟶ Y) (g : X ⟶ Z) (h : Y.prism ⟶ Z.prism)
    (w : f.hom ≫ h = g.hom) : (homOfComp f g h w).hom = h :=
  (rfl)

section Functors

variable (A R)

/-- The functor that keeps only the underlying bounded prism. -/
@[expose, simps]
def forget : RelativePrismCat A R ⥤ BoundedPrismCat.{u} p where
  obj X := X.prism
  map f := f.hom

/-- The functor that forgets the map from `R` and keeps the structure map from `(A, I)`. -/
@[expose, simps!]
def toUnder : RelativePrismCat A R ⥤ Under A where
  obj X := Under.mk X.structureMap
  map f := Under.homMk f.hom f.structureMap_comp

/-- The functor from the site `(R/A)_Δ` to the slice over `(A, I)` of the site of bounded prisms,
which forgets the map from `R`. -/
@[expose, simps!]
def toOver : (RelativePrismCat A R)ᵒᵖ ⥤ Over (op A) :=
  (toUnder A R).op ⋙ (Over.opEquivOpUnder A).inverse

/-- Forgetting first the map from `R` and then the structure map is the forgetful functor. -/
theorem toUnder_comp_forget : toUnder A R ⋙ Under.forget A = forget A R :=
  rfl

/-- Forgetting first the map from `R` and then the structure map is the forgetful functor. -/
theorem toOver_comp_forget : toOver A R ⋙ Over.forget (op A) = (forget A R).op :=
  rfl

instance faithful_forget : (forget A R).Faithful where
  map_injective h := hom_ext h

instance faithful_toUnder : (toUnder A R).Faithful where
  map_injective h := hom_ext (congrArg CommaMorphism.right h)

/-- The forgetful functor from the site `(R/A)_Δ` to the site of bounded prisms is an equivalence on
slices: a map of bounded prisms out of the prism of an object lifts uniquely to a morphism out of
this object. -/
instance isEquivalence_post_forget_op (X : (RelativePrismCat A R)ᵒᵖ) :
    (Over.post (X := X) (forget A R).op).IsEquivalence where
  full :=
    { map_surjective {Y Z} g := by
        let k : Z.left.unop.prism ⟶ Y.left.unop.prism := g.left.unop
        -- `Over.post` and `forget` compute to the underlying prisms and maps by definition.
        have hk : Z.hom.unop.hom ≫ k = Y.hom.unop.hom := congrArg Quiver.Hom.unop (Over.w g)
        refine ⟨Over.homMk (homOfComp Z.hom.unop Y.hom.unop k hk).op
          (Quiver.Hom.unop_inj (hom_ext (by simpa using hk))), ?_⟩
        exact Over.OverMorphism.ext (congrArg Quiver.Hom.op (homOfComp_hom _ _ k hk)) }
  essSurj :=
    { mem_essImage Y :=
        -- The prism of the pushforward along `Y.hom.unop` is `Y.left.unop` by definition.
        ⟨Over.mk (X.unop.toPushforward Y.hom.unop).op,
          ⟨Over.isoMk (Iso.refl _) ((Category.id_comp Y.hom).trans
            (congrArg Quiver.Hom.op (X.unop.toPushforward_hom Y.hom.unop)).symm)⟩⟩ }

private instance isEquivalence_post_toOver_comp_forget (X : (RelativePrismCat A R)ᵒᵖ) :
    (Over.post (X := X) (toOver A R ⋙ Over.forget (op A))).IsEquivalence := by
  rw [toOver_comp_forget]
  infer_instance

/-- The functor from the site `(R/A)_Δ` to the slice over `(A, I)` is an equivalence on slices. -/
instance isEquivalence_post_toOver (X : (RelativePrismCat A R)ᵒᵖ) :
    (Over.post (X := X) (toOver A R)).IsEquivalence :=
  Functor.isEquivalence_post_of_comp _ (Over.forget (op A)) X

end Functors

section Topology

variable (A R)

/-- **The topology of the relative prismatic site `(R/A)_Δ`**, induced from the flat topology on the
opposite of the category of bounded prisms (Bhatt and Scholze, Definition 4.1). -/
def flatTopology : GrothendieckTopology (RelativePrismCat A R)ᵒᵖ :=
  (forget A R).op.inducedTopology (BoundedPrismCat.flatTopology p)

theorem flatTopology_def :
    flatTopology A R = (forget A R).op.inducedTopology (BoundedPrismCat.flatTopology p) :=
  (rfl)

variable {A R}

/-- **Covering sieves of `(R/A)_Δ`.** A sieve is covering exactly when its image generates a
covering sieve in the site of bounded prisms. -/
@[simp]
theorem mem_flatTopology_iff {S : Sieve (op X)} : S ∈ flatTopology A R (op X) ↔
    S.functorPushforward (forget A R).op ∈ BoundedPrismCat.flatTopology p (op X.prism) :=
  Functor.mem_inducedTopology_iff_of_essSurj_of_full_post

/-- **Finite jointly faithfully flat families are covering**: if the maps of prisms underlying a
finite family of morphisms out of `X` are jointly faithfully flat, the family generates a covering
sieve of `X` in the site `(R/A)_Δ`. -/
theorem ofArrows_mem_flatTopology {ι : Type w} [Finite ι] {Y : ι → RelativePrismCat A R}
    {f : ∀ i, X ⟶ Y i} (hf : Prism.Hom.JointlyFaithfullyFlat fun i ↦ (f i).hom.hom) :
    Sieve.ofArrows (fun i ↦ op (Y i)) (fun i ↦ (f i).op) ∈ flatTopology A R (op X) := by
  rw [mem_flatTopology_iff, Sieve.functorPushforward_ofArrows]
  exact BoundedPrismCat.ofArrows_mem_flatTopology hf

/-- The empty sieve covers every object of `(R/A)_Δ` whose prism is zero. -/
theorem bot_mem_flatTopology [Subsingleton X.prism.obj] : ⊥ ∈ flatTopology A R (op X) := by
  rw [mem_flatTopology_iff, Sieve.functorPushforward_bot]
  exact BoundedPrismCat.bot_mem_flatTopology

variable (A R)

/-- The forgetful functor from `(R/A)_Δ` to the site of bounded prisms is continuous: sheaves on
bounded prisms restrict to sheaves on `(R/A)_Δ`. -/
instance isContinuous_forget_op :
    (forget A R).op.IsContinuous (flatTopology A R) (BoundedPrismCat.flatTopology p) := by
  rw [flatTopology_def]
  infer_instance

/-- The forgetful functor from `(R/A)_Δ` to the site of bounded prisms is cocontinuous. -/
instance isCocontinuous_forget_op :
    (forget A R).op.IsCocontinuous (flatTopology A R) (BoundedPrismCat.flatTopology p) := by
  rw [flatTopology_def]
  infer_instance

/-- The topology of `(R/A)_Δ` is induced from the slice over `(A, I)` of the site of bounded
prisms. -/
theorem flatTopology_eq_inducedTopology_toOver : flatTopology A R =
    (toOver A R).inducedTopology ((BoundedPrismCat.flatTopology p).over (op A)) := by
  rw [flatTopology_def, ← toOver_comp_forget, GrothendieckTopology.over_eq_inducedTopology,
    Functor.inducedTopology_comp_of_essSurj_of_full_post]

/-- The functor from `(R/A)_Δ` to the slice over `(A, I)` of the site of bounded prisms is
continuous. -/
instance isContinuous_toOver : (toOver A R).IsContinuous (flatTopology A R)
    ((BoundedPrismCat.flatTopology p).over (op A)) := by
  rw [flatTopology_eq_inducedTopology_toOver]
  infer_instance

/-- The functor from `(R/A)_Δ` to the slice over `(A, I)` of the site of bounded prisms is
cocontinuous. -/
instance isCocontinuous_toOver : (toOver A R).IsCocontinuous (flatTopology A R)
    ((BoundedPrismCat.flatTopology p).over (op A)) := by
  rw [flatTopology_eq_inducedTopology_toOver]
  infer_instance

end Topology

section Restrict

variable {S : Type v'} [CommRing S] [Algebra (A.obj ⧸ A.obj.prism.ideal) S] {T : Type v''}
  [CommRing T] [Algebra (A.obj ⧸ A.obj.prism.ideal) T]

/-- **Restriction** along a homomorphism `φ : R → S` of `A ⧸ I`-algebras: a bounded prism `(B, J)`
over `(A, I)` with a map `S → B ⧸ J` is sent to the same prism with the composite `R → B ⧸ J`. On
opposite categories it is the functor `(S/A)_Δ → (R/A)_Δ` of Bhatt and Scholze. -/
@[expose, simps]
def restrict (φ : R →ₐ[A.obj ⧸ A.obj.prism.ideal] S) :
    RelativePrismCat A S ⥤ RelativePrismCat A R where
  obj X :=
    { prism := X.prism
      structureMap := X.structureMap
      point := X.point.comp φ
      point_comp_algebraMap := by
        rw [RingHom.comp_assoc, φ.comp_algebraMap, X.point_comp_algebraMap] }
  map f :=
    { hom := f.hom
      structureMap_comp := f.structureMap_comp
      reductionMap_comp_point := by rw [← RingHom.comp_assoc, f.reductionMap_comp_point] }

variable (φ : R →ₐ[A.obj ⧸ A.obj.prism.ideal] S)

/-- Restriction does not change the underlying bounded prisms. -/
theorem restrict_comp_forget : restrict φ ⋙ forget A R = forget A S :=
  rfl

/-- The functor `(S/A)_Δ → (R/A)_Δ` does not change the underlying bounded prisms. -/
theorem op_restrict_comp_op_forget : (restrict φ).op ⋙ (forget A R).op = (forget A S).op :=
  rfl

/-- Restriction does not change the underlying bounded prisms under `(A, I)`. -/
theorem restrict_comp_toUnder : restrict φ ⋙ toUnder A R = toUnder A S :=
  rfl

variable (A R) in
/-- Restriction along the identity is the identity functor. -/
theorem restrict_id :
    restrict (AlgHom.id (A.obj ⧸ A.obj.prism.ideal) R) = 𝟭 (RelativePrismCat A R) :=
  rfl

/-- Restriction along a composite is the composite of the restrictions. -/
theorem restrict_comp (ψ : S →ₐ[A.obj ⧸ A.obj.prism.ideal] T) :
    restrict (ψ.comp φ) = restrict ψ ⋙ restrict φ :=
  rfl

private instance isEquivalence_post_op_restrict_comp_op_forget (X : (RelativePrismCat A S)ᵒᵖ) :
    (Over.post (X := X) ((restrict φ).op ⋙ (forget A R).op)).IsEquivalence := by
  rw [op_restrict_comp_op_forget]
  infer_instance

/-- The functor `(S/A)_Δ → (R/A)_Δ` is an equivalence on slices. -/
instance isEquivalence_post_restrict_op (X : (RelativePrismCat A S)ᵒᵖ) :
    (Over.post (X := X) (restrict φ).op).IsEquivalence :=
  Functor.isEquivalence_post_of_comp _ (forget A R).op X

/-- The topology of `(S/A)_Δ` is induced from the one of `(R/A)_Δ` along restriction. -/
theorem flatTopology_eq_inducedTopology_restrict_op :
    flatTopology A S = (restrict φ).op.inducedTopology (flatTopology A R) := by
  rw [flatTopology_def, flatTopology_def, ← op_restrict_comp_op_forget φ,
    Functor.inducedTopology_comp_of_essSurj_of_full_post]

/-- Restriction `(S/A)_Δ → (R/A)_Δ` is continuous. -/
instance isContinuous_restrict_op :
    (restrict φ).op.IsContinuous (flatTopology A S) (flatTopology A R) := by
  rw [flatTopology_eq_inducedTopology_restrict_op φ]
  infer_instance

/-- Restriction `(S/A)_Δ → (R/A)_Δ` is cocontinuous, so it induces a morphism of topoi. -/
instance isCocontinuous_restrict_op :
    (restrict φ).op.IsCocontinuous (flatTopology A S) (flatTopology A R) := by
  rw [flatTopology_eq_inducedTopology_restrict_op φ]
  infer_instance

end Restrict

section Base

variable (A)

/-- The object `(A, id, id)` for `R = A ⧸ I`. -/
@[expose, simps]
def base : RelativePrismCat A (A.obj ⧸ A.obj.prism.ideal) where
  prism := A
  structureMap := 𝟙 A
  point := RingHom.id _
  point_comp_algebraMap := by simp

variable {A}

/-- For `R = A ⧸ I`, the map `R → B ⧸ J` of an object is the reduction of its structure map. -/
theorem point_eq (X : RelativePrismCat A (A.obj ⧸ A.obj.prism.ideal)) :
    X.point = Prism.Hom.reductionMap X.structureMap.hom :=
  RingHom.ext X.point_algebraMap

variable (A)

/-- For `R = A ⧸ I` the object `(A, id, id)` is initial. -/
def isInitialBase : Limits.IsInitial (base A) :=
  .ofUniqueHom
    -- The prism of `base A` is `A` and its structure map is `𝟙 A`, by definition.
    (fun X ↦
      { hom := X.structureMap
        structureMap_comp := Category.id_comp X.structureMap
        reductionMap_comp_point := (RingHom.comp_id _).trans X.point_eq.symm })
    fun _ f ↦ hom_ext ((Category.id_comp f.hom).symm.trans f.structureMap_comp)

/-- **For `R = A ⧸ I` the object `(A, id, id)` is final in the site `((A ⧸ I)/A)_Δ`.** -/
def isTerminalOpBase : Limits.IsTerminal (op (base A)) :=
  Limits.terminalOpOfInitial (isInitialBase A)

/-- For `R = A ⧸ I`, the map from `R` is no additional datum: the category of bounded prisms over
`(A, I)` with a map from `A ⧸ I` is the category of bounded prisms under `(A, I)`. -/
instance isEquivalence_toUnder :
    (toUnder A (A.obj ⧸ A.obj.prism.ideal)).IsEquivalence where
  full :=
    { map_surjective {X Y} g := by
        let k : X.prism ⟶ Y.prism := g.right
        -- The structure map of `(toUnder A _).obj X` is `X.structureMap` by definition.
        have hk : X.structureMap ≫ k = Y.structureMap := Under.w g
        refine ⟨{ hom := k
                  structureMap_comp := hk
                  reductionMap_comp_point := by
                    rw [X.point_eq, Y.point_eq, ← hk, ObjectProperty.FullSubcategory.comp_hom,
                      PrismCat.reductionMap_comp] }, ?_⟩
        ext
        simp [k] }
  essSurj :=
    { mem_essImage Y :=
        -- The structure map of the pushforward of `base A` along `Y.hom` is `𝟙 A ≫ Y.hom`.
        ⟨(base A).pushforward Y.hom, ⟨Under.isoMk (Iso.refl _)
          ((Category.comp_id _).trans (Category.id_comp Y.hom))⟩⟩ }

end Base

section Presheaf

variable (A R)

/-- The **structure presheaf** `O(B, J) = B` on the relative prismatic site `(R/A)_Δ`, a presheaf of
`A`-algebras. -/
@[expose] def structurePresheaf : ((RelativePrismCat A R)ᵒᵖ)ᵒᵖ ⥤ CommAlgCat.{u} A.obj where
  obj X :=
    let := (Prism.Hom.toRingHom X.unop.unop.structureMap.hom).toAlgebra
    CommAlgCat.of A.obj X.unop.unop.prism.obj
  map {X Y} f :=
    let := (Prism.Hom.toRingHom X.unop.unop.structureMap.hom).toAlgebra
    let := (Prism.Hom.toRingHom Y.unop.unop.structureMap.hom).toAlgebra
    CommAlgCat.ofHom
      { Prism.Hom.toRingHom f.unop.unop.hom.hom with
        commutes' := DFunLike.congr_fun (toRingHom_comp_structureMap f.unop.unop) }

/-- The **reduced structure presheaf** `Ō(B, J) = B ⧸ J = B ⧸ I B` on the relative prismatic site
`(R/A)_Δ`, a presheaf of `R`-algebras. -/
@[expose] def reducedStructurePresheaf : ((RelativePrismCat A R)ᵒᵖ)ᵒᵖ ⥤ CommAlgCat.{u} R where
  obj X :=
    let := X.unop.unop.point.toAlgebra
    CommAlgCat.of R (X.unop.unop.prism.obj ⧸ X.unop.unop.prism.obj.prism.ideal)
  map {X Y} f :=
    let := X.unop.unop.point.toAlgebra
    let := Y.unop.unop.point.toAlgebra
    CommAlgCat.ofHom
      { Prism.Hom.reductionMap f.unop.unop.hom.hom with
        commutes' := reductionMap_point_apply f.unop.unop }

/-- The ring underlying `O` is the structure presheaf of the site of bounded prisms. -/
theorem structurePresheaf_comp_forget₂ :
    structurePresheaf A R ⋙ forget₂ (CommAlgCat.{u} A.obj) CommRingCat =
      (forget A R).op.op ⋙ BoundedPrismCat.structurePresheaf p :=
  rfl

/-- The ring underlying `Ō` is the reduced structure presheaf of the site of bounded prisms. -/
theorem reducedStructurePresheaf_comp_forget₂ :
    reducedStructurePresheaf A R ⋙ forget₂ (CommAlgCat.{u} R) CommRingCat =
      (forget A R).op.op ⋙ BoundedPrismCat.reducedStructurePresheaf p :=
  rfl

/-- The quotient maps `B → B ⧸ J`, as a map `O → Ō` of presheaves of rings on `(R/A)_Δ`: the
restriction of `TauCeti.BoundedPrismCat.structurePresheafToReduced`. -/
def structurePresheafToReduced :
    structurePresheaf A R ⋙ forget₂ (CommAlgCat.{u} A.obj) CommRingCat ⟶
      reducedStructurePresheaf A R ⋙ forget₂ (CommAlgCat.{u} R) CommRingCat :=
  eqToHom (structurePresheaf_comp_forget₂ A R) ≫
    Functor.whiskerLeft (forget A R).op.op (BoundedPrismCat.structurePresheafToReduced p) ≫
      eqToHom (reducedStructurePresheaf_comp_forget₂ A R).symm

variable {A R}

/-- The component of `O → Ō` at `(B, J)` is the quotient map `B → B ⧸ J`. -/
@[simp]
theorem structurePresheafToReduced_app (X : ((RelativePrismCat A R)ᵒᵖ)ᵒᵖ) :
    (structurePresheafToReduced A R).app X =
      CommRingCat.ofHom (Ideal.Quotient.mk X.unop.unop.prism.obj.prism.ideal) := by
  simp only [structurePresheafToReduced, NatTrans.comp_app, eqToHom_app, Functor.whiskerLeft_app,
    BoundedPrismCat.structurePresheafToReduced_app]
  -- the composites with `forget₂` have the values of `O` and `Ō` as objects by definition
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The ring underlying `O(B, J)` is `B`. -/
@[simp]
theorem coe_structurePresheaf_obj (X : ((RelativePrismCat A R)ᵒᵖ)ᵒᵖ) :
    ((structurePresheaf A R).obj X : Type u) = X.unop.unop.prism.obj :=
  (rfl)

/-- The ring underlying `Ō(B, J)` is `B ⧸ J`. -/
@[simp]
theorem coe_reducedStructurePresheaf_obj (X : ((RelativePrismCat A R)ᵒᵖ)ᵒᵖ) :
    ((reducedStructurePresheaf A R).obj X : Type u) =
      (X.unop.unop.prism.obj ⧸ X.unop.unop.prism.obj.prism.ideal) :=
  (rfl)

/-- The restriction maps of `O` are the ring homomorphisms underlying the maps of prisms. -/
@[simp]
theorem structurePresheaf_map_hom_apply {X Y : ((RelativePrismCat A R)ᵒᵖ)ᵒᵖ} (f : X ⟶ Y)
    (x : (structurePresheaf A R).obj X) :
    ((structurePresheaf A R).map f).hom x = Prism.Hom.toRingHom f.unop.unop.hom.hom x :=
  rfl

/-- The restriction maps of `Ō` are the maps `B ⧸ J → C ⧸ K` induced by the maps of prisms. -/
@[simp]
theorem reducedStructurePresheaf_map_hom_apply {X Y : ((RelativePrismCat A R)ᵒᵖ)ᵒᵖ} (f : X ⟶ Y)
    (x : (reducedStructurePresheaf A R).obj X) :
    ((reducedStructurePresheaf A R).map f).hom x =
      Prism.Hom.reductionMap f.unop.unop.hom.hom x :=
  rfl

/-- The structure homomorphism `A → O(B, J) = B` is the structure map of the object. -/
@[simp]
theorem algebraMap_structurePresheaf_obj (X : ((RelativePrismCat A R)ᵒᵖ)ᵒᵖ) :
    algebraMap A.obj ((structurePresheaf A R).obj X) =
      Prism.Hom.toRingHom X.unop.unop.structureMap.hom :=
  rfl

/-- The structure homomorphism `R → Ō(B, J) = B ⧸ J` is the map from `R` of the object. -/
@[simp]
theorem algebraMap_reducedStructurePresheaf_obj (X : ((RelativePrismCat A R)ᵒᵖ)ᵒᵖ) :
    algebraMap R ((reducedStructurePresheaf A R).obj X) = X.unop.unop.point :=
  rfl

variable {S : Type v'} [CommRing S] [Algebra (A.obj ⧸ A.obj.prism.ideal) S]
  (φ : R →ₐ[A.obj ⧸ A.obj.prism.ideal] S)

/-- Restriction `(S/A)_Δ → (R/A)_Δ` carries the structure presheaf `O` of `(R/A)_Δ` to the one of
`(S/A)_Δ`. -/
theorem restrict_comp_structurePresheaf :
    (restrict φ).op.op ⋙ structurePresheaf A R = structurePresheaf A S :=
  rfl

/-- Restriction `(S/A)_Δ → (R/A)_Δ` carries the presheaf of rings `Ō` of `(R/A)_Δ` to the one of
`(S/A)_Δ`. The `R`-algebra structures are compared by
`TauCeti.RelativePrismCat.algebraMap_restrict_reducedStructurePresheaf`. -/
theorem restrict_comp_reducedStructurePresheaf_comp_forget₂ :
    (restrict φ).op.op ⋙ reducedStructurePresheaf A R ⋙ forget₂ (CommAlgCat.{u} R) CommRingCat =
      reducedStructurePresheaf A S ⋙ forget₂ (CommAlgCat.{u} S) CommRingCat :=
  rfl

/-- After restriction along `φ : R → S`, the `R`-algebra structure of `Ō` is the `S`-algebra
structure composed with `φ`. -/
theorem algebraMap_restrict_reducedStructurePresheaf (X : ((RelativePrismCat A S)ᵒᵖ)ᵒᵖ) :
    algebraMap R ((reducedStructurePresheaf A R).obj ((restrict φ).op.op.obj X)) =
      (algebraMap S ((reducedStructurePresheaf A S).obj X)).comp φ :=
  rfl

end Presheaf

end RelativePrismCat

end TauCeti
