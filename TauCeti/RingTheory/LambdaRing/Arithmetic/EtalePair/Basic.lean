/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.RingTheory.Etale.Basic
public import TauCeti.Algebra.Category.ArithmeticLambdaRingCat

/-!
# Étale algebras over perfectly covered `Λ`-rings

An object of the category `TauCeti.EtaleLambdaPair` is a pair `(A, R)` of a perfectly covered
`Λ`-ring `A` and an étale `A`-algebra `R`. A morphism `(A, R) ⟶ (A', R')` consists of a `Λ`-map
`f : A → A'` and a ring homomorphism `g : R → R'` which agree on `A`. The algebra `R` carries no
`Λ`-structure, and `g` is not required to be compatible with any operations on `R`. These pairs are
the inputs of the relative `q`-Witt and Habiro rings.

Sending a `Λ`-ring `A` to the pair `(A, A)` is fully faithful and left adjoint to the projection
`(A, R) ↦ A` (`TauCeti.EtaleLambdaPair.selfAdjunction`): a morphism `(A, A) ⟶ (A', R')` is a
`Λ`-map `A → A'`. Over `ℤ`, whose only `Λ`-structure has trivial Adams operations, a morphism
`(ℤ, R) ⟶ (A', R')` is a ring homomorphism `R → R'`
(`TauCeti.EtaleLambdaPair.homEquivOfInt`).

## Main definitions

* `TauCeti.EtaleLambdaPair`: the category of pairs, with object constructor `of`.
* `TauCeti.EtaleLambdaPair.baseFunctor`: the functor `(A, R) ↦ A` to perfectly covered `Λ`-rings.
* `TauCeti.EtaleLambdaPair.algFunctor`: the functor `(A, R) ↦ R` to commutative rings.
* `TauCeti.EtaleLambdaPair.structureMap`: the structure maps `A → R` as a natural transformation.
* `TauCeti.EtaleLambdaPair.isoMk`: isomorphisms of pairs from isomorphisms of both components.
* `TauCeti.EtaleLambdaPair.self`: the functor `A ↦ (A, A)`.
* `TauCeti.EtaleLambdaPair.fromSelf`: the natural morphism `(A, A) ⟶ (A, R)`.
* `TauCeti.EtaleLambdaPair.selfAdjunction`: the adjunction between `A ↦ (A, A)` and
  `(A, R) ↦ A`.
* `TauCeti.EtaleLambdaPair.homEquivOfInt`: morphisms out of pairs over `ℤ`.

## References

* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782v2, §2, p. 13, and
  Appendix A, Theorem A.1, p. 69.
-/

public section

noncomputable section

open CategoryTheory

universe u v

namespace TauCeti

/-- A pair of a perfectly covered `Λ`-ring and an étale algebra over it. -/
structure EtaleLambdaPair : Type (max (u + 1) (v + 1)) where
  /-- The base `Λ`-ring. -/
  base : ArithmeticLambdaRingCat.{u}
  /-- The base is perfectly covered: its Adams operations are faithfully flat. -/
  isPerfectlyCovered : base.lambda.IsPerfectlyCovered
  /-- The étale algebra. -/
  alg : Type v
  /-- The ring structure of the étale algebra. -/
  [commRing : CommRing alg]
  /-- The algebra structure over the base. -/
  [algebra : Algebra base alg]
  /-- The algebra is étale over the base. -/
  [etale : Algebra.Etale base alg]

namespace EtaleLambdaPair

attribute [instance] commRing algebra etale

/-- The base of a pair is torsion-free. -/
instance isTorsionFree_int_base (P : EtaleLambdaPair.{u, v}) : Module.IsTorsionFree ℤ P.base :=
  Module.isTorsionFree_int_iff_hasUniqueDiv.mpr P.isPerfectlyCovered.hasUniqueDiv

/-- The pair of a perfectly covered `Λ`-structure on `A` and an étale `A`-algebra `R`. -/
abbrev of {A : Type u} [CommRing A] {Λ : ArithmeticLambdaStructure A} (hΛ : Λ.IsPerfectlyCovered)
    (R : Type v) [CommRing R] [Algebra A R] [Algebra.Etale A R] : EtaleLambdaPair.{u, v} where
  base := .of Λ
  isPerfectlyCovered := hΛ
  alg := R
  -- The carrier of `.of Λ` is `A` by definition.
  algebra := ‹Algebra A R›
  etale := ‹Algebra.Etale A R›

/-- A morphism of pairs `(A, R) ⟶ (A', R')`: a `Λ`-map `A → A'` and a ring homomorphism `R → R'`
which agree on `A`. -/
@[ext]
structure Hom (P Q : EtaleLambdaPair.{u, v}) where
  /-- The `Λ`-map of the bases. -/
  base : P.base ⟶ Q.base
  /-- The ring homomorphism of the étale algebras. -/
  alg : P.alg →+* Q.alg
  /-- The two maps agree on the base. -/
  alg_algebraMap (a : P.base) :
    alg (algebraMap P.base P.alg a) = algebraMap Q.base Q.alg (base.hom a)

attribute [simp] Hom.alg_algebraMap

instance instCategory : Category EtaleLambdaPair.{u, v} where
  Hom := Hom
  id P := { base := 𝟙 P.base, alg := RingHom.id P.alg, alg_algebraMap := by simp }
  comp f g :=
    { base := f.base ≫ g.base
      alg := g.alg.comp f.alg
      alg_algebraMap := by simp }

variable {P Q Q' : EtaleLambdaPair.{u, v}}

/-- Morphisms of pairs are equal if both of their components are. -/
@[ext]
theorem hom_ext {f g : P ⟶ Q} (hbase : f.base = g.base) (halg : f.alg = g.alg) : f = g :=
  Hom.ext hbase halg

@[simp]
theorem id_base (P : EtaleLambdaPair.{u, v}) : (𝟙 P : P ⟶ P).base = 𝟙 P.base :=
  (rfl)

@[simp]
theorem id_alg (P : EtaleLambdaPair.{u, v}) : (𝟙 P : P ⟶ P).alg = RingHom.id P.alg :=
  (rfl)

@[simp]
theorem comp_base (f : P ⟶ Q) (g : Q ⟶ Q') : (f ≫ g).base = f.base ≫ g.base :=
  (rfl)

@[simp]
theorem comp_alg (f : P ⟶ Q) (g : Q ⟶ Q') : (f ≫ g).alg = g.alg.comp f.alg :=
  (rfl)

/-- The map of étale algebras is semilinear over the map of the bases. -/
theorem alg_smul (f : P ⟶ Q) (a : P.base) (r : P.alg) :
    f.alg (a • r) = f.base.hom a • f.alg r := by
  simp [Algebra.smul_def]

/-! ### The two projections -/

/-- The functor `(A, R) ↦ A` from pairs to perfectly covered `Λ`-rings. Composed with the inclusion
of the full subcategory it is the forgetful functor to `Λ`-rings. -/
@[expose, simps! obj_obj map_hom]
def baseFunctor : EtaleLambdaPair.{u, v} ⥤ PerfectlyCoveredLambdaRingCat.{u} :=
  ObjectProperty.lift _ { obj := base, map := Hom.base } isPerfectlyCovered

/-- The functor `(A, R) ↦ R` from pairs to commutative rings. -/
@[expose, simps]
def algFunctor : EtaleLambdaPair.{u, v} ⥤ CommRingCat.{v} where
  obj P := CommRingCat.of P.alg
  map f := CommRingCat.ofHom f.alg

/-- The structure maps `A → R` of the étale algebras, as a natural transformation. -/
def structureMap :
    baseFunctor.{u, u} ⋙ ArithmeticLambdaRingCat.isPerfectlyCovered.ι ⋙
      forget₂ ArithmeticLambdaRingCat CommRingCat ⟶ algFunctor where
  app P := CommRingCat.ofHom (algebraMap P.base P.alg)
  naturality _ _ f := by
    ext a
    -- By definition, the functor on the left sends `f` to the ring homomorphism of `f.base`.
    exact (f.alg_algebraMap a).symm

@[simp]
theorem structureMap_app (P : EtaleLambdaPair.{u, u}) :
    structureMap.app P = CommRingCat.ofHom (algebraMap P.base P.alg) :=
  (rfl)

/-! ### Isomorphisms -/

/-- An isomorphism of pairs from an isomorphism of the bases and a ring isomorphism of the étale
algebras which agree on the base. -/
def isoMk (e : P.base ≅ Q.base) (e' : P.alg ≃+* Q.alg)
    (h : ∀ a, e' (algebraMap P.base P.alg a) = algebraMap Q.base Q.alg (e.hom.hom a)) : P ≅ Q where
  hom := { base := e.hom, alg := e', alg_algebraMap := h }
  inv :=
    { base := e.inv
      alg := e'.symm
      alg_algebraMap a := by
        have ha : e.hom.hom (e.inv.hom a) = a := by simp
        simpa [ha] using congr(e'.symm $(h (e.inv.hom a))).symm }

section

variable (e : P.base ≅ Q.base) (e' : P.alg ≃+* Q.alg)
  (h : ∀ a, e' (algebraMap P.base P.alg a) = algebraMap Q.base Q.alg (e.hom.hom a))

@[simp]
theorem isoMk_hom_base : (isoMk e e' h).hom.base = e.hom :=
  (rfl)

@[simp]
theorem isoMk_hom_alg : (isoMk e e' h).hom.alg = e' :=
  (rfl)

@[simp]
theorem isoMk_inv_base : (isoMk e e' h).inv.base = e.inv :=
  (rfl)

@[simp]
theorem isoMk_inv_alg : (isoMk e e' h).inv.alg = e'.symm :=
  (rfl)

end

/-! ### The pairs `(A, A)` -/

/-- The functor `A ↦ (A, A)` from perfectly covered `Λ`-rings to pairs. -/
@[expose, simps obj_base obj_alg map_base]
def self : PerfectlyCoveredLambdaRingCat.{u} ⥤ EtaleLambdaPair.{u, u} where
  obj A := { base := A.obj, isPerfectlyCovered := A.property, alg := A.obj }
  -- By definition, `algebraMap` of a ring over itself is the identity.
  map f := { base := f.hom, alg := f.hom.hom, alg_algebraMap _ := rfl }

@[simp]
theorem self_map_alg_apply {A B : PerfectlyCoveredLambdaRingCat.{u}} (f : A ⟶ B) (a : A.obj) :
    (self.map f).alg a = f.hom.hom a :=
  (rfl)

/-- The functor `A ↦ (A, A)` is fully faithful: in a morphism `(A, A) ⟶ (A', A')` the second
component is determined by the first. -/
def selfFullyFaithful : self.{u}.FullyFaithful where
  preimage f := ⟨f.base⟩
  map_preimage f := by
    -- By definition, both components of `self.map g` are `g`, and `algebraMap` is the identity.
    ext a
    · rfl
    · exact (f.alg_algebraMap a).symm
  preimage_map _ := rfl

/-- The `Λ`-map given by a morphism `(A, A) ⟶ (A', A')` is its first component. -/
@[simp]
theorem selfFullyFaithful_preimage_hom {A B : PerfectlyCoveredLambdaRingCat.{u}}
    (f : self.obj A ⟶ self.obj B) : (selfFullyFaithful.preimage f).hom = f.base :=
  (rfl)

instance : self.{u}.Full := selfFullyFaithful.full

instance : self.{u}.Faithful := selfFullyFaithful.faithful

/-- The structure map `A → R` as a morphism of pairs `(A, A) ⟶ (A, R)`, naturally in `(A, R)`. -/
def fromSelf : baseFunctor ⋙ self.{u} ⟶ 𝟭 EtaleLambdaPair.{u, u} where
  app Q :=
    { base := 𝟙 Q.base
      alg := algebraMap Q.base Q.alg
      -- The structure map of `A` over itself is the identity.
      alg_algebraMap a := congrArg (algebraMap Q.base Q.alg)
        (congrFun (ArithmeticLambdaHom.coe_id (Λ := Q.base.lambda)) a).symm }
  -- By definition, both components of `(baseFunctor ⋙ self).map f` are `f.base`.
  naturality _ _ f := hom_ext ((Category.comp_id f.base).trans (Category.id_comp f.base).symm)
    (RingHom.ext fun a ↦ (f.alg_algebraMap a).symm)

@[simp]
theorem fromSelf_app_base (Q : EtaleLambdaPair.{u, u}) : (fromSelf.app Q).base = 𝟙 Q.base :=
  (rfl)

@[simp]
theorem fromSelf_app_alg (Q : EtaleLambdaPair.{u, u}) :
    (fromSelf.app Q).alg = algebraMap Q.base Q.alg :=
  (rfl)

/-- The functor `A ↦ (A, A)` is left adjoint to `(A, R) ↦ A`: a morphism `(A, A) ⟶ (A', R')` is a
`Λ`-map `A → A'`. The unit is the identity, and the counit `(A, A) ⟶ (A, R)` is given by the
structure map `A → R`. -/
def selfAdjunction : self.{u} ⊣ baseFunctor where
  unit := 𝟙 (𝟭 PerfectlyCoveredLambdaRingCat.{u})
  counit := fromSelf
  -- By definition, the functors send identities to identities, and the components of `fromSelf` are
  -- the identity and the structure map.
  left_triangle_components A := hom_ext (Category.id_comp (𝟙 A.obj))
    (RingHom.ext <| congrFun (ArithmeticLambdaHom.coe_id (Λ := A.obj.lambda)))
  right_triangle_components Q := ObjectProperty.hom_ext _ (Category.id_comp (𝟙 Q.base))

@[simp]
theorem selfAdjunction_unit :
    selfAdjunction.unit = 𝟙 (𝟭 PerfectlyCoveredLambdaRingCat.{u}) :=
  (rfl)

@[simp]
theorem selfAdjunction_counit : selfAdjunction.{u}.counit = fromSelf :=
  (rfl)

/-! ### Pairs over `ℤ` -/

/-- A morphism from a pair `(ℤ, R)` to a pair `(A', R')` is a ring homomorphism `R → R'`. -/
def homEquivOfInt (R : Type v) [CommRing R] [Algebra.Etale ℤ R] (Q : EtaleLambdaPair.{0, v}) :
    (of ArithmeticLambdaStructure.isPerfectlyCovered_int R ⟶ Q) ≃ (R →+* Q.alg) where
  toFun f := f.alg
  invFun g :=
    { base := ArithmeticLambdaRingCat.ofHom default
      alg := g
      -- There is only one ring homomorphism from `ℤ` to `Q.alg`.
      alg_algebraMap := RingHom.congr_fun <| Subsingleton.elim (g.comp (algebraMap ℤ R))
        ((algebraMap Q.base Q.alg).comp
          ((default : ArithmeticLambdaHom ArithmeticLambdaStructure.int Q.base.lambda) :
            ℤ →+* Q.base)) }
  left_inv _ := hom_ext (ArithmeticLambdaRingCat.hom_ext (Subsingleton.elim _ _)) rfl
  right_inv _ := rfl

@[simp]
theorem homEquivOfInt_apply (R : Type v) [CommRing R] [Algebra.Etale ℤ R]
    (Q : EtaleLambdaPair.{0, v})
    (f : of ArithmeticLambdaStructure.isPerfectlyCovered_int R ⟶ Q) :
    homEquivOfInt R Q f = f.alg :=
  (rfl)

@[simp]
theorem homEquivOfInt_symm_apply_alg (R : Type v) [CommRing R] [Algebra.Etale ℤ R]
    (Q : EtaleLambdaPair.{0, v}) (g : R →+* Q.alg) : ((homEquivOfInt R Q).symm g).alg = g :=
  (rfl)

end EtaleLambdaPair

end TauCeti
