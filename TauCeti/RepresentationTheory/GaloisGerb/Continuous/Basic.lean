/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Subcategory
public import TauCeti.RepresentationTheory.GaloisGerb.Abelian
public import TauCeti.RepresentationTheory.Smooth.Abelian
import TauCeti.RepresentationTheory.GaloisGerb.MonoEpi

/-!
# Continuous representations of a topological gerb

Let the total group `E` of a gerb be a topological group. A gerb representation is continuous for
the discrete topology on its vector space if the stabilizer of each vector is open in `E`. Objects
are finite-dimensional, since `GerbRep` includes this condition. For the limit gerb `E_F` of a
number field `F` this is the category `Rep(E_F)` in Iakovenko's tensor equivalence
`Isoc_F ≅ Rep(E_F)`.

The semilinear structure plays no role in this condition: a gerb representation is continuous
exactly when its underlying additive group is a smooth representation of `E` over `ℤ`. So continuity
is the pullback of `TauCeti.SmoothRep.isSmoothProperty` along `GerbRep.forgetToRep`, and it is
closed under subobjects, quotients and finite products. Continuous representations therefore form
an abelian category.

## Main definitions

* `GroupExtension.GerbRep.forgetToRep`: the underlying additive group as a representation of `E`
  over `ℤ`.
* `GroupExtension.GerbRep.isContinuous`: the property that all stabilizers are open.
* `GroupExtension.ContinuousGerbRep`: the full subcategory of continuous representations.

The instances below are the closure properties. Mathlib's instance for full subcategories then finds
`Abelian (ContinuousGerbRep S rho)`.

## References

* S. Iakovenko, *Representations of the Kottwitz gerbes*, §5.3 and Proposition 5.2, for the category
  `Rep(E_F)` and the equivalence `Isoc_F ≅ Rep(E_F)`.
* R. Kottwitz, *B(G) for all local and global fields*, §2 and §10, for the gerbs and their limit.
-/

public section

open CategoryTheory CategoryTheory.Limits TauCeti
open scoped ZeroObject

namespace GroupExtension

universe f k x e v

variable {F : Type f} {K : Type k} {X : Type x} {E : Type e}
    [Field F] [Field K] [Algebra F K] [AddCommGroup X] [Group E]
    (S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K))
    [DecidableEq X] (rho : Representation ℤ (K ≃ₐ[F] K) X)

namespace GerbRep

/-- The underlying additive group of a gerb representation, as a representation of the total group
over `ℤ`. It forgets the scalar action of `K` and the grading. -/
@[expose] def forgetToRep : GerbRep.{f, k, x, e, v} S rho ⥤ Rep.{v} ℤ E where
  obj V := Rep.ofDistribMulAction ℤ E V.toEquivariant
  map {V W} f :=
    letI := MulSemiringAction.compHom K S.rightHom
    Rep.ofHom ⟨f.hom.hom.toAddMonoidHom.toIntLinearMap, fun g ↦ LinearMap.ext (f.hom.comm g)⟩

/-- The functor to representations over `ℤ` keeps the additive group and the action. -/
theorem forgetToRep_obj (V : GerbRep.{f, k, x, e, v} S rho) :
    (forgetToRep S rho).obj V = Rep.ofDistribMulAction ℤ E V.toEquivariant :=
  (rfl)

/-- The functor to representations over `ℤ` keeps the underlying function of a morphism. -/
@[simp]
theorem forgetToRep_map_hom_apply {V W : GerbRep.{f, k, x, e, v} S rho} (f : V ⟶ W)
    (v : V.toEquivariant) :
    letI := MulSemiringAction.compHom K S.rightHom
    ((forgetToRep S rho).map f).hom v = f.hom.hom v :=
  (rfl)

/-- The functor to representations over `ℤ` is additive. -/
instance : (forgetToRep.{f, k, x, e, v} S rho).Additive where

/-- The functor to representations over `ℤ` preserves monomorphisms. -/
instance : (forgetToRep.{f, k, x, e, v} S rho).PreservesMonomorphisms where
  preserves f _ := (Rep.mono_iff_injective _).2 ((mono_iff_injective f).1 inferInstance)

/-- The functor to representations over `ℤ` preserves epimorphisms. -/
instance : (forgetToRep.{f, k, x, e, v} S rho).PreservesEpimorphisms where
  preserves f _ := (Rep.epi_iff_surjective _).2 ((epi_iff_surjective f).1 inferInstance)

variable [TopologicalSpace E]

/-- A gerb representation is continuous for the discrete topology on the vector space: the
underlying representation of the total group over `ℤ` is smooth. -/
def isContinuous : ObjectProperty (GerbRep.{f, k, x, e, v} S rho) :=
  (SmoothRep.isSmoothProperty ℤ E).inverseImage (forgetToRep S rho)

variable {S rho}

/-- A gerb representation is continuous exactly when the stabilizer of each vector is open. -/
theorem isContinuous_iff {V : GerbRep.{f, k, x, e, v} S rho} :
    isContinuous S rho V ↔ ∀ v : V.toEquivariant, IsOpen (MulAction.stabilizer E v : Set E) :=
  Representation.isSmooth_iff (Representation.ofDistribMulAction ℤ E V.toEquivariant)

/-- Continuity passes to subobjects. -/
instance : (isContinuous.{f, k, x, e, v} S rho).IsClosedUnderSubobjects :=
  inferInstanceAs ((SmoothRep.isSmoothProperty ℤ E).inverseImage _).IsClosedUnderSubobjects

/-- Continuity passes to quotients. -/
instance [SeparatelyContinuousMul E] :
    (isContinuous.{f, k, x, e, v} S rho).IsClosedUnderQuotients :=
  inferInstanceAs ((SmoothRep.isSmoothProperty ℤ E).inverseImage _).IsClosedUnderQuotients

/-- The zero representation is continuous. -/
instance : (isContinuous.{f, k, x, e, v} S rho).ContainsZero :=
  inferInstanceAs ((SmoothRep.isSmoothProperty ℤ E).inverseImage _).ContainsZero

/-- Continuity passes to binary products. -/
instance : (isContinuous.{f, k, x, e, v} S rho).IsClosedUnderBinaryProducts :=
  inferInstanceAs ((SmoothRep.isSmoothProperty ℤ E).inverseImage _).IsClosedUnderBinaryProducts

/-- Continuity passes to finite products. -/
instance : (isContinuous.{f, k, x, e, v} S rho).IsClosedUnderFiniteProducts := .mk'

end GerbRep

variable [TopologicalSpace E]

/-- **Continuous gerb representations**, a full subcategory of all gerb representations. For the
limit gerb `E_F` of a number field `F` this is the category `Rep(E_F)` of Iakovenko's tensor
equivalence `Isoc_F ≅ Rep(E_F)` (*Representations of the Kottwitz gerbes*, Proposition 5.2). Objects
are finite-dimensional, since `GerbRep` includes this condition. The grading by the characters of
the band is a part of the object. -/
-- An abbreviation, so that instances of full subcategories are found, also the abelian structure.
abbrev ContinuousGerbRep := (GerbRep.isContinuous.{f, k, x, e, v} S rho).FullSubcategory

end GroupExtension
