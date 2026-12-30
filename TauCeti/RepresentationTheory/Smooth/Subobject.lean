/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Subobject.NoetherianObject
public import Mathlib.RepresentationTheory.Subrepresentation
public import TauCeti.RepresentationTheory.Smooth.Category
import TauCeti.CategoryTheory.Subobject.Equivalence
import TauCeti.RepresentationTheory.Smooth.Abelian
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Subobjects of smooth representations and Noetherian objects

A subrepresentation of a smooth representation is smooth. So the categorical subobjects of an object
`V` of `SmoothRep A G` correspond to the subrepresentations of `V`, that is, to the submodules of
`V` over the group algebra `A[G]`. In particular `V` is a Noetherian object of `SmoothRep A G`
exactly when it is a Noetherian `A[G]`-module; every subrepresentation of `V` is then finitely
generated.

No hypothesis on the topology of `G` is needed. In particular the category `SmoothRep A G` need not
be abelian.

## Main definitions

* `TauCeti.SmoothRep.subrepresentationInclusion`: the inclusion of a subrepresentation, as a
  monomorphism of smooth representations.
* `TauCeti.SmoothRep.subobjectOrderIso`: the order isomorphism between subrepresentations and
  subobjects.

## Main results

* `TauCeti.SmoothRep.isNoetherianObject_iff_isNoetherian_asModule`: the Noetherian objects of
  `SmoothRep A G` are the smooth representations that are Noetherian over `A[G]`.
* `TauCeti.SmoothRep.isNoetherianObject_of_isNoetherian`: a smooth representation on a Noetherian
  `A`-module is a Noetherian object.
-/

public section

open CategoryTheory Representation
open scoped MonoidAlgebra

universe u v w

namespace TauCeti.SmoothRep

variable {G : Type v} [Group G] [TopologicalSpace G]

section Ring

variable {A : Type u} [Ring A]

/-- The inclusion of a subrepresentation `W` of a smooth representation `V`, as a morphism of smooth
representations. -/
def subrepresentationInclusion (V : SmoothRep.{w} A G) (W : Subrepresentation V.obj.ρ) :
    SmoothRep.of W.toRepresentation ⟶ V :=
  ObjectProperty.homMk (Rep.ofHom W.subtype)

/-- The inclusion of a subrepresentation does not change vectors. -/
theorem subrepresentationInclusion_hom_hom_apply (V : SmoothRep.{w} A G)
    (W : Subrepresentation V.obj.ρ) (x : W.toSubmodule) :
    (subrepresentationInclusion V W).hom.hom x = x :=
  congr($W.coe_subtype x)

instance mono_subrepresentationInclusion (V : SmoothRep.{w} A G)
    (W : Subrepresentation V.obj.ρ) : Mono (subrepresentationInclusion V W) :=
  (mono_iff_injective _).2 W.subtype_injective

/-- A subobject of a smooth representation is represented by the inclusion of the range of its
arrow. -/
theorem mk_subrepresentationInclusion_range (V : SmoothRep.{w} A G) (S : Subobject V) :
    Subobject.mk (subrepresentationInclusion V S.arrow.hom.hom.range) = S := by
  let f := S.arrow.hom.hom
  let e : (S : SmoothRep A G) ≅ SmoothRep.of f.range.toRepresentation :=
    mkIso (LinearEquiv.ofInjective f.toLinearMap ((mono_iff_injective S.arrow).1 inferInstance))
      fun g ↦ LinearMap.ext fun x ↦ Subtype.ext (Rep.hom_comm_apply S.arrow.hom g x)
  refine (Subobject.eq_mk_of_comm _ e (hom_ext_apply fun x ↦ ?_)).symm
  exact subrepresentationInclusion_hom_hom_apply V f.range (e.hom.hom.hom x)

/-- **Subobjects of a smooth representation are its subrepresentations.** The subrepresentation `W`
of `V` corresponds to the subobject represented by its inclusion. The inverse sends a subobject to
the range of its arrow (`subobjectOrderIso_symm_apply`). -/
noncomputable def subobjectOrderIso (V : SmoothRep.{w} A G) :
    Subrepresentation V.obj.ρ ≃o Subobject V :=
  RelIso.ofSurjective
    (OrderEmbedding.ofMapLEIff (fun W ↦ Subobject.mk (subrepresentationInclusion V W))
      fun W W' ↦ by
        refine ⟨fun h x hx ↦ ?_, fun h ↦ Subobject.mk_le_mk_of_comm
          (ObjectProperty.homMk (Rep.ofHom (W.subtype.codRestrict W' fun x ↦
            h (congr($W.coe_subtype x) ▸ x.property)))) (hom_ext_apply fun x ↦ ?_)⟩
        · let k := Subobject.ofMkLEMk _ _ h
          have hk : (subrepresentationInclusion V W').hom.hom (k.hom.hom ⟨x, hx⟩) =
              (subrepresentationInclusion V W).hom.hom ⟨x, hx⟩ :=
            congr(($(Subobject.ofMkLEMk_comp h)).hom.hom ⟨x, hx⟩)
          rw [subrepresentationInclusion_hom_hom_apply,
            subrepresentationInclusion_hom_hom_apply] at hk
          exact (congrArg (· ∈ W'.toSubmodule) hk).mp (k.hom.hom ⟨x, hx⟩).property
        · exact (subrepresentationInclusion_hom_hom_apply V W' _).trans
            (W.subtype.codRestrict_apply_coe W' _ x))
    fun S ↦ ⟨S.arrow.hom.hom.range, mk_subrepresentationInclusion_range V S⟩

@[simp]
theorem subobjectOrderIso_apply (V : SmoothRep.{w} A G) (W : Subrepresentation V.obj.ρ) :
    subobjectOrderIso V W = Subobject.mk (subrepresentationInclusion V W) :=
  (rfl)

/-- The subrepresentation attached to a subobject is the range of its arrow. -/
theorem subobjectOrderIso_symm_apply (V : SmoothRep.{w} A G) (S : Subobject V) :
    (subobjectOrderIso V).symm S = S.arrow.hom.hom.range :=
  (OrderIso.symm_apply_eq _).2 (mk_subrepresentationInclusion_range V S).symm

end Ring

section CommRing

variable {A : Type u} [CommRing A]

/-- **The Noetherian objects of the category of smooth representations** are the smooth
representations that are Noetherian as modules over the group algebra. -/
theorem isNoetherianObject_iff_isNoetherian_asModule (V : SmoothRep.{w} A G) :
    IsNoetherianObject V ↔ IsNoetherian A[G] V.obj.ρ.asModule := by
  rw [isNoetherianObject_iff_of_orderIso ((subobjectOrderIso V).symm.trans
    Subrepresentation.subrepresentationSubmoduleOrderIso), isNoetherian_iff]

/-- A smooth representation on a Noetherian `A`-module is a Noetherian object of the category of
smooth representations. -/
theorem isNoetherianObject_of_isNoetherian (V : SmoothRep.{w} A G) [IsNoetherian A V.obj] :
    IsNoetherianObject V :=
  (isNoetherianObject_iff_isNoetherian_asModule V).2 <|
    have : IsNoetherian A V.obj.ρ.asModule := isNoetherian_of_linearEquiv V.obj.ρ.asModuleEquiv.symm
    isNoetherian_of_tower A this

end CommRing

end TauCeti.SmoothRep
