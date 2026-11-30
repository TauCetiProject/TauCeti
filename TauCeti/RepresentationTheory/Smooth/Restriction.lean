/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Abelian
import Mathlib.RepresentationTheory.Rep.Res

/-!
# Restriction of smooth representations along continuous homomorphisms

Let `A` be a semiring and `φ : H →* G` a continuous homomorphism of topological groups. Because
precomposing a representation with `φ` preserves open stabilizers (`Representation.IsSmooth.comp`),
Mathlib's restriction functor `Rep.resFunctor φ : Rep.{w} A G ⥤ Rep.{w} A H` lifts to a functor
`TauCeti.SmoothRep.resFunctor A φ hφ : SmoothRep.{w} A G ⥤ SmoothRep.{w} A H` commuting with the
inclusions into `Rep` (`TauCeti.SmoothRep.resFunctorCompιIso`).

Over any semiring `A`, `resFunctor` is additive (and `A`-linear when `A` is commutative). Over a
ring `A` when `G` has separately continuous multiplication, it preserves finite limits and finite
colimits (via `resFunctorCompιIso` and reflection along the fully faithful inclusion `SmoothRep.ι`),
and when `H` also has separately continuous multiplication it preserves homology, monomorphisms,
and epimorphisms.

## Main definitions

* `TauCeti.SmoothRep.resFunctor A φ hφ`: restriction `SmoothRep.{w} A G ⥤ SmoothRep.{w} A H`
  along a continuous homomorphism `φ : H →* G`.
* `TauCeti.SmoothRep.resFunctorCompιIso`: the canonical isomorphism
  `resFunctor A φ hφ ⋙ ι A H ≅ ι A G ⋙ Rep.resFunctor φ`.

## Main results

* `TauCeti.SmoothRep.resFunctor_obj_obj`, `TauCeti.SmoothRep.resFunctor_map_hom`: the object and
  morphism actions of `resFunctor`.
* `TauCeti.SmoothRep.preservesFiniteLimits_resFunctor`,
  `TauCeti.SmoothRep.preservesFiniteColimits_resFunctor`,
  `TauCeti.SmoothRep.preservesHomology_resFunctor`: exactness of smooth restriction along a
  continuous homomorphism.
-/

public section

open CategoryTheory Limits Representation

universe w u v₁ v₂

namespace TauCeti

namespace SmoothRep

section Semiring

variable (A : Type u) [Semiring A] {H : Type v₁} {G : Type v₂}
  [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G]

/-- Restriction of smooth representations along a continuous group homomorphism `φ : H →* G`. -/
noncomputable def resFunctor (φ : H →* G) (hφ : Continuous φ) :
    SmoothRep.{w} A G ⥤ SmoothRep.{w} A H :=
  ObjectProperty.lift _ (ι.{w} A G ⋙ _root_.Rep.resFunctor φ) fun V ↦ by
    change IsSmooth ((_root_.Rep.resFunctor φ).obj V.obj).ρ
    rw [_root_.Rep.res_obj_ρ]
    exact V.property.comp hφ

/-- Composing `SmoothRep.resFunctor` with the inclusion into `Rep` yields the ambient restriction
functor on `Rep`. -/
noncomputable def resFunctorCompιIso (φ : H →* G) (hφ : Continuous φ) :
    resFunctor.{w} A φ hφ ⋙ ι.{w} A H ≅ ι.{w} A G ⋙ _root_.Rep.resFunctor φ :=
  ObjectProperty.liftCompιIso _ _ _

variable {A}

@[simp]
theorem resFunctor_obj_obj (φ : H →* G) (hφ : Continuous φ) (V : SmoothRep.{w} A G) :
    ((resFunctor.{w} A φ hφ).obj V).obj = (_root_.Rep.resFunctor φ).obj V.obj := by
  rfl

@[simp]
theorem resFunctorCompιIso_hom_app (φ : H →* G) (hφ : Continuous φ) (V : SmoothRep.{w} A G) :
    (resFunctorCompιIso.{w} A φ hφ).hom.app V =
      eqToHom (resFunctor_obj_obj φ hφ V) := by
  rfl

@[simp]
theorem resFunctorCompιIso_inv_app (φ : H →* G) (hφ : Continuous φ) (V : SmoothRep.{w} A G) :
    (resFunctorCompιIso.{w} A φ hφ).inv.app V =
      eqToHom (resFunctor_obj_obj φ hφ V).symm := by
  rfl

@[simp]
theorem resFunctor_map_hom (φ : H →* G) (hφ : Continuous φ) {V W : SmoothRep.{w} A G}
    (f : V ⟶ W) :
    ((resFunctor.{w} A φ hφ).map f).hom =
      eqToHom (resFunctor_obj_obj φ hφ V) ≫ (_root_.Rep.resFunctor φ).map f.hom ≫
        eqToHom (resFunctor_obj_obj φ hφ W).symm := by
  rfl

instance instAdditive_resFunctor (φ : H →* G) (hφ : Continuous φ) :
    (resFunctor.{w} A φ hφ).Additive :=
  have : (resFunctor.{w} A φ hφ ⋙ ι.{w} A H).Additive :=
    Functor.additive_of_iso (resFunctorCompιIso.{w} A φ hφ).symm
  Functor.additive_of_comp_faithful (resFunctor.{w} A φ hφ) (ι.{w} A H)

end Semiring

section CommSemiring

variable {A : Type u} [CommSemiring A] {H : Type v₁} {G : Type v₂}
  [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G]

instance instLinear_resFunctor (φ : H →* G) (hφ : Continuous φ) :
    (resFunctor.{w} A φ hφ).Linear A where
  map_smul {_ _} f r := (ι.{w} A H).map_injective <| by
    have : (resFunctor.{w} A φ hφ ⋙ ι.{w} A H).Linear A :=
      Functor.linear_of_iso (R := A) (resFunctorCompιIso.{w} A φ hφ).symm
    rw [(ι.{w} A H).map_smul, ← Functor.comp_map,
      (resFunctor.{w} A φ hφ ⋙ ι.{w} A H).map_smul, Functor.comp_map]

end CommSemiring

section Exact

variable {A : Type u} [Ring A] {H : Type v₁} {G : Type v₂}
  [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G]

instance preservesFiniteLimits_resFunctor (φ : H →* G) (hφ : Continuous φ) :
    PreservesFiniteLimits (resFunctor.{w} A φ hφ) :=
  have : PreservesFiniteLimits (ι.{w} A G) := ObjectProperty.preservesFiniteLimits_ι _
  have : PreservesFiniteLimits (resFunctor.{w} A φ hφ ⋙ ι.{w} A H) :=
    preservesFiniteLimits_of_natIso (resFunctorCompιIso.{w} A φ hφ).symm
  preservesFiniteLimits_of_reflects_of_preserves (resFunctor.{w} A φ hφ) (ι.{w} A H)

instance preservesFiniteColimits_resFunctor (φ : H →* G) (hφ : Continuous φ) :
    PreservesFiniteColimits (resFunctor.{w} A φ hφ) :=
  have : PreservesFiniteColimits (ι.{w} A G) := ObjectProperty.preservesFiniteColimits_ι _
  have : PreservesFiniteColimits (resFunctor.{w} A φ hφ ⋙ ι.{w} A H) :=
    preservesFiniteColimits_of_natIso (resFunctorCompιIso.{w} A φ hφ).symm
  preservesFiniteColimits_of_reflects_of_preserves (resFunctor.{w} A φ hφ) (ι.{w} A H)

instance preservesHomology_resFunctor (φ : H →* G) (hφ : Continuous φ) :
    (resFunctor.{w} A φ hφ).PreservesHomology :=
  Functor.preservesHomologyOfExact _

instance preservesMonomorphisms_resFunctor (φ : H →* G) (hφ : Continuous φ) :
    (resFunctor.{w} A φ hφ).PreservesMonomorphisms :=
  inferInstance

instance preservesEpimorphisms_resFunctor (φ : H →* G) (hφ : Continuous φ) :
    (resFunctor.{w} A φ hφ).PreservesEpimorphisms :=
  inferInstance

end Exact

end SmoothRep

end TauCeti
