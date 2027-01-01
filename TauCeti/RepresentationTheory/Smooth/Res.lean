/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Rep.Res
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.RepresentationTheory.Smooth.Abelian
public import TauCeti.RepresentationTheory.Smooth.Category
import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup

/-!
# Restriction of smooth representations

Let `φ : H →ₜ* G` be a continuous homomorphism of topological groups. Restricting a
representation of `G` along `φ` keeps its module and lets `h : H` act by `φ h`. The stabilizer of
a vector for the restricted action is the preimage under `φ` of its stabilizer for `G`, so it is
open when `G` acts smoothly (`Representation.IsSmooth.comp`). Hence Mathlib's restriction functor
`Rep.resFunctor φ` restricts to a functor
`SmoothRep.resFunctor A φ : SmoothRep A G ⥤ SmoothRep A H`, which leaves underlying modules and
linear maps unchanged.

Along an isomorphism of topological groups `φ : H ≃ₜ* G`, restriction along `φ` and along
`φ.symm` are mutually inverse, so `SmoothRep A G` and `SmoothRep A H` are equivalent
(`SmoothRep.resEquiv A φ`). For `H = Gᵐᵒᵖ` a smooth representation of `H` is a smooth right
representation of `G`, so an anti-automorphism of `G`, such as matrix transpose on a general
linear group, converts smooth left representations into smooth right ones.

## Main definitions

* `TauCeti.SmoothRep.resFunctor A φ`: restriction `SmoothRep A G ⥤ SmoothRep A H` along a
  continuous homomorphism `φ : H →ₜ* G`.
* `TauCeti.SmoothRep.resEquiv A φ`: the equivalence `SmoothRep A G ≌ SmoothRep A H` given by
  restriction along an isomorphism of topological groups `φ : H ≃ₜ* G`; its inverse is
  restriction along `φ.symm`.
* `TauCeti.SmoothRep.resFunctorIdIso A G`: restriction along the identity is the identity functor.
* `TauCeti.SmoothRep.resFunctorCompIso A φ ψ`: restriction in two steps is restriction along the
  composite homomorphism.
* `TauCeti.SmoothRep.resFunctorCongr A h`: restriction along equal homomorphisms.
* `TauCeti.SmoothRep.resFunctorCompSymmIso A φ e`: for an isomorphism `e`, restriction along
  `φ.comp e` and then along `e.symm` is restriction along `φ`.

## Main results

* `TauCeti.SmoothRep.resFunctor_comp_ι`: restriction commutes with the inclusion into `Rep`.
* `TauCeti.SmoothRep.resFunctor_obj_obj`, `TauCeti.SmoothRep.resFunctor_map_hom`: on objects and
  morphisms, restriction is Mathlib's `Rep.res` and `Rep.resMap`.
* `TauCeti.SmoothRep.resFunctor_obj_obj_ρ_apply`: in the restriction, `h` acts by `φ h`.
* `Representation.instIsSmoothCompSubgroupOfEquivOfLeSymm`: for subgroups `K ≤ H`, a smooth
  representation of `K.subgroupOf H` is smooth as a representation of `K`.
* `TauCeti.SmoothRep.full_resFunctor`: restriction along a surjective homomorphism is full.
  Restriction along any homomorphism is faithful (`TauCeti.SmoothRep.faithful_resFunctor`).
-/

@[expose] public section

open CategoryTheory Representation

universe w u v₁ v₂

namespace Representation

/-- For subgroups `K ≤ H` of `G`, a smooth representation of `K`, seen as the subgroup
`K.subgroupOf H` of `H`, is smooth as a representation of the subgroup `K` of `G`. -/
instance instIsSmoothCompSubgroupOfEquivOfLeSymm {A G V : Type*} [Semiring A] [Group G]
    [TopologicalSpace G] [AddCommMonoid V] [Module A V] {H K : Subgroup G}
    (σ : Representation A (K.subgroupOf H) V) [IsSmooth σ] (hKH : K ≤ H) :
    IsSmooth (σ.comp (Subgroup.subgroupOfEquivOfLe hKH).symm.toMonoidHom) :=
  .comp (Subgroup.subgroupOfContinuousMulEquivOfLe hKH).symm.continuous

end Representation

namespace TauCeti

namespace SmoothRep

variable (A : Type u) [Semiring A] {G : Type v₁} {H : Type v₂} [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H]

/-- **Restriction of smooth representations** along a continuous homomorphism `φ : H →ₜ* G`: the
representation of `G` on `V` becomes the representation `h ↦ ρ (φ h)` of `H` on the same module,
and an intertwining map is kept as it is. The result is smooth because stabilizers pull back to
open subgroups along the continuous `φ`. -/
def resFunctor (φ : H →ₜ* G) : SmoothRep.{w} A G ⥤ SmoothRep.{w} A H :=
  ObjectProperty.lift _ (ι A G ⋙ Rep.resFunctor (φ : H →* G))
    fun V ↦ IsSmooth.comp (ρ := V.obj.ρ) φ.continuous

variable {A}

/-- The representation underlying a restriction is Mathlib's `Rep.res`. -/
@[simp]
theorem resFunctor_obj_obj (φ : H →ₜ* G) (V : SmoothRep.{w} A G) :
    ((resFunctor A φ).obj V).obj = Rep.res (φ : H →* G) V.obj :=
  rfl

/-- In the restriction along `φ`, the element `h` acts by `φ h`. Not a simp lemma, since
`resFunctor_obj_obj` and `Rep.res_obj_ρ` already simplify the left side; it is the rewrite to use
for the action of a restriction. -/
theorem resFunctor_obj_obj_ρ_apply (φ : H →ₜ* G) (V : SmoothRep.{w} A G) (h : H) :
    ((resFunctor A φ).obj V).obj.ρ h = V.obj.ρ (φ h) :=
  Rep.coe_res_obj_ρ' (φ : H →* G) V.obj h

/-- The intertwining map underlying a restricted morphism is Mathlib's `Rep.resMap`: the same
linear map. -/
@[simp]
theorem resFunctor_map_hom (φ : H →ₜ* G) {V W : SmoothRep.{w} A G} (f : V ⟶ W) :
    ((resFunctor A φ).map f).hom = Rep.resMap (φ : H →* G) f.hom :=
  rfl

/-- A restricted morphism has the same values as the morphism. Not a simp lemma, since
`resFunctor_map_hom` and `Rep.resMap_hom_apply` already simplify the left side; it is the rewrite to
use for the values of a restricted morphism. -/
theorem resFunctor_map_hom_hom_apply (φ : H →ₜ* G) {V W : SmoothRep.{w} A G} (f : V ⟶ W)
    (v : V.obj) : ((resFunctor A φ).map f).hom.hom v = f.hom.hom v :=
  congr(($(resFunctor_map_hom φ f)).hom v).trans (Rep.resMap_hom_apply (φ : H →* G) f.hom v)

variable (A) in
/-- Restricting smooth representations and then forgetting smoothness is restriction in `Rep`. -/
theorem resFunctor_comp_ι (φ : H →ₜ* G) :
    resFunctor.{w} A φ ⋙ ι A H = ι A G ⋙ Rep.resFunctor (φ : H →* G) :=
  rfl

/-- Restriction of smooth representations is faithful, since it does not change linear maps. -/
instance faithful_resFunctor (φ : H →ₜ* G) : (resFunctor.{w} A φ).Faithful :=
  have : (resFunctor.{w} A φ ⋙ ι A H).Faithful := by
    rw [resFunctor_comp_ι]
    infer_instance
  Functor.Faithful.of_comp _ (ι A H)

/-- Restriction of smooth representations along a surjective homomorphism is full: a linear map that
commutes with the action of `H` commutes with the action of `G`. -/
theorem full_resFunctor (φ : H →ₜ* G) (hφ : Function.Surjective φ) :
    (resFunctor.{w} A φ).Full :=
  have : (resFunctor.{w} A φ ⋙ ι A H).Full := by
    have := Rep.full_res (k := A) (f := (φ : H →* G)) hφ
    rw [resFunctor_comp_ι]
    infer_instance
  Functor.Full.of_comp_faithful _ (ι A H)

variable (A) in
/-- **Restriction along an isomorphism of topological groups is an equivalence.** For
`φ : H ≃ₜ* G`, restriction along `φ` is an equivalence `SmoothRep A G ≌ SmoothRep A H` whose
inverse is restriction along `φ.symm`. The unit and counit are identities on the underlying
modules. -/
@[simps! functor inverse]
def resEquiv (φ : H ≃ₜ* G) : SmoothRep.{w} A G ≌ SmoothRep.{w} A H where
  functor := resFunctor A φ.toContinuousMonoidHom
  inverse := resFunctor A φ.symm.toContinuousMonoidHom
  -- The components are identities of the underlying modules, and restriction keeps linear maps,
  -- so naturality and the triangle identity hold by definition.
  unitIso := NatIso.ofComponents
    (fun V ↦ mkIso (LinearEquiv.refl A V.obj.V) fun g ↦ by
      -- Both sides act on the same module `V`, by `ρ g` and by `ρ (φ (φ.symm g))`.
      ext v
      exact congr(V.obj.ρ $((φ.apply_symm_apply g).symm) v))
    fun _ ↦ rfl
  counitIso := NatIso.ofComponents
    (fun V ↦ mkIso (LinearEquiv.refl A V.obj.V) fun h ↦ by
      -- Both sides act on the same module `V`, by `ρ (φ.symm (φ h))` and by `ρ h`.
      ext v
      exact congr(V.obj.ρ $(φ.symm_apply_apply h) v))
    fun _ ↦ rfl
  functor_unitIso_comp _ := rfl

/-- The unit of `resEquiv` is the identity on the underlying module. -/
theorem resEquiv_unitIso_hom_app_hom_hom_apply (φ : H ≃ₜ* G) (V : SmoothRep.{w} A G)
    (v : V.obj.V) : ((resEquiv A φ).unitIso.hom.app V).hom.hom v = v :=
  rfl

/-- The inverse of the unit of `resEquiv` is the identity on the underlying module. -/
theorem resEquiv_unitIso_inv_app_hom_hom_apply (φ : H ≃ₜ* G) (V : SmoothRep.{w} A G)
    (v : V.obj.V) : ((resEquiv A φ).unitIso.inv.app V).hom.hom v = v :=
  rfl

/-- The counit of `resEquiv` is the identity on the underlying module. -/
theorem resEquiv_counitIso_hom_app_hom_hom_apply (φ : H ≃ₜ* G) (V : SmoothRep.{w} A H)
    (v : V.obj.V) : ((resEquiv A φ).counitIso.hom.app V).hom.hom v = v :=
  rfl

variable (A) {K : Type*} [Group K] [TopologicalSpace K]

/-- **Restriction along the identity** is the identity functor. The components are identities of the
underlying modules. -/
@[no_expose] def resFunctorIdIso (G : Type*) [Group G] [TopologicalSpace G] :
    resFunctor.{w} A (.id G) ≅ 𝟭 (SmoothRep.{w} A G) :=
  NatIso.ofComponents
    (fun V ↦ mkIso (LinearEquiv.refl A V.obj.V) fun g ↦ by
      -- Both sides act on the same module `V`, by `ρ g`.
      ext v
      rfl)
    fun _ ↦ rfl

/-- The isomorphism `resFunctorIdIso` is the identity on the underlying module. This is a `simp↓`
lemma because `simp` rewrites the functor object in the type of its left-hand side. -/
@[simp↓]
theorem resFunctorIdIso_hom_app_hom_hom_apply (V : SmoothRep.{w} A G) (v : V.obj.V) :
    ((resFunctorIdIso A G).hom.app V).hom.hom v = v :=
  (rfl)

/-- The inverse of `resFunctorIdIso` is the identity on the underlying module. -/
@[simp↓]
theorem resFunctorIdIso_inv_app_hom_hom_apply (V : SmoothRep.{w} A G) (v : V.obj.V) :
    ((resFunctorIdIso A G).inv.app V).hom.hom v = v :=
  (rfl)

/-- **Restriction in two steps.** Restriction along `φ : H →ₜ* G` followed by restriction along
`ψ : K →ₜ* H` is restriction along `φ.comp ψ`. The components are identities of the underlying
modules. -/
def resFunctorCompIso (φ : H →ₜ* G) (ψ : K →ₜ* H) :
    resFunctor.{w} A φ ⋙ resFunctor.{w} A ψ ≅ resFunctor.{w} A (φ.comp ψ) :=
  NatIso.ofComponents
    (fun V ↦ mkIso (LinearEquiv.refl A V.obj.V) fun k ↦ by
      -- Both sides act on the same module `V`, by `ρ (φ (ψ k))`.
      ext v
      rfl)
    fun _ ↦ rfl

/-- The isomorphism `resFunctorCompIso` is the identity on the underlying module. -/
theorem resFunctorCompIso_hom_app_hom_hom_apply (φ : H →ₜ* G) (ψ : K →ₜ* H)
    (V : SmoothRep.{w} A G) (v : V.obj.V) :
    ((resFunctorCompIso A φ ψ).hom.app V).hom.hom v = v :=
  rfl

/-- The inverse of `resFunctorCompIso` is the identity on the underlying module. -/
theorem resFunctorCompIso_inv_app_hom_hom_apply (φ : H →ₜ* G) (ψ : K →ₜ* H)
    (V : SmoothRep.{w} A G) (v : V.obj.V) :
    ((resFunctorCompIso A φ ψ).inv.app V).hom.hom v = v :=
  rfl

/-- Restrictions along equal homomorphisms are isomorphic. The components are identities of the
underlying modules. -/
@[no_expose] def resFunctorCongr {φ ψ : H →ₜ* G} (h : φ = ψ) :
    resFunctor.{w} A φ ≅ resFunctor.{w} A ψ :=
  NatIso.ofComponents (fun V ↦ mkIso (LinearEquiv.refl A V.obj.V) fun x ↦ by subst h; rfl)
    fun _ ↦ rfl

/-- The isomorphism `resFunctorCongr` is the identity on the underlying module. -/
theorem resFunctorCongr_hom_app_hom_hom_apply {φ ψ : H →ₜ* G} (h : φ = ψ)
    (V : SmoothRep.{w} A G) (v : V.obj.V) :
    ((resFunctorCongr A h).hom.app V).hom.hom v = v :=
  (rfl)

/-- The inverse of `resFunctorCongr` is the identity on the underlying module. -/
theorem resFunctorCongr_inv_app_hom_hom_apply {φ ψ : H →ₜ* G} (h : φ = ψ)
    (V : SmoothRep.{w} A G) (v : V.obj.V) :
    ((resFunctorCongr A h).inv.app V).hom.hom v = v :=
  (rfl)

/-- **Restriction along an isomorphism cancels with restriction along its inverse.** For an
isomorphism `e : K ≃ₜ* H` of topological groups, restriction along `φ.comp e` followed by
restriction along `e.symm` is restriction along `φ : H →ₜ* G`. -/
@[no_expose] def resFunctorCompSymmIso (φ : H →ₜ* G) (e : K ≃ₜ* H) :
    resFunctor.{w} A (φ.comp e.toContinuousMonoidHom) ⋙
        resFunctor.{w} A e.symm.toContinuousMonoidHom ≅ resFunctor.{w} A φ :=
  Iso.compInverseIso (H := resEquiv A e) (resFunctorCompIso A φ e.toContinuousMonoidHom).symm

/-- The isomorphism `resFunctorCompSymmIso` is the identity on the underlying module. -/
theorem resFunctorCompSymmIso_hom_app_hom_hom_apply (φ : H →ₜ* G) (e : K ≃ₜ* H)
    (V : SmoothRep.{w} A G) (v : V.obj.V) :
    ((resFunctorCompSymmIso A φ e).hom.app V).hom.hom v = v :=
  (rfl)

/-- The inverse of `resFunctorCompSymmIso` is the identity on the underlying module. -/
theorem resFunctorCompSymmIso_inv_app_hom_hom_apply (φ : H →ₜ* G) (e : K ≃ₜ* H)
    (V : SmoothRep.{w} A G) (v : V.obj.V) :
    ((resFunctorCompSymmIso A φ e).inv.app V).hom.hom v = v :=
  (rfl)

/-- **Restriction preserves epimorphisms**, since it does not change the underlying linear map.
Separately continuous multiplication on `G` makes the epimorphisms of `SmoothRep A G`
surjective; nothing is needed of the multiplication of `H`. -/
instance preservesEpimorphisms_resFunctor {A : Type u} [Ring A] [SeparatelyContinuousMul G]
    (φ : H →ₜ* G) : (resFunctor.{w} A φ).PreservesEpimorphisms :=
  have : (resFunctor.{w} A φ ⋙ ι A H).PreservesEpimorphisms := by
    rw [resFunctor_comp_ι]
    infer_instance
  Functor.preservesEpimorphisms_of_preserves_of_reflects _ (ι A H)

end SmoothRep

end TauCeti
