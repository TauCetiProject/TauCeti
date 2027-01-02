/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Res
public import TauCeti.RepresentationTheory.Smooth.Twist
import TauCeti.RepresentationTheory.Invariants

/-!
# Twists and restriction of smooth representations

Let `φ : H →ₜ* G` be a continuous homomorphism and `χ` a smooth character of `G` with values in a
commutative semiring `A`. The restriction along `φ` of the twist `V ⊗ χ` is the twist of the
restriction of `V` by the character `χ ∘ φ` of `H`. Both are the module of `V` with `h` acting by
`χ(φ h) ρ(φ h)`.

## Main definitions

* `TauCeti.SmoothRep.twistCompResIso`: the natural isomorphism between the two functors. Its
  components are identities of the underlying modules.

## Main results

* `TauCeti.SmoothRep.twist_obj_resFunctor_obj_ρ_apply`,
  `TauCeti.SmoothRep.twist_map_resFunctor_map_hom_hom_apply`: the action on a twist of a
  restriction, and the twist of a restricted morphism.
* `TauCeti.SmoothRep.invariants_twist_obj_resFunctor_obj`: the invariants of a twist of a
  restriction under a subgroup on which the character is trivial.
-/

public section

open CategoryTheory Representation

namespace TauCeti.SmoothRep

universe w u v₁ v₂

variable (A : Type u) [CommSemiring A] {G : Type v₁} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] {H : Type v₂} [Group H] [TopologicalSpace H]
  [SeparatelyContinuousMul H]

omit [SeparatelyContinuousMul G] in
variable {A} in
/-- An element `h` of `H` acts on the twist by `ψ` of the restriction of `V` along `φ` by
`ψ h • ρ (φ h)`. -/
theorem twist_obj_resFunctor_obj_ρ_apply {ψ : H →* Aˣ} (hψ : IsSmoothCharacter ψ) (φ : H →ₜ* G)
    (V : SmoothRep.{w} A G) (h : H) (v : V.obj) :
    ((twist ψ hψ).obj ((resFunctor A φ).obj V)).obj.ρ h v = ψ h • V.obj.ρ (φ h) v :=
  (twist_obj_obj_ρ_apply ψ hψ ((resFunctor A φ).obj V) h v).trans <|
    congrArg (ψ h • ·) (LinearMap.congr_fun (resFunctor_obj_obj_ρ_apply φ V h) v)

omit [SeparatelyContinuousMul G] in
variable {A} in
/-- The twist of a restricted morphism is the same linear map. -/
theorem twist_map_resFunctor_map_hom_hom_apply {ψ : H →* Aˣ} (hψ : IsSmoothCharacter ψ)
    (φ : H →ₜ* G) {V W : SmoothRep.{w} A G} (f : V ⟶ W) (v : V.obj) :
    ((twist ψ hψ).map ((resFunctor A φ).map f)).hom.hom v = f.hom.hom v :=
  (twist_map_hom_hom_apply ψ hψ ((resFunctor A φ).map f) v).trans <|
    (congrArg (fun k ↦ k.hom v) (resFunctor_map_hom φ f)).trans (Rep.resMap_hom_apply _ f.hom v)

variable {A} in
/-- **Restriction commutes with twists**: twisting by a smooth character `χ` of `G` and then
restricting along `φ : H →ₜ* G` is restricting along `φ` and then twisting by `χ ∘ φ`. The character
`ψ` of `H` is given separately, with a proof of `ψ = χ ∘ φ`. -/
def twistCompResIso {χ : G →* Aˣ} (hχ : IsSmoothCharacter χ) (φ : H →ₜ* G) {ψ : H →* Aˣ}
    (hψ : IsSmoothCharacter ψ) (h : ∀ x, ψ x = χ (φ x)) :
    twist.{w} χ hχ ⋙ resFunctor A φ ≅ resFunctor A φ ⋙ twist ψ hψ :=
  NatIso.ofComponents
    (fun V ↦ mkIso (LinearEquiv.refl A V.obj.V) fun x ↦ LinearMap.ext fun v ↦ by
      -- Both sides act on the module `V`, by `χ (φ x) • ρ (φ x)` and by `ψ x • ρ (φ x)`.
      exact ((twist_obj_obj_ρ_apply χ hχ V (φ x) v).trans
        (congrArg (· • V.obj.ρ (φ x) v) (h x).symm)).trans
          (twist_obj_obj_ρ_apply ψ hψ ((resFunctor A φ).obj V) x v).symm)
    fun f ↦ hom_ext_apply fun v ↦
      -- Both composites are the linear map underlying `f`.
      (twist_map_hom_hom_apply χ hχ f v).trans
        (twist_map_hom_hom_apply ψ hψ ((resFunctor A φ).map f) v).symm

variable {χ : G →* Aˣ} (hχ : IsSmoothCharacter χ) (φ : H →ₜ* G) {ψ : H →* Aˣ}
  (hψ : IsSmoothCharacter ψ) (h : ∀ x, ψ x = χ (φ x))

/-- The isomorphism `twistCompResIso` is the identity on the underlying module. -/
theorem twistCompResIso_hom_app_hom_hom_apply (V : SmoothRep.{w} A G) (v : V.obj.V) :
    ((twistCompResIso hχ φ hψ h).hom.app V).hom.hom v = v :=
  (rfl)

/-- The inverse of `twistCompResIso` is the identity on the underlying module. -/
theorem twistCompResIso_inv_app_hom_hom_apply (V : SmoothRep.{w} A G) (v : V.obj.V) :
    ((twistCompResIso hχ φ hψ h).inv.app V).hom.hom v = v :=
  (rfl)

/-- **Invariants of a twist of a restriction.** If `ψ` is trivial on a subgroup `U` of `H`, the
invariants under `U` of the twist by `ψ` of the restriction of `V` along `φ` are the invariants of
`V` under `φ(U)`. -/
theorem invariants_twist_obj_resFunctor_obj {A : Type u} [CommRing A] {G : Type v₁} [Group G]
    [TopologicalSpace G] {H : Type v₂} [Group H] [TopologicalSpace H] [SeparatelyContinuousMul H]
    {ψ : H →* Aˣ} (hψ : IsSmoothCharacter ψ) (φ : H →ₜ* G) (V : SmoothRep.{w} A G) {U : Subgroup H}
    (hU : U ≤ ψ.ker) :
    invariants (((twist ψ hψ).obj ((resFunctor A φ).obj V)).obj.ρ.comp U.subtype) =
      invariants (V.obj.ρ.comp (U.map (φ : H →* G)).subtype) :=
  -- On the underlying representations the two functors are, by definition, the character twist and
  -- the composition with `φ`.
  (congrArg invariants <| charTwist_comp_subtype_of_le_ker _ (V.obj.ρ.comp (φ : H →* G)) hU).trans
    (invariants_comp_comp_subtype ..)

end TauCeti.SmoothRep
