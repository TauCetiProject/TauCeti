/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Res
public import TauCeti.RepresentationTheory.Smooth.Twist

/-!
# Twists and restriction of smooth representations

Let `φ : H →ₜ* G` be a continuous homomorphism and `χ` a smooth character of `G` with values in a
commutative semiring `A`. The restriction along `φ` of the twist `V ⊗ χ` is the twist of the
restriction of `V` by the character `χ ∘ φ` of `H`. Both are the module of `V` with `h` acting by
`χ(φ h) ρ(φ h)`.

## Main definitions

* `TauCeti.SmoothRep.twistCompResIso`: the natural isomorphism between the two functors. Its
  components are identities of the underlying modules.
-/

public section

open CategoryTheory Representation

namespace TauCeti.SmoothRep

universe w u v₁ v₂

variable (A : Type u) [CommSemiring A] {G : Type v₁} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] {H : Type v₂} [Group H] [TopologicalSpace H]
  [SeparatelyContinuousMul H]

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
    fun f ↦ ObjectProperty.hom_ext _ <| Rep.hom_ext <| IntertwiningMap.ext <| LinearMap.ext fun v ↦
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

end TauCeti.SmoothRep
