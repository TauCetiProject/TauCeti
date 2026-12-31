/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.CoefficientChange
public import TauCeti.RepresentationTheory.Smooth.Twist

import TauCeti.RepresentationTheory.LinearCharacter.BaseChange

/-!
# Twists commute with change of coefficients

Let `χ` be a smooth character of `G` with values in a commutative ring `A`, and let `B` be a
commutative `A`-algebra. The scalar extension `B ⊗_A (V ⊗ χ)` of the twist of a smooth
representation `V` is the twist of `B ⊗_A V` by the character `G → Aˣ → Bˣ`. Both are the module
`B ⊗_A V` with `g` acting by `b ⊗ v ↦ b ⊗ χ(g) ρ(g) v`.

## Main definitions

* `TauCeti.SmoothRep.twistExtendScalarsIso`: the natural isomorphism between the two functors. Its
  components are identities of the underlying modules.
-/

public section

open CategoryTheory Representation
open scoped TensorProduct

namespace TauCeti.SmoothRep

universe u v w

variable {A : Type u} [CommRing A] (B : Type v) [CommRing B] [Algebra A B] {G : Type*} [Group G]
  [TopologicalSpace G] [SeparatelyContinuousMul G]

/-- **Twists commute with scalar extension**: `B ⊗_A (V ⊗ χ) ≅ (B ⊗_A V) ⊗ ψ` for a smooth character
`χ` of `G` with values in `A` and its composite `ψ` with `Aˣ → Bˣ`, by the identity of `B ⊗_A V`.
The character `ψ` is given separately, with a proof that its values are the images of those
of `χ`. -/
noncomputable def twistExtendScalarsIso {χ : G →* Aˣ} (hχ : IsSmoothCharacter χ) {ψ : G →* Bˣ}
    (hψ : IsSmoothCharacter ψ) (h : ∀ g, (ψ g : B) = algebraMap A B (χ g)) :
    twist.{max v w} χ hχ ⋙ extendScalars.{w} B ≅ extendScalars.{w} B ⋙ twist ψ hψ :=
  have h' : (Units.map (algebraMap A B : A →* B)).comp χ = ψ :=
    MonoidHom.ext fun g ↦ Units.ext (h g).symm
  NatIso.ofComponents
    (fun V ↦ mkIso (LinearEquiv.refl B (B ⊗[A] V.obj)) fun g ↦ by
      subst h'
      exact LinearMap.ext fun x ↦ congr($(baseChange_charTwist B χ V.obj.ρ) g x))
    fun {V W} f ↦ extendScalars_hom_ext B fun b v ↦ by
      -- Both composites send `b ⊗ v` to `b ⊗ f v`.
      have h₁ := IntertwiningMap.baseChange_tmul ((twist χ hχ).map f).hom.hom B b v
      have h₂ := twist_map_hom_hom_apply χ hχ f v
      have h₃ := twist_map_hom_hom_apply ψ hψ ((extendScalars B).map f) (b ⊗ₜ v)
      have h₄ := IntertwiningMap.baseChange_tmul f.hom.hom B b v
      exact (h₁.trans (congrArg (b ⊗ₜ[A] ·) h₂)).trans (h₃.trans h₄).symm

variable {χ : G →* Aˣ} (hχ : IsSmoothCharacter χ) {ψ : G →* Bˣ} (hψ : IsSmoothCharacter ψ)
  (h : ∀ g, (ψ g : B) = algebraMap A B (χ g)) (V : SmoothRep.{max v w} A G) (x : B ⊗[A] V.obj)

/-- The isomorphism `twistExtendScalarsIso` is the identity on the underlying module. -/
theorem twistExtendScalarsIso_hom_app_hom_hom_apply :
    ((twistExtendScalarsIso B hχ hψ h).hom.app V).hom.hom x = x := by
  simp only [twistExtendScalarsIso, NatIso.ofComponents_hom_app]
  exact mkIso_hom_hom_hom_apply _ _ _

/-- The inverse of `twistExtendScalarsIso` is the identity on the underlying module. -/
theorem twistExtendScalarsIso_inv_app_hom_hom_apply :
    ((twistExtendScalarsIso B hχ hψ h).inv.app V).hom.hom x = x := by
  simp only [twistExtendScalarsIso, NatIso.ofComponents_inv_app]
  exact mkIso_inv_hom_hom_apply _ _ _

end TauCeti.SmoothRep
