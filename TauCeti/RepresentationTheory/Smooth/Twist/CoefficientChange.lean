/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.CoefficientChange
public import TauCeti.RepresentationTheory.Smooth.Twist

import TauCeti.CategoryTheory.ConcreteCategory.Basic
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

/-- The component of `twistExtendScalarsIso` at `V`: the identity of the module `B ⊗_A V`. -/
private noncomputable def twistExtendScalarsAppIso {χ : G →* Aˣ} (hχ : IsSmoothCharacter χ)
    {ψ : G →* Bˣ} (hψ : IsSmoothCharacter ψ) (h : ∀ g, (ψ g : B) = algebraMap A B (χ g))
    (V : SmoothRep.{max v w} A G) :
    (extendScalars.{w} B).obj ((twist χ hχ).obj V) ≅ (twist ψ hψ).obj ((extendScalars B).obj V) :=
  mkIso (LinearEquiv.refl B (B ⊗[A] V.obj)) fun g ↦ by
    obtain rfl : (Units.map (algebraMap A B : A →* B)).comp χ = ψ :=
      MonoidHom.ext fun g ↦ Units.ext (h g).symm
    -- The actions on the two objects are by definition the two sides of `baseChange_charTwist`.
    exact LinearMap.ext fun x ↦ congr($(baseChange_charTwist B χ V.obj.ρ) g x)

private theorem twistExtendScalarsAppIso_hom_hom_hom_apply {χ : G →* Aˣ}
    (hχ : IsSmoothCharacter χ) {ψ : G →* Bˣ} (hψ : IsSmoothCharacter ψ)
    (h : ∀ g, (ψ g : B) = algebraMap A B (χ g)) (V : SmoothRep.{max v w} A G)
    (x : B ⊗[A] V.obj) : (twistExtendScalarsAppIso B hχ hψ h V).hom.hom.hom x = x := by
  rw [twistExtendScalarsAppIso]
  exact (mkIso_hom_hom_hom_apply ..).trans (LinearEquiv.refl_apply x)

/-- **Twists commute with scalar extension**: `B ⊗_A (V ⊗ χ) ≅ (B ⊗_A V) ⊗ ψ` for a smooth character
`χ` of `G` with values in `A` and its composite `ψ` with `Aˣ → Bˣ`, by the identity of `B ⊗_A V`.
The character `ψ` is given separately, with a proof that its values are the images of those
of `χ`. -/
noncomputable def twistExtendScalarsIso {χ : G →* Aˣ} (hχ : IsSmoothCharacter χ) {ψ : G →* Bˣ}
    (hψ : IsSmoothCharacter ψ) (h : ∀ g, (ψ g : B) = algebraMap A B (χ g)) :
    twist.{max v w} χ hχ ⋙ extendScalars.{w} B ≅ extendScalars.{w} B ⋙ twist ψ hψ :=
  NatIso.ofComponents (twistExtendScalarsAppIso B hχ hψ h)
    fun {V W} f ↦ extendScalars_hom_ext B fun b v ↦ by
      -- Both composites send `b ⊗ v` to `b ⊗ f v`. The option `-proj` keeps `simp` from unfolding
      -- the functors, which are abbreviations.
      simp -proj only [comp_hom_hom_apply, Functor.comp_map, extendScalars_map_hom]
      rw [twist_map_hom_hom_apply, extendScalars_map_hom,
        twistExtendScalarsAppIso_hom_hom_hom_apply, twistExtendScalarsAppIso_hom_hom_hom_apply,
        Rep.extendScalars_map_hom_tmul, Rep.extendScalars_map_hom_tmul, twist_map_hom_hom_apply]

variable {χ : G →* Aˣ} (hχ : IsSmoothCharacter χ) {ψ : G →* Bˣ} (hψ : IsSmoothCharacter ψ)
  (h : ∀ g, (ψ g : B) = algebraMap A B (χ g)) (V : SmoothRep.{max v w} A G) (x : B ⊗[A] V.obj)

/-- The isomorphism `twistExtendScalarsIso` is the identity on the underlying module. -/
theorem twistExtendScalarsIso_hom_app_hom_hom_apply :
    ((twistExtendScalarsIso B hχ hψ h).hom.app V).hom.hom x = x := by
  simp only [twistExtendScalarsIso, NatIso.ofComponents_hom_app]
  exact twistExtendScalarsAppIso_hom_hom_hom_apply B hχ hψ h V x

/-- The inverse of `twistExtendScalarsIso` is the identity on the underlying module. -/
theorem twistExtendScalarsIso_inv_app_hom_hom_apply :
    ((twistExtendScalarsIso B hχ hψ h).inv.app V).hom.hom x = x := by
  exact ((ι B G).map_inv_apply_eq_iff ((twistExtendScalarsIso B hχ hψ h).app V)).2
    (twistExtendScalarsIso_hom_app_hom_hom_apply B hχ hψ h V x)

end TauCeti.SmoothRep
