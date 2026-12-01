/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Induction.Determinant

import TauCeti.LinearAlgebra.Determinant.Basic

/-!
# The determinant of a representation induced along an injective homomorphism

For an injective homomorphism `ι : G' →* G` whose image has finite index and a representation `ρ`
of `G'`, the coinduced representation `Representation.coind ι ρ` is the coinduced representation
along the inclusion of the image `ι.range`, of `ρ` transported along `G' ≃* ι.range`: both live on
the same functions `f : G → V` with `f (ι g' * x) = ρ g' (f x)`
(`Representation.coindV_range_subtype`). So the determinant formula for induction from a subgroup
(`Representation.det_coind_apply`) gives

`det (Ind_{G'}^G ρ)(g) = sgn_{G/ι G'}(g) ^ r · det ρ (Ver g)`,

where `Ver` is the transfer `G → ι.range` followed by `ι.range ≃* G'`
(`Representation.det_coind_apply_of_injective`, `Representation.detChar_coind_of_injective`).

## References

* P. Deligne, *Les constantes des équations fonctionnelles des fonctions L*, in *Modular functions
  of one variable II*, Lecture Notes in Math. 349 (1973), §1, Prop. 1.2, p. 508.
-/

public section

open Module

namespace Representation

variable {k G G' V : Type*} [CommRing k] [Group G] [Group G'] [AddCommGroup V] [Module k V]
  (ι : G' →* G) (hι : Function.Injective ι) (ρ : Representation k G' V)

/-- The determinant character of `ρ ∘ f` is the determinant character of `ρ` composed with `f`. -/
theorem detChar_comp {H : Type*} [Group H] (f : H →* G') :
    detChar (ρ.comp f) = ρ.detChar.comp f := by
  ext h
  simp only [coe_detChar_apply, MonoidHom.comp_apply]

/-- The coinduced module along an injective homomorphism `ι` is the coinduced module along the
inclusion of its image, for `ρ` transported along `G' ≃* ι.range`. -/
theorem coindV_range_subtype :
    coindV ι.range.subtype (ρ.comp (MonoidHom.ofInjective hι).symm.toMonoidHom) = coindV ι ρ := by
  ext f
  simp only [mem_coindV]
  constructor
  · intro hf g x
    simpa [MonoidHom.ofInjective_apply] using hf (MonoidHom.ofInjective hι g) x
  · rintro hf ⟨_, g, rfl⟩ x
    have hg : (⟨ι g, g, rfl⟩ : ι.range) = MonoidHom.ofInjective hι g :=
      Subtype.ext (MonoidHom.ofInjective_apply hι).symm
    rw [hg]
    simpa [MonoidHom.ofInjective_apply] using hf g x

/-- The identification of the coinduced modules along `ι` and along the inclusion of its image
intertwines the two coinduced actions. -/
theorem conj_coind_range_subtype (g : G) :
    (LinearEquiv.ofEq _ _ (coindV_range_subtype ι hι ρ)).symm.conj (coind ι ρ g) =
      coind ι.range.subtype (ρ.comp (MonoidHom.ofInjective hι).symm.toMonoidHom) g := by
  ext f x
  rfl

variable [ι.range.FiniteIndex]

/-- **The determinant of a representation induced along an injective homomorphism.** For
`ι : G' →* G` injective with image of finite index and `ρ` a representation of `G'` on a finite
free module of rank `r`, `det (Ind_{G'}^G ρ)(g) = sgn_{G/ι G'}(g) ^ r · det ρ (Ver g)`, where `Ver`
is the transfer to the image followed by `ι.range ≃* G'`. -/
theorem det_coind_apply_of_injective [Module.Free k V] [Module.Finite k V] (g : G) :
    LinearMap.det (coind ι ρ g) =
      ((ι.range.quotientSign g : ℤ) : k) ^ finrank k V *
        (MonoidHom.transfer (ρ.detChar.comp (MonoidHom.ofInjective hι).symm.toMonoidHom) g :
          k) := by
  rw [← LinearMap.det_conj' _ (LinearEquiv.ofEq _ _ (coindV_range_subtype ι hι ρ)).symm,
    conj_coind_range_subtype, det_coind_apply, detChar_comp]

/-- **The determinant character of a representation induced along an injective homomorphism**,
`det (Ind_{G'}^G ρ) = sgn_{G/ι G'} ^ r · (det ρ ∘ Ver)`, as characters `G →* kˣ`. -/
theorem detChar_coind_of_injective [Module.Free k V] [Module.Finite k V] :
    (coind ι ρ).detChar =
      (Units.map (Int.castRingHom k).toMonoidHom).comp ι.range.quotientSign ^ finrank k V *
        MonoidHom.transfer (ρ.detChar.comp (MonoidHom.ofInjective hι).symm.toMonoidHom) := by
  ext g
  rw [coe_detChar_apply, det_coind_apply_of_injective ι hι]
  simp

end Representation
