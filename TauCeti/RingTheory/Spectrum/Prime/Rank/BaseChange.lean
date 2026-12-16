/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import TauCeti.RingTheory.TensorProduct.IsBaseChange

import Mathlib.RingTheory.Flat.LocallyFree
import TauCeti.Algebra.Module.LinearMap.CompHom

/-!
# Base change of finite flat modules detected by stalk ranks

Let `R → S` be a homomorphism of commutative rings, `P` a finite flat `R`-module and `P'` a finite
flat `S`-module. An `R`-linear map `ψ : P → P'` exhibits `P'` as the base change `S ⊗[R] P`
exactly when the image of `ψ` spans `P'` over `S` and, at every maximal ideal `𝔪` of `S`, the rank
of `P'` at `𝔪` is the rank of `P` at the prime of `R` below `𝔪`. Indeed the induced map
`S ⊗[R] P → P'` is then a surjection between finite flat `S`-modules of the same rank at every
maximal ideal, hence bijective (`Module.bijective_of_surjective_of_rankAtStalk_eq`).

The same criterion applies to a semilinear map `Ψ : P →ₛₗ[f] P'` over a ring homomorphism
`f : R →+* S`: every `f`-semilinear map out of `P` then factors uniquely through `Ψ` by an
`S`-linear map out of `P'`. This is the form used for Frobenius-semilinear maps `f = σ : S →+* S`
of a ring to itself, such as the normal-coordinate Frobenius `Ψ` of a window over a frame (the
divided Frobenius `F₁` on `L` and the Frobenius `F` on `T`), where no `S`-algebra structure on `S`
other than the identity is available without a diamond. For such a `σ` the rank condition holds as
soon as `σ` fixes every maximal ideal, `𝔪.comap σ = 𝔪`.

## Main results

* `IsBaseChange.iff_span_range_eq_top_and_rankAtStalk_eq`: base change of finite flat modules is
  detected by spanning image and equal stalk ranks at maximal ideals.
* `LinearMap.existsUnique_comp_eq_of_rankAtStalk_eq`: the semilinear form, as a unique
  factorization of semilinear maps.
-/

public section

open Module

section IsBaseChange

variable {R S P P' : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Flat R P]
  [AddCommGroup P'] [Module R P'] [Module S P'] [IsScalarTower R S P'] [Module.Finite S P']
  [Module.Flat S P']

/-- An `R`-linear map `ψ : P → P'` from a finite flat `R`-module to a finite flat `S`-module whose
image spans `P'`, and such that `P'` has at every maximal ideal `𝔪` of `S` the rank of `P` at the
prime below `𝔪`, exhibits `P'` as the base change of `P` to `S`. -/
theorem IsBaseChange.of_span_range_eq_top_of_rankAtStalk_eq {ψ : P →ₗ[R] P'}
    (hψ : Submodule.span S (Set.range ψ) = ⊤)
    (hrank : ∀ (m : Ideal S) [m.IsMaximal], rankAtStalk P' ⟨m, inferInstance⟩ =
      rankAtStalk P (PrimeSpectrum.comap (algebraMap R S) ⟨m, inferInstance⟩)) :
    IsBaseChange S ψ := by
  refine IsBaseChange.iff_liftBaseChange_bijective.2 <|
    Module.bijective_of_surjective_of_rankAtStalk_eq ?_ fun m _ ↦ ?_
  · rw [← LinearMap.range_eq_top, eq_top_iff, ← hψ, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    exact ⟨1 ⊗ₜ x, by simp⟩
  · rw [rankAtStalk_baseChange, hrank]

/-- **Base change detected by stalk ranks.** For a finite flat `R`-module `P` and a finite flat
`S`-module `P'`, an `R`-linear map `ψ : P → P'` exhibits `P'` as the base change of `P` to `S`
exactly when its image spans `P'` and `P'` has at every maximal ideal `𝔪` of `S` the rank of `P`
at the prime below `𝔪`. -/
theorem IsBaseChange.iff_span_range_eq_top_and_rankAtStalk_eq {ψ : P →ₗ[R] P'} :
    IsBaseChange S ψ ↔ Submodule.span S (Set.range ψ) = ⊤ ∧
      ∀ (m : Ideal S) [m.IsMaximal], rankAtStalk P' ⟨m, inferInstance⟩ =
        rankAtStalk P (PrimeSpectrum.comap (algebraMap R S) ⟨m, inferInstance⟩) :=
  ⟨fun h ↦ ⟨h.span_range_eq_top, fun _ _ ↦ rankAtStalk_isBaseChange h _⟩,
    fun h ↦ .of_span_range_eq_top_of_rankAtStalk_eq h.1 h.2⟩

end IsBaseChange

namespace LinearMap

variable {R S P P' M : Type*} [CommRing R] [CommRing S] {f : R →+* S}
  [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Flat R P]
  [AddCommGroup P'] [Module S P'] [Module.Finite S P'] [Module.Flat S P']
  [AddCommMonoid M] [Module S M]

/-- **Semilinear base change detected by stalk ranks.** Let `f : R →+* S` be a ring homomorphism,
`P` a finite flat `R`-module, `P'` a finite flat `S`-module and `Ψ : P →ₛₗ[f] P'` an
`f`-semilinear map whose image spans `P'`, such that `P'` has at every maximal ideal `𝔪` of `S`
the rank of `P` at `𝔪.comap f`. Then every `f`-semilinear map `g` out of `P` factors uniquely as
`h ∘ Ψ` with `h` an `S`-linear map out of `P'`. -/
theorem existsUnique_comp_eq_of_rankAtStalk_eq (Ψ : P →ₛₗ[f] P')
    (hΨ : Submodule.span S (Set.range Ψ) = ⊤)
    (hrank : ∀ (m : Ideal S) [m.IsMaximal], rankAtStalk P' ⟨m, inferInstance⟩ =
      rankAtStalk P (PrimeSpectrum.comap f ⟨m, inferInstance⟩))
    (g : P →ₛₗ[f] M) : ∃! h : P' →ₗ[S] M, h ∘ₛₗ Ψ = g := by
  let : Algebra R S := f.toAlgebra
  let : Module R P' := Module.compHom P' f
  have : IsScalarTower R S P' := IsScalarTower.of_compHom R S P'
  have hbc : IsBaseChange S (Ψ.toLinearMapOfCompHom fun _ _ ↦ rfl) :=
    .of_span_range_eq_top_of_rankAtStalk_eq (by simpa using hΨ) hrank
  have : RingHomCompTriple (algebraMap R S) (RingHom.id S) f := ⟨rfl⟩
  refine ⟨hbc.liftₛₗ (RingHom.id S) g, LinearMap.ext fun x ↦ ?_, fun h hh ↦ ?_⟩
  · simpa using hbc.liftₛₗ_apply (RingHom.id S) g x
  · exact (hbc.eq_liftₛₗ_iff (RingHom.id S) g h).2 fun x ↦ by simpa using LinearMap.congr_fun hh x

end LinearMap
