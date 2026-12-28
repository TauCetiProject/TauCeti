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

In the other direction, a constant rank descends: if every prime of `R` lies under a prime of `S`,
for instance if `S` is faithfully flat over `R`, then `P` has constant rank `n` as soon as
`S ⊗[R] P` does.

## Main results

* `IsBaseChange.iff_span_range_eq_top_and_rankAtStalk_eq`: base change of finite flat modules is
  detected by spanning image and equal stalk ranks at maximal ideals.
* `LinearMap.existsUnique_comp_eq_of_rankAtStalk_eq`: the semilinear form, as a unique
  factorization of semilinear maps.
* `TauCeti.Module.rankAtStalk_tensorProduct_eq_iff_of_comap_surjective`: if `Spec S → Spec R` is
  surjective, a finite flat `R`-module has constant rank `n` if and only if its base change to `S`
  does.
* `TauCeti.Module.finite_projective_rankAtStalk_tensorProduct_quotient_iff`: for an `A`-algebra `B`
  with `A → B ⧸ I` bijective, a `B`-module killed by `I` is finite projective of constant rank over
  `B ⧸ I` if and only if it is so over `A`.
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

namespace TauCeti.Module

open scoped TensorProduct in
/-- **Descent of constant rank.** If every prime of `R` lies under a prime of `S`, then a finite
flat `R`-module `M` has constant rank `n` if and only if its base change `S ⊗[R] M` does. For `S`
faithfully flat over `R` the hypothesis is
`PrimeSpectrum.comap_surjective_of_faithfullyFlat`. -/
theorem rankAtStalk_tensorProduct_eq_iff_of_comap_surjective {R S M : Type*} [CommRing R]
    [CommRing S] [Algebra R S] [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Flat R M]
    (hS : Function.Surjective (PrimeSpectrum.comap (algebraMap R S))) {n : ℕ} :
    rankAtStalk (R := S) (S ⊗[R] M) = n ↔ rankAtStalk (R := R) M = n := by
  simp only [funext_iff, hS.forall, rankAtStalk_baseChange, Pi.natCast_apply]

open scoped TensorProduct in
/-- **Finite projective modules over a quotient ring that lifts to a coefficient ring.** Let `B` be
an `A`-algebra with an ideal `I` such that `A → B ⧸ I` is bijective, for instance `B = A⟦X⟧` and
`I = (X)`. A `B`-module `Q` killed by `I` has a base change `(B ⧸ I) ⊗[B] Q` which is finite
projective of constant rank `r` over `B ⧸ I` exactly when `Q` is so over `A`. -/
theorem finite_projective_rankAtStalk_tensorProduct_quotient_iff {A B Q : Type*} [CommRing A]
    [CommRing B] [Algebra A B] [AddCommGroup Q] [Module A Q] [Module B Q] [IsScalarTower A B Q]
    {I : Ideal B} (hI : Function.Bijective (algebraMap A (B ⧸ I)))
    (hQ : I • (⊤ : Submodule B Q) = ⊥) {r : ℕ} :
    (Module.Finite (B ⧸ I) ((B ⧸ I) ⊗[B] Q) ∧ Module.Projective (B ⧸ I) ((B ⧸ I) ⊗[B] Q) ∧
        ∀ 𝔭, rankAtStalk (R := B ⧸ I) ((B ⧸ I) ⊗[B] Q) 𝔭 = r) ↔
      Module.Finite A Q ∧ Module.Projective A Q ∧ ∀ 𝔭, rankAtStalk (R := A) Q 𝔭 = r := by
  -- Every element of `B` is congruent modulo `I` to one of `A`, so tensoring over `B` with `B ⧸ I`
  -- is tensoring over `A`.
  have : TensorProduct.CompatibleSMul A B (B ⧸ I) Q := ⟨fun b x q ↦ by
    obtain ⟨a, ha⟩ := hI.surjective (Ideal.Quotient.mk I b)
    have hb : b - algebraMap A B a ∈ I := by
      rw [← Ideal.Quotient.eq, ← ha, IsScalarTower.algebraMap_apply A B (B ⧸ I),
        Ideal.Quotient.algebraMap_eq]
    have hq : b • q = a • q := by
      rw [← sub_eq_zero, ← algebraMap_smul B a q, ← sub_smul, ← Submodule.mem_bot B, ← hQ]
      exact Submodule.smul_mem_smul hb trivial
    rw [hq, ← TensorProduct.smul_tmul, Algebra.smul_def, Algebra.smul_def, ha,
      Ideal.Quotient.algebraMap_eq]⟩
  let e : (B ⧸ I) ⊗[B] Q ≃ₗ[B ⧸ I] (B ⧸ I) ⊗[A] Q :=
    TensorProduct.equivOfCompatibleSMul A B (B ⧸ I) (B ⧸ I) Q
  let e' : (B ⧸ I) ⊗[A] Q ≃ₗ[A] Q :=
    (TensorProduct.congr (AlgEquiv.ofBijective (Algebra.ofId A (B ⧸ I)) hI).toLinearEquiv.symm
      (.refl A Q)).trans (TensorProduct.lid A Q)
  constructor
  · rintro ⟨_, _, hrank⟩
    have : Module.Finite A (B ⧸ I) := .of_surjective (Algebra.linearMap A (B ⧸ I)) hI.surjective
    have : Module.Projective A (B ⧸ I) :=
      .of_equiv (AlgEquiv.ofBijective (Algebra.ofId A (B ⧸ I)) hI).toLinearEquiv
    have : Module.Finite (B ⧸ I) ((B ⧸ I) ⊗[A] Q) := .equiv e
    have : Module.Projective (B ⧸ I) ((B ⧸ I) ⊗[A] Q) := .of_equiv e
    have : Module.Finite A ((B ⧸ I) ⊗[A] Q) := .trans (B ⧸ I) _
    have : Module.Projective A ((B ⧸ I) ⊗[A] Q) := .trans A (B ⧸ I) _
    have : Module.Finite A Q := .equiv e'
    have : Module.Projective A Q := .of_equiv e'
    refine ⟨inferInstance, inferInstance, congrFun
      ((rankAtStalk_tensorProduct_eq_iff_of_comap_surjective (S := B ⧸ I)
        (PrimeSpectrum.comapEquiv (RingEquiv.ofBijective _ hI)).symm.surjective).mp ?_)⟩
    rw [← rankAtStalk_eq_of_equiv e]
    exact funext hrank
  · rintro ⟨_, _, hrank⟩
    exact ⟨.equiv e.symm, .of_equiv e.symm, fun 𝔭 ↦ by
      rw [rankAtStalk_eq_of_equiv e, rankAtStalk_baseChange, hrank]⟩

end TauCeti.Module
