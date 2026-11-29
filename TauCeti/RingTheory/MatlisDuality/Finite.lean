/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Injective.Bidual
public import TauCeti.RingTheory.MatlisDuality.Artinian
public import TauCeti.RingTheory.MatlisDuality.Endomorphism
import TauCeti.Algebra.Module.Dual.Bidual

/-!
# Matlis duality for finitely generated modules

Let `R` be a Noetherian local ring and `E` an injective hull of its residue field.
The hull and the Matlis dual `Hom_R(M, E)` of every finitely generated `R`-module `M`
are Artinian, and conversely an `R`-module is finitely generated if and only if `Hom_R(M, E)` is
Artinian (`TauCeti.IsInjectiveEnvelope.finite_iff_isArtinian_linearMap`), without completeness.
If `R` is complete, evaluation identifies `M` with its double Matlis dual, and `Hom_R(-, E)` is
bijective on morphisms into `M`.
The residue field may be infinite.

Completeness identifies the existing endomorphism algebra `End_R(E) ≅ R̂` with `R`.
Surjectivity of evaluation then follows from finite free covers and injectivity of `E`;
injectivity follows from the cogenerator property. Artinianness of the hull follows from
the annihilator embedding and Noetherianity of its endomorphisms over the completion;
the dual of a finite module embeds in a finite power of the hull, while an Artinian dual forces
the module to be Noetherian by the annihilator embedding and hence finitely generated.

## References

* The Stacks Project, Lemma 47.7.6 and Proposition 47.7.8, Tags 08Z7 and 08Z9.
-/

public section

noncomputable section

universe u v w z

namespace TauCeti

/-- If `E` is Artinian over `R` and `S` acts on `E` commuting with `R`, then `Hom_S(M, E)` is
Artinian over `R` for every finitely generated `S`-module `M`. -/
theorem isArtinian_linearMap_of_finite {R S E : Type*} [Ring R] [Semiring S]
    [AddCommGroup E] [Module R E] [Module S E] [SMulCommClass S R E] [IsArtinian R E]
    (M : Type*) [AddCommMonoid M] [Module S M] [Module.Finite S M] :
    IsArtinian R (M →ₗ[S] E) := by
  classical
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' S M
  let e := LinearEquiv.piRing S E (Fin n) R
  exact isArtinian_of_injective (e.toLinearMap.comp (f.lcomp R E))
    (e.injective.comp (LinearMap.lcomp_injective_of_surjective f hf))

end TauCeti

namespace TauCeti.IsInjectiveEnvelope

open IsLocalRing LinearMap

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  {E : Type v} [AddCommGroup E] [Module R E] [Small.{v} R]
  {ι : ResidueField R →ₗ[R] E} (hι : IsInjectiveEnvelope ι)

include hι

/-- The injective hull of the residue field of a Noetherian local ring is Artinian.
The ring need not be complete. -/
theorem isArtinian : IsArtinian R E :=
  hι.isArtinian_of_finite_adicCompletion_linearMap hι.finite_adicCompletion_end

/-- The Matlis dual of a finitely generated module over a Noetherian local ring is Artinian.
Completeness and finiteness of the residue field are unnecessary. -/
theorem isArtinian_linearMap_of_finite (M : Type w) [AddCommGroup M] [Module R M]
    [Module.Finite R M] : IsArtinian R (M →ₗ[R] E) :=
  have := hι.isArtinian
  TauCeti.isArtinian_linearMap_of_finite M

/-- Over a Noetherian local ring, an `R`-module is finitely generated if and only if its Matlis
dual is Artinian. Completeness of `R` is not required. -/
theorem finite_iff_isArtinian_linearMap (M : Type w) [AddCommGroup M] [Module R M] :
    Module.Finite R M ↔ IsArtinian R (M →ₗ[R] E) := by
  refine ⟨fun _ ↦ hι.isArtinian_linearMap_of_finite M, fun _ ↦ ?_⟩
  have := hι.moduleInjective
  have : IsNoetherian R M := isNoetherian_of_isArtinian_linearMap R hι.injective
  infer_instance

section Complete

variable [IsAdicComplete (maximalIdeal R) R]

section Eval

variable (M : Type w) [AddCommGroup M] [Module R M] [Module.Finite R M]

/-- Matlis biduality for finitely generated modules over a complete Noetherian local ring:
the canonical evaluation map is bijective. -/
theorem bijective_applyₗ_of_finite :
    Function.Bijective (applyₗ : M →ₗ[R] (M →ₗ[R] E) →ₗ[R] E) := by
  have := hι.moduleInjective
  exact ⟨injective_applyₗ_of_injective hι.injective,
    surjective_applyₗ_of_finite_of_end_eq_smul hι.exists_eq_smul_id M⟩

/-- Evaluation identifies a finitely generated module over a complete Noetherian local ring
with its double Matlis dual. -/
def evalEquivOfFinite : M ≃ₗ[R] ((M →ₗ[R] E) →ₗ[R] E) :=
  LinearEquiv.ofBijective applyₗ (hι.bijective_applyₗ_of_finite M)

@[simp]
theorem evalEquivOfFinite_apply_apply (m : M) (f : M →ₗ[R] E) :
    hι.evalEquivOfFinite M m f = f m := (rfl)

@[simp]
theorem evalEquivOfFinite_symm_apply_apply (φ : (M →ₗ[R] E) →ₗ[R] E) (f : M →ₗ[R] E) :
    f ((hι.evalEquivOfFinite M).symm φ) = φ f := by
  simpa only [evalEquivOfFinite_apply_apply] using
    congrArg (fun ψ : (M →ₗ[R] E) →ₗ[R] E ↦ ψ f)
      ((hι.evalEquivOfFinite M).apply_symm_apply φ)

end Eval

/-- Over a complete Noetherian local ring, Matlis duality is bijective on morphisms into any
finitely generated module. -/
theorem bijective_lcomp_of_finite (M : Type w) [AddCommGroup M] [Module R M]
    (N : Type z) [AddCommGroup N] [Module R N] [Module.Finite R N] :
    Function.Bijective (fun f : M →ₗ[R] N ↦ f.lcomp R E) :=
  bijective_lcomp_of_bijective_applyₗ (hι.bijective_applyₗ_of_finite N)

end Complete

end TauCeti.IsInjectiveEnvelope
