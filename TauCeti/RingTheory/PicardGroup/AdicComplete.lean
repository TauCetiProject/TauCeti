/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Spectrum.Prime.Topology
import TauCeti.Algebra.Module.Projective.Lift
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.RingTheory.AdicCompletion.Nilpotent
import TauCeti.RingTheory.PicardGroup.BaseChange
import TauCeti.RingTheory.PicardGroup.Quotient
import TauCeti.RingTheory.PicardGroup.RankOne

/-!
# Lifting invertible modules across ideals of completeness

Let `R` be a commutative ring which is adically complete for an ideal `I`. An invertible module
over `R ⧸ I` lifts to a finite projective `R`-module. Every maximal ideal of `R` contains `I`, so
the lift has rank one at every maximal ideal; the rank of a finite projective module does not
change under specialization, so the lift has rank one at every prime and is invertible. Reduction
modulo `I` therefore induces a bijection on Picard groups. No Noetherian or finiteness hypothesis
on `I` is needed.

A ring is complete for each of its nilpotent ideals, so this covers infinitesimal thickenings.

## Main results

* `Module.Invertible.exists_lift_of_isAdicComplete`: invertible modules lift from `R ⧸ I` to an
  `I`-adically complete ring `R`.
* `CommRing.Pic.mapRingHom_quotientMk_bijective_of_isAdicComplete`: reduction modulo an ideal of
  completeness is bijective on Picard groups.
* `CommRing.Pic.mapRingHom_bijective_of_isAdicComplete_ker`: a surjective ring homomorphism whose
  source is complete for its kernel induces a bijection on Picard groups.
* `CommRing.Pic.mapRingHom_bijective_of_isNilpotent_ker`: so does a surjective ring homomorphism
  with nilpotent kernel.

## References

* [Stacks Project, Lemma 15.13.1](https://stacks.math.columbia.edu/tag/0D4A).
-/

public section

universe u

open scoped TensorProduct

namespace Module.Invertible

variable {R : Type u} [CommRing R]

/-- An invertible module over the quotient of a ring by an ideal of completeness has an invertible
lift. -/
theorem exists_lift_of_isAdicComplete (I : Ideal R) [IsAdicComplete I R]
    (M : Type*) [AddCommGroup M] [Module (R ⧸ I) M] [Module.Invertible (R ⧸ I) M] :
    ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module R L) (_ : Module.Invertible R L),
      Nonempty ((R ⧸ I) ⊗[R] L ≃ₗ[R ⧸ I] M) := by
  let : Module R M := Module.compHom M (Ideal.Quotient.mk I)
  let : IsScalarTower R (R ⧸ I) M := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  obtain ⟨L, _, _, _, _, f, hsurj, hker⟩ := TauCeti.exists_finite_projective_lift I M
  let e := ((IsBaseChange.quotient_iff I f).mpr ⟨hsurj, hker⟩).equiv
  let : Module.Invertible R L := .of_rankAtStalk_eq_one fun p ↦ by
    -- `p` specializes to a maximal ideal, which contains `I` and so comes from `R ⧸ I`.
    obtain ⟨m, hm, hpm⟩ := p.asIdeal.exists_le_maximal p.isPrime.ne_top
    have hIm : I ≤ m := (IsAdicComplete.le_jacobson I).trans (Ring.jacobson_le_of_isMaximal m)
    obtain ⟨q, hq⟩ : (⟨m, hm.isPrime⟩ : PrimeSpectrum R) ∈
        Set.range (PrimeSpectrum.comap (algebraMap R (R ⧸ I))) := by
      rw [Ideal.Quotient.algebraMap_eq, range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective]
      simpa using hIm
    rw [rankAtStalk_eq_of_le_of_finite_of_flat L (q := ⟨m, hm.isPrime⟩) hpm, ← hq,
      ← Module.rankAtStalk_baseChange (M := L) q, Module.rankAtStalk_eq_of_equiv e]
    exact rankAtStalk_eq_one q
  exact ⟨L, inferInstance, inferInstance, inferInstance, ⟨e⟩⟩

end Module.Invertible

namespace CommRing.Pic

variable {R : Type*} [CommRing R]

/-- Reduction modulo an ideal of completeness is bijective on Picard groups. -/
theorem mapRingHom_quotientMk_bijective_of_isAdicComplete (I : Ideal R) [IsAdicComplete I R] :
    Function.Bijective (mapRingHom (Ideal.Quotient.mk I)) := by
  refine ⟨mapRingHom_quotientMk_injective_of_le_jacobson I (IsAdicComplete.le_jacobson I),
    fun M ↦ ?_⟩
  obtain ⟨L, _, _, _, ⟨e⟩⟩ := Module.Invertible.exists_lift_of_isAdicComplete I M
  refine ⟨CommRing.Pic.mk R L, ?_⟩
  rw [mapRingHom_quotientMk_apply]
  exact mk_eq_iff.mpr
    ⟨(TensorProduct.AlgebraTensorModule.congr (.refl _ _) (mk.linearEquiv R L)).trans e⟩

/-- A surjective ring homomorphism whose source is adically complete for its kernel induces a
bijection on Picard groups. -/
theorem mapRingHom_bijective_of_isAdicComplete_ker {S : Type*} [CommRing S] (f : R →+* S)
    (hf : Function.Surjective f) [IsAdicComplete (RingHom.ker f) R] :
    Function.Bijective (mapRingHom f) :=
  (mapRingHom_quotientMk_ker_bijective_iff hf).mp
    (mapRingHom_quotientMk_bijective_of_isAdicComplete _)

/-- A surjective ring homomorphism with nilpotent kernel induces a bijection on Picard groups. -/
theorem mapRingHom_bijective_of_isNilpotent_ker {S : Type*} [CommRing S] (f : R →+* S)
    (hf : Function.Surjective f) (hker : IsNilpotent (RingHom.ker f)) :
    Function.Bijective (mapRingHom f) := by
  obtain ⟨n, hn⟩ := hker
  have : IsAdicComplete (RingHom.ker f) R :=
    TauCeti.isAdicComplete_of_pow_smul_eq_bot (k := n) (by simp [hn])
  exact mapRingHom_bijective_of_isAdicComplete_ker f hf

end CommRing.Pic
