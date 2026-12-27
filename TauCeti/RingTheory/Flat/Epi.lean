/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import TauCeti.Algebra.Algebra.Epi
public import TauCeti.RingTheory.Localization.DenIdeal
import Mathlib.LinearAlgebra.TensorProduct.Vanishing
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.LocalProperties.Submodule

/-!
# Flat epimorphisms of commutative rings

A flat epimorphism `R → S` of commutative rings behaves like a localization of `R`, although it need
not be one: every element `a` of `S` is locally a fraction. Precisely, the denominator ideal
`Algebra.denIdeal S a`, which consists of the elements `s` of `R` for which `s • a` comes from `R`,
generates the unit ideal of `S` (`Algebra.IsEpi.map_denIdeal_eq_top`). For an open immersion
`Spec S → Spec R` this is the statement that `a` is a quotient of functions on `Spec R` near every
point of `Spec S`. If `S` is Noetherian, a single denominator suffices to write `a` as a fraction:
there is an `s` in `R` whose image is not a zero divisor in `S` and for which `s • a` comes from `R`
(`Algebra.IsEpi.exists_algebraMap_mem_nonZeroDivisors_mul_eq`).

If `R` is a principal ideal ring, then so is `S` (`Algebra.IsEpi.isPrincipalIdealRing_of_flat`), and
every element of `S` is associated to an element of `R`
(`Algebra.IsEpi.exists_associated_algebraMap`).

If `R` is a domain and `S` is not zero, then `S` is a domain (`Algebra.IsEpi.isDomain_of_flat`) with
the same field of fractions as `R` (`Algebra.IsEpi.isFractionRing_of_flat`). If `R` is a normal
ring, one whose localizations at prime ideals are integrally closed domains, then every element of
`S` that is integral over `R` comes from `R` (`Algebra.IsEpi.mem_range_algebraMap_of_isIntegral`).
In particular this holds for an integrally closed domain `R`.

## References

* D. Lazard, *Autour de la platitude*, Bulletin de la S.M.F. 97 (1969), Chapter IV.
* [Stacks Project, Section 10.107](https://stacks.math.columbia.edu/tag/04VM) (epimorphisms of
  rings).
-/

public section

open TensorProduct

namespace Algebra.IsEpi

variable (R : Type*) {S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
  [Algebra.IsEpi R S]

/-- Every element `a` of a flat epimorphic extension `S` of `R` is locally a fraction: its
denominator ideal, which consists of the `s` in `R` for which `s • a` comes from `R`, generates the
unit ideal of `S`. -/
theorem map_denIdeal_eq_top (a : S) :
    (Algebra.denIdeal S a).map (algebraMap R S) = ⊤ := by
  -- Apply the equational criterion for vanishing to the relation `a ⊗ 1 - 1 ⊗ a = 0`.
  have h : ∑ i, ![a, 1] i ⊗ₜ[R] ![1, -a] i = 0 := by
    simp [Fin.sum_univ_two, tmul_neg, tmul_comm R a 1]
  obtain ⟨k, c, y, hy, hc⟩ := vanishesTrivially_of_sum_tmul_eq_zero_of_rTensor_injective R
    (Module.Flat.rTensor_preserves_injective_linearMap _ (Submodule.subtype_injective _)) h
  have h₁ : 1 = ∑ j, c 0 j • y j := by simpa using hy 0
  rw [Ideal.eq_top_iff_one, h₁]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  rw [Algebra.smul_def]
  refine Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ((Algebra.mem_denIdeal_iff S).mpr ?_))
  have hj : c 0 j • a + c 1 j • (1 : S) = 0 := by simpa [Fin.sum_univ_two] using hc j
  exact ⟨-c 1 j, by
    rw [← Algebra.smul_def, map_neg, Algebra.algebraMap_eq_smul_one, eq_neg_of_add_eq_zero_left hj]⟩

/-- An element `a` of a flat epimorphic extension `S` of `R` is a fraction near every point of the
spectrum of `S`: for a proper ideal `q` of `S`, for instance a prime ideal or zero, there is a
denominator `s` in `R` whose image is not in `q`. -/
theorem exists_algebraMap_notMem_mul_eq {q : Ideal S} (hq : q ≠ ⊤) (a : S) :
    ∃ r s : R, algebraMap R S s ∉ q ∧ algebraMap R S s * a = algebraMap R S r := by
  by_contra! h
  refine hq (top_unique ((map_denIdeal_eq_top R a).ge.trans
    (Ideal.map_le_iff_le_comap.mpr fun s hs ↦ ?_)))
  obtain ⟨r, hr⟩ := (Algebra.mem_denIdeal_iff S).mp hs
  by_contra hs₀
  exact h r s hs₀ hr

/-- Every element of a Noetherian flat epimorphic extension `S` of `R` is a fraction of images of
elements of `R`, with a denominator that is not a zero divisor in `S`. -/
theorem exists_algebraMap_mem_nonZeroDivisors_mul_eq [IsNoetherianRing S] (a : S) :
    ∃ r s : R, algebraMap R S s ∈ nonZeroDivisors S ∧
      algebraMap R S s * a = algebraMap R S r := by
  by_contra! h
  -- Otherwise the ideal of denominators lies in the preimage of the union of the associated primes
  -- of `S`, hence in the preimage of one of them.
  obtain ⟨P, hP, hle⟩ := (Ideal.subset_union_prime_finite (associatedPrimes.finite S S)
    (f := Ideal.comap (algebraMap R S)) (I := Algebra.denIdeal S a) ⊤ ⊤
    fun P hP _ _ ↦ have := hP.isPrime; inferInstance).mp fun s hs ↦ by
      obtain ⟨r, hr⟩ := (Algebra.mem_denIdeal_iff S).mp hs
      have hs₀ : algebraMap R S s ∈ ⋃ P ∈ associatedPrimes S S, (P : Set S) := by
        rw [biUnion_associatedPrimes_eq_compl_nonZeroDivisors]
        exact fun hs₀ ↦ h r s hs₀ hr
      simpa using hs₀
  exact hP.isPrime.ne_top (top_unique ((map_denIdeal_eq_top R a).ge.trans
    (Ideal.map_le_iff_le_comap.mpr hle)))

/-- Every element of a flat epimorphic extension of a principal ideal ring is associated to an
element of the base. -/
theorem exists_associated_algebraMap [IsPrincipalIdealRing R] (a : S) :
    ∃ r : R, Associated (algebraMap R S r) a := by
  -- A generator `s` of the denominator ideal of `a` is a unit in `S`.
  obtain ⟨s, hs⟩ := (IsPrincipalIdealRing.principal (Algebra.denIdeal (R := R) S a)).principal
  rw [Ideal.submodule_span_eq] at hs
  have hsa : s ∈ Algebra.denIdeal S a := hs ▸ Ideal.mem_span_singleton_self s
  obtain ⟨r, hr⟩ := (Algebra.mem_denIdeal_iff S).mp hsa
  have hu : IsUnit (algebraMap R S s) := by
    rw [← Ideal.span_singleton_eq_top, ← Set.image_singleton, ← Ideal.map_span, ← hs,
      map_denIdeal_eq_top]
  exact ⟨r, hr ▸ associated_unit_mul_left a _ hu⟩

include R in
/-- A flat epimorphic extension of a principal ideal ring is a principal ideal ring. -/
theorem isPrincipalIdealRing_of_flat [IsPrincipalIdealRing R] : IsPrincipalIdealRing S where
  principal I := by
    obtain ⟨r, hr⟩ := (IsPrincipalIdealRing.principal (I.comap (algebraMap R S))).principal
    rw [Ideal.submodule_span_eq] at hr
    refine ⟨algebraMap R S r, le_antisymm (fun x hx ↦ ?_) ?_⟩
    · obtain ⟨a, ha⟩ := exists_associated_algebraMap R x
      have : a ∈ I.comap (algebraMap R S) := I.mem_of_dvd ha.dvd' hx
      rw [hr] at this
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp this
      exact Ideal.mem_span_singleton.mpr ((map_dvd _ (dvd_mul_right r c)).trans ha.dvd)
    · rw [Submodule.span_singleton_le_iff_mem, ← Ideal.mem_comap, hr]
      exact Ideal.mem_span_singleton_self r

section IsDomain

variable [IsDomain R] [Nontrivial S]

include R in
/-- A nonzero flat epimorphic extension of a domain is a domain. -/
theorem isDomain_of_flat : IsDomain S := by
  have : NoZeroDivisors S := ⟨fun {a b} hab ↦ by
    obtain ⟨r, s, hs, hr⟩ := exists_algebraMap_notMem_mul_eq R bot_ne_top a
    obtain ⟨r', s', hs', hr'⟩ := exists_algebraMap_notMem_mul_eq R bot_ne_top b
    have h : r * r' = 0 := FaithfulSMul.algebraMap_injective R S (by
      rw [map_mul, ← hr, ← hr', mul_mul_mul_comm, hab, mul_zero, map_zero])
    -- A nonzero element of `R` is not a zero divisor on the flat module `S`.
    have hzero {s : R} {a : S} (hs : algebraMap R S s ≠ 0) (h : algebraMap R S s * a = 0) :
        a = 0 := by
      rw [← Algebra.smul_def] at h
      exact (smul_eq_zero.mp h).resolve_left fun h ↦ hs (by rw [h, map_zero])
    exact (mul_eq_zero.mp h).imp (fun h ↦ hzero hs (by rw [hr, h, map_zero]))
      fun h ↦ hzero hs' (by rw [hr', h, map_zero])⟩
  exact NoZeroDivisors.to_isDomain S

/-- A nonzero flat epimorphic extension `S` of a domain `R` has the same field of fractions
as `R`. -/
theorem isFractionRing_of_flat (S : Type*) [CommRing S] [Algebra R S] [Module.Flat R S]
    [Algebra.IsEpi R S] [Nontrivial S] (K : Type*) [CommRing K] [Algebra R K] [Algebra S K]
    [IsScalarTower R S K] [IsFractionRing S K] : IsFractionRing R K := by
  have : IsDomain S := isDomain_of_flat R
  let : Field K := IsFractionRing.toField S
  have hinj := IsFractionRing.injective S K
  have : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).mpr (by
    rw [IsScalarTower.algebraMap_eq R S K]
    exact hinj.comp (FaithfulSMul.algebraMap_injective R S))
  refine IsFractionRing.of_field R K fun z ↦ ?_
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective S z
  obtain ⟨r, s, hs, hr⟩ := exists_algebraMap_notMem_mul_eq R bot_ne_top a
  obtain ⟨r', s', hs', hr'⟩ := exists_algebraMap_notMem_mul_eq R bot_ne_top b
  refine ⟨s' * r, s * r', ?_⟩
  have hb₀ : algebraMap S K b ≠ 0 := (map_ne_zero_iff _ hinj).mpr (nonZeroDivisors.ne_zero hb)
  have hs₀ : algebraMap S K (algebraMap R S s) ≠ 0 := (map_ne_zero_iff _ hinj).mpr hs
  have hs₀' : algebraMap S K (algebraMap R S s') ≠ 0 := (map_ne_zero_iff _ hinj).mpr hs'
  simp only [map_mul, IsScalarTower.algebraMap_apply R S K, ← hr, ← hr']
  field_simp

/-- The case of an integrally closed domain in `mem_range_algebraMap_of_isIntegral`. -/
private theorem mem_range_algebraMap_of_isIntegral_of_isDomain [IsIntegrallyClosed R] {a : S}
    (ha : IsIntegral R a) : a ∈ (algebraMap R S).range := by
  have : IsDomain S := isDomain_of_flat R
  have : IsFractionRing R (FractionRing S) := isFractionRing_of_flat R S _
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (ha.map (IsScalarTower.toAlgHom R S (FractionRing S)))
  refine ⟨r, IsFractionRing.injective S (FractionRing S) ?_⟩
  rw [← IsScalarTower.algebraMap_apply, hr, IsScalarTower.coe_toAlgHom']

end IsDomain

variable {R}

/-- Let `S` be a flat epimorphic extension of a normal ring `R`: the localizations of `R` at its
prime ideals are integrally closed domains. An element of `S` that is integral over `R` comes from
`R`. An integrally closed domain is normal by
`TauCeti.forall_isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed`. -/
theorem mem_range_algebraMap_of_isIntegral
    (hR : ∀ (p : Ideal R) [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p))
    {a : S} (ha : IsIntegral R a) : a ∈ (algebraMap R S).range := by
  suffices a ∈ (1 : Submodule R S) from Submodule.mem_one.mp this
  let f (P : Ideal R) [P.IsMaximal] : S →ₗ[R] Localization.AtPrime P ⊗[R] S :=
    TensorProduct.mk R (Localization.AtPrime P) S 1
  have (P : Ideal R) [P.IsMaximal] : IsLocalizedModule P.primeCompl (f P) :=
    IsLocalization.tensorProduct_isLocalizedModule P.primeCompl (Localization.AtPrime P)
  refine Submodule.mem_of_localization_maximal _ f a 1 fun P hP ↦ ?_
  rcases subsingleton_or_nontrivial (Localization.AtPrime P ⊗[R] S) with h | h
  · exact Subsingleton.elim 0 (f P a) ▸ Submodule.zero_mem _
  obtain ⟨_, _⟩ := hR P
  -- The base change to `Localization.AtPrime P` is again a flat epimorphism.
  obtain ⟨z, hz⟩ := mem_range_algebraMap_of_isIntegral_of_isDomain (Localization.AtPrime P)
    (ha.map (Algebra.TensorProduct.includeRight :
      S →ₐ[R] Localization.AtPrime P ⊗[R] S)).tower_top
  obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl z
  refine ⟨algebraMap R S r, Submodule.mem_one.mpr ⟨r, rfl⟩, s, ?_⟩
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply,
    Algebra.TensorProduct.includeRight_apply] at hz
  rw [IsLocalizedModule.mk'_eq_iff]
  calc 1 ⊗ₜ[R] algebraMap R S r
      = algebraMap R (Localization.AtPrime P) r ⊗ₜ[R] 1 :=
        (Algebra.TensorProduct.tmul_one_eq_one_tmul r).symm
    _ = s • (IsLocalization.mk' (Localization.AtPrime P) r s ⊗ₜ[R] 1) := by
        rw [Submonoid.smul_def, TensorProduct.smul_tmul', IsLocalization.smul_mk'_self]
    _ = s • (1 ⊗ₜ[R] a) := by rw [hz]

end Algebra.IsEpi
