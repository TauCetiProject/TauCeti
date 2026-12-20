/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import TauCeti.RingTheory.LocalRing.Etale
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Unramified.LocalStructure
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.RamificationInertia.DiscreteValuationRing
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.RegularLocalRing.Flat
import TauCeti.RingTheory.Spectrum.Prime.Finite

/-!
# Étale extensions of a discrete valuation ring with prescribed residue field

Let `R` be a discrete valuation ring with uniformizer `π` and residue field `k`. A flat local
homomorphism `R → S` to a Noetherian local domain under which `π` generates the maximal ideal of
`S` makes `S` a discrete valuation ring with uniformizer `π`. This applies to finite étale local
extensions of `R`, which therefore realise every finite separable extension `l / k` as the residue
field extension of a finite étale extension of discrete valuation rings `R → R'` in which `π`
remains a uniformizer.

Such extensions are the base changes in étale-local statements over a discrete valuation ring:
they enlarge the residue field, for instance to make a closed point of the special fibre of a
scheme over `R` rational, without ramifying `R`, so that orders of vanishing measured by `π` are
unchanged.

## Main results

* `TauCeti.IsDiscreteValuationRing.of_flat_of_map_maximalIdeal_eq`: a Noetherian local domain,
  flat over a discrete valuation ring whose maximal ideal generates its own, is a discrete
  valuation ring.
* `TauCeti.IsDiscreteValuationRing.irreducible_algebraMap_of_map_maximalIdeal_eq`: a uniformizer
  of `R` remains a uniformizer in such an extension.
* `TauCeti.IsDiscreteValuationRing.exists_isDiscreteValuationRing_of_etale`: a local étale
  extension of a discrete valuation ring, with local structure map, is a discrete valuation ring
  in which every uniformizer of `R` remains a uniformizer.
* `TauCeti.IsDiscreteValuationRing.exists_notMem_isLocalization_atPrime_away_of_etale`: an étale
  algebra over a discrete valuation ring is, after inverting one element, a discrete valuation ring
  around any point of its special fibre.
* `TauCeti.IsDiscreteValuationRing.exists_etale_residueField_algEquiv`: every finite separable
  extension of the residue field is the residue field of a finite étale extension of discrete
  valuation rings in which every uniformizer of `R` remains a uniformizer.

## References

* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter III, §5: unramified extensions with a
  prescribed residue extension, obtained by lifting the minimal polynomial of a primitive element.
-/

public section

open IsLocalRing

universe u

namespace TauCeti.IsDiscreteValuationRing

variable {R S : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CommRing S] [Algebra R S]

/-- **A flat unramified local extension of a discrete valuation ring is a discrete valuation
ring.** If `S` is a Noetherian local domain, flat over the discrete valuation ring `R`, and the
maximal ideal of `R` generates the maximal ideal of `S`, then `S` is a discrete valuation ring.
That `S` is a domain is automatic, by `TauCeti.IsRegularLocalRing.of_flat_of_map_maximalIdeal_eq`
and `TauCeti.IsRegularLocalRing.isDomain`. -/
theorem of_flat_of_map_maximalIdeal_eq [IsLocalRing S] [IsNoetherianRing S] [IsDomain S]
    [Module.Flat R S] (h : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S) :
    IsDiscreteValuationRing S := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hS : maximalIdeal S = Ideal.span {algebraMap R S π} := by
    rw [← h, hπ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
  -- `π` is a nonzerodivisor of `R`, so multiplication by it is injective on the flat module `S`.
  have hπS : algebraMap R S π ≠ 0 := fun h0 ↦ by
    have hreg : IsSMulRegular S π :=
      Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hπ.ne_zero)
    exact one_ne_zero (hreg (by simp [Algebra.smul_def, h0] : π • (1 : S) = π • 0))
  have hfield : ¬IsField S := fun hS' ↦ hπS <| by
    have : maximalIdeal S = ⊥ := (isField_iff_maximalIdeal_eq.mp hS')
    rw [hS, Ideal.span_singleton_eq_bot] at this
    exact this
  have hprin : (maximalIdeal S).IsPrincipal := ⟨⟨_, hS⟩⟩
  exact ((IsDiscreteValuationRing.TFAE S hfield).out 1 5).mpr hprin

/-- **A uniformizer remains a uniformizer in an unramified extension.** If `R → S` is a
homomorphism of discrete valuation rings under which the maximal ideal of `R` generates the
maximal ideal of `S`, then every uniformizer of `R` maps to a uniformizer of `S`. -/
theorem irreducible_algebraMap_of_map_maximalIdeal_eq [IsDomain S] [IsDiscreteValuationRing S]
    (h : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S) {π : R} (hπ : Irreducible π) :
    Irreducible (algebraMap R S π) := by
  rw [IsDiscreteValuationRing.irreducible_iff_uniformizer, ← h, hπ.maximalIdeal_eq,
    Ideal.map_span, Set.image_singleton]

section Extension

variable [IsDomain S] [IsDiscreteValuationRing S]
  (hm : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S)
include hm

/-- A map of discrete valuation rings preserving a uniformizer is faithfully flat. -/
theorem faithfullyFlat_of_map_maximalIdeal_eq : Module.FaithfullyFlat R S := by
  obtain ⟨π, hπ⟩ := _root_.IsDiscreteValuationRing.exists_irreducible R
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr
    (injective_of_map_ne_zero _ hπ (irreducible_algebraMap_of_map_maximalIdeal_eq hm hπ).ne_zero)
  have : Module.IsTorsionFree R S := FaithfulSMul.to_isTorsionFree ..
  have : IsLocalHom (algebraMap R S) := ((local_hom_tfae _).out 1 3).mpr hm.le
  exact .of_flat_of_isLocalHom

/-- A map of discrete valuation rings preserving a uniformizer preserves normalized
additive valuations, including the value at zero. -/
theorem addVal_algebraMap_of_map_maximalIdeal_eq (x : R) :
    _root_.IsDiscreteValuationRing.addVal S (algebraMap R S x) =
      _root_.IsDiscreteValuationRing.addVal R x := by
  have := faithfullyFlat_of_map_maximalIdeal_eq hm
  have : IsLocalHom (algebraMap R S) := ((local_hom_tfae _).out 1 3).mpr hm.le
  have he : (maximalIdeal S).ramificationIdx R = 1 :=
    ramificationIdx_eq_of_map_maximalIdeal_eq_pow (by rw [pow_one, hm])
  rw [addVal_algebraMap, he, one_smul]

end Extension

/-- **A local étale extension of a discrete valuation ring is a discrete valuation ring.** If `S`
is an étale `R`-algebra which is a local ring, and `R → S` is a local homomorphism, then `S` is a
discrete valuation ring in which every uniformizer of `R` remains a uniformizer. -/
theorem exists_isDiscreteValuationRing_of_etale [IsLocalRing S] [Algebra.Etale R S]
    [IsLocalHom (algebraMap R S)] :
    ∃ (_ : IsDomain S) (_ : IsDiscreteValuationRing S),
      ∀ π : R, Irreducible π → Irreducible (algebraMap R S π) := by
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing R S
  have h := Algebra.FormallyUnramified.map_maximalIdeal (R := R) (S := S)
  have : _root_.IsRegularLocalRing S := IsRegularLocalRing.of_flat_of_map_maximalIdeal_eq h
  have : IsDiscreteValuationRing S := of_flat_of_map_maximalIdeal_eq h
  exact ⟨inferInstance, inferInstance,
    fun _ hπ ↦ irreducible_algebraMap_of_map_maximalIdeal_eq h hπ⟩

/-- **An étale algebra over a discrete valuation ring is a discrete valuation ring around a point
of its special fibre.** Let `S` be an étale algebra over the discrete valuation ring `R` and `p` a
prime of `S` lying over the maximal ideal of `R`. Then for some `g ∉ p` the localization `S[1/g]`
is the localization of `S` at `p`; it is a discrete valuation ring, étale over `R` with local
structure map, in which every uniformizer of `R` remains a uniformizer.

Geometrically, the point `p` of `Spec S` has a principal open neighbourhood which is the spectrum
of a discrete valuation ring étale over `R`: an étale extension of discrete valuation rings. -/
theorem exists_notMem_isLocalization_atPrime_away_of_etale [Algebra.Etale R S] (p : Ideal S)
    [p.IsPrime] (hp : p.comap (algebraMap R S) = maximalIdeal R) :
    ∃ g ∉ p, IsLocalization.AtPrime (Localization.Away g) p ∧
      ∃ (_ : IsDomain (Localization.Away g)) (_ : IsDiscreteValuationRing (Localization.Away g)),
        IsLocalHom (algebraMap R (Localization.Away g)) ∧
          ∀ π : R, Irreducible π → Irreducible (algebraMap R (Localization.Away g) π) := by
  -- `S` is quasi-finite over `R`, which has two primes, so `S` has finitely many primes.
  have : Finite (PrimeSpectrum S) := Algebra.QuasiFinite.finite_primeSpectrum R S
  obtain ⟨g, hg, _⟩ := PrimeSpectrum.exists_notMem_isLocalization_atPrime_away ⟨p, ‹_›⟩
  have : IsLocalRing (Localization.Away g) := IsLocalization.AtPrime.isLocalRing _ p
  have : IsLocalHom (algebraMap R (Localization.Away g)) := by
    have h := IsLocalization.AtPrime.under_maximalIdeal (Localization.Away g) p
    rw [Ideal.under_def] at h
    refine ((local_hom_tfae _).out 1 5).mpr ?_
    rw [IsScalarTower.algebraMap_eq R S (Localization.Away g), ← Ideal.comap_comap, h, hp]
  obtain ⟨_, _, hπ⟩ := exists_isDiscreteValuationRing_of_etale (R := R) (S := Localization.Away g)
  exact ⟨g, hg, ‹_›, ‹_›, ‹_›, ‹_›, hπ⟩

/-- **Every finite separable extension of the residue field of a discrete valuation ring lifts to
an étale extension of discrete valuation rings.** For a discrete valuation ring `R` with residue
field `k` and a finite separable field extension `L / k`, there is a discrete valuation ring `R'`
which is a finite étale `R`-algebra, with `R → R'` a local homomorphism, whose residue field is
isomorphic to `L` as a `k`-algebra, and in which every uniformizer of `R` remains a uniformizer.
One may take `R' = R[X] ⧸ (g)` for a monic lift `g` of the minimal polynomial of a primitive
element of `L / k`. -/
theorem exists_etale_residueField_algEquiv (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (L : Type*) [Field L] [Algebra (ResidueField R) L]
    [FiniteDimensional (ResidueField R) L] [Algebra.IsSeparable (ResidueField R) L] :
    ∃ (R' : Type u) (_ : CommRing R') (_ : IsDomain R') (_ : IsDiscreteValuationRing R')
      (_ : Algebra R R') (_ : IsLocalHom (algebraMap R R')),
      Module.Finite R R' ∧ Algebra.Etale R R' ∧
        (∀ π : R, Irreducible π → Irreducible (algebraMap R R' π)) ∧
        Nonempty (ResidueField R' ≃ₐ[ResidueField R] L) := by
  obtain ⟨R', _, _, _, _, hfin, hetale, he⟩ := IsLocalRing.exists_etale_residueField_algEquiv R L
  obtain ⟨_, _, hπ⟩ := exists_isDiscreteValuationRing_of_etale (R := R) (S := R')
  exact ⟨R', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hfin,
    hetale, hπ, he⟩

end TauCeti.IsDiscreteValuationRing
