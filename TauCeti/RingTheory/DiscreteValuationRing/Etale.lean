/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.RingTheory.DiscreteValuationRing.Flat
public import TauCeti.RingTheory.LocalRing.Etale
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Unramified.LocalStructure
import TauCeti.RingTheory.AdicCompletion.Regular.Basis
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.RegularLocalRing.Flat
import TauCeti.RingTheory.Spectrum.Prime.Finite

/-!
# Étale extensions of a discrete valuation ring with prescribed residue field

Let `R` be a discrete valuation ring with uniformizer `π` and residue field `k`. Every finite
separable extension of `k` arises as the residue field extension of a finite étale extension
of discrete valuation rings `R → R'` in which `π` remains a uniformizer. To show that a local
étale extension is a discrete valuation ring, we apply the flatness criterion
`TauCeti.IsDiscreteValuationRing.of_flat_of_map_maximalIdeal_eq` from
`TauCeti.RingTheory.DiscreteValuationRing.Flat`.

Such extensions are the base changes in étale-local statements over a discrete valuation ring:
they enlarge the residue field, for instance to make a closed point of the special fibre of a
scheme over `R` rational, without ramifying `R`, so that orders of vanishing measured by `π` are
unchanged.

An extension that may be ramified is formally étale after inverting a uniformizer if the extension
of fraction fields is separable algebraic. In characteristic zero every algebraic extension of
fraction fields is separable, in particular every finite one.

## Main results

* `TauCeti.IsDiscreteValuationRing.exists_isDiscreteValuationRing_of_etale`: a local étale
  extension of a discrete valuation ring, with local structure map, is a discrete valuation ring
  in which every uniformizer of `R` remains a uniformizer.
* `TauCeti.IsDiscreteValuationRing.exists_notMem_isLocalization_atPrime_away_of_etale`: an étale
  algebra over a discrete valuation ring is, after inverting one element, a discrete valuation ring
  around any point of its special fibre.
* `TauCeti.IsDiscreteValuationRing.exists_etale_residueField_algEquiv`: every finite separable
  extension of the residue field is the residue field of a finite étale extension of discrete
  valuation rings in which every uniformizer of `R` remains a uniformizer.
* `TauCeti.IsDiscreteValuationRing.formallyEtale_localizationAway_of_isSeparable`,
  `TauCeti.IsDiscreteValuationRing.formallyEtale_localizationAway_of_charZero`: an extension of
  discrete valuation rings which is separable algebraic on fraction fields, for instance a finite
  one in characteristic zero, is formally étale after inverting a uniformizer of the larger ring.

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

/-- **A separable algebraic extension of discrete valuation rings is formally étale after inverting
a uniformizer.** Let `S` be a Noetherian local domain whose maximal ideal is generated by `s`. If
the fraction field `L` of `S` is separable algebraic over the fraction field `K` of `A`, then
`S[1/s]` is formally étale over `A`. If `S` is a field, then `S[1/s]` is zero. -/
theorem formallyEtale_localizationAway_of_isSeparable {A S : Type*} (K L : Type*) [CommRing A]
    [CommRing S] [IsLocalRing S] [IsNoetherianRing S] [Algebra A S] [Field K] [Algebra A K]
    [IsFractionRing A K] [Field L] [Algebra S L] [IsFractionRing S L] [Algebra A L]
    [IsScalarTower A S L] [Algebra K L] [IsScalarTower A K L] [Algebra.IsSeparable K L] {s : S}
    (hs : maximalIdeal S = Ideal.span {s}) : Algebra.FormallyEtale A (Localization.Away s) := by
  have : IsDomain S := (IsFractionRing.injective S L).isDomain _
  by_cases hs₀ : s = 0
  · have := IsLocalization.subsingleton (S := Localization.Away s) (M := .powers s)
      ⟨1, by simpa using hs₀⟩
    infer_instance
  have hS : ¬IsField S := by rwa [isField_iff_maximalIdeal_eq, hs, Ideal.span_singleton_eq_bot]
  have : IsDiscreteValuationRing S := ((IsDiscreteValuationRing.TFAE S hS).out 1 5).mpr
    (⟨s, hs⟩ : (maximalIdeal S).IsPrincipal)
  -- So `S[1/s]` is the fraction field of `S`, and `A → K → L` are both formally étale.
  have : IsLocalization.Away s L :=
    (IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal s hs₀
      hs).isLocalizationAway_fractionRing
  have : Algebra.FormallyEtale A K := .of_isLocalization (nonZeroDivisors A)
  have : Algebra.FormallyEtale K L := .of_isSeparable K L
  have : Algebra.FormallyEtale A L := .comp A K L
  exact .of_equiv ((IsLocalization.algEquiv (.powers s) L (Localization.Away s)).restrictScalars A)

/-- **A finite extension of a discrete valuation ring of characteristic zero is formally étale after
inverting a uniformizer.** The extension `S` only has to be a local ring whose maximal ideal is
generated by an element `s`. If `s` is nilpotent, then `S[1/s]` is zero. -/
theorem formallyEtale_localizationAway_of_charZero (R : Type*) {S : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CharZero R] [CommRing S] [IsLocalRing S] [Algebra R S]
    [Module.Finite R S] {s : S} (hs : maximalIdeal S = Ideal.span {s}) :
    Algebra.FormallyEtale R (Localization.Away s) := by
  have : IsNoetherianRing S := .of_finite R S
  by_cases hs₀ : s ∈ nonZeroDivisors S
  · have : _root_.IsRegularLocalRing S :=
      IsRegularLocalRing.of_maximalIdeal_eq_span_singleton hs₀ hs
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
    have : IsHausdorff (Ideal.span {ϖ}) R := hϖ.maximalIdeal_eq ▸ inferInstance
    have : Module.Free R S :=
      Module.free_of_maximalIdeal_eq_span_singleton hϖ.maximalIdeal_eq hs hs₀
    let : Algebra (FractionRing R) (FractionRing S) := FractionRing.liftAlgebra R _
    exact formallyEtale_localizationAway_of_isSeparable (FractionRing R) (FractionRing S) hs
  · -- A nonzero element killed by `s` is a unit times a power of `s`, so `s` is nilpotent.
    obtain ⟨a, ha, ha₀⟩ : ∃ a, a * s = 0 ∧ a ≠ 0 := by
      simpa [mem_nonZeroDivisors_iff_right] using hs₀
    have hfin : FiniteMultiplicity s a := by
      by_contra h
      rw [FiniteMultiplicity.not_iff_forall] at h
      have h : a ∈ ⨅ n, maximalIdeal S ^ n := by
        simpa [hs, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using h
      rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal S).ne_top] at h
      exact ha₀ h
    obtain ⟨c, hc, hsc⟩ := hfin.exists_eq_pow_mul_and_not_dvd
    have hcu : IsUnit c := by_contra fun h ↦ hsc (Ideal.mem_span_singleton.1 (hs ▸ h))
    have hnil : s ^ (multiplicity s a + 1) = 0 := by
      rw [← hcu.mul_left_eq_zero, pow_succ, mul_right_comm, ← hc, ha]
    have := IsLocalization.subsingleton (S := Localization.Away s) (M := .powers s) ⟨_, hnil⟩
    infer_instance

end TauCeti.IsDiscreteValuationRing
