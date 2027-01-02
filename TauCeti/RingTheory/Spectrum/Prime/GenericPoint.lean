/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Ideal.Height

import Mathlib.Topology.AlexandrovDiscrete
import TauCeti.RingTheory.Ideal.Height
import TauCeti.RingTheory.Spectrum.Prime.GenericFreeness
import TauCeti.RingTheory.Spectrum.Prime.ValuationRing

/-!
# Openness of the generic point

The openness criterion for a valuation domain only requires comparability of prime ideals.
For a domain that is not a field and whose primes form a chain,
`TauCeti.PrimeSpectrum.isOpen_singleton_bot_iff_exists_height_eq_one` characterizes openness of the
singleton generic point by the existence of a prime of height one.

For every nonfield domain, `TauCeti.PrimeSpectrum.exists_height_eq_one_of_isOpen_singleton_bot`
gives the forward implication. If a height-one prime is comparable with every prime,
`TauCeti.PrimeSpectrum.basicOpen_eq_singleton_bot_of_height_eq_one` shows that the principal
open of each of its nonzero elements is the singleton generic point.

The generic point of a domain with finitely many prime ideals, such as a local domain of dimension
at most one, is open (`TauCeti.PrimeSpectrum.isOpen_singleton_bot_of_finite_primeSpectrum`).

The generic point of a nonfield domain is not closed
(`TauCeti.PrimeSpectrum.not_isClosed_singleton_bot`).

A field containing a domain is not free over it at any prime other than the generic point
(`Module.freeLocus_subset_singleton_bot`). By generic freeness, the generic point of a domain which
embeds in a field of finite type over it is therefore open
(`TauCeti.PrimeSpectrum.isOpen_singleton_bot_of_finiteType`). So a homomorphism
of finite type from a ring `R` to a field gives a locally closed point of `Spec R`
(`RingHom.FiniteType.isLocallyClosed_singleton_comap`).

## References

* Peter Scholze, *Étale cohomology of diamonds*, §2, for the context of pro-constructible subsets.
* Mathlib, `PrimeSpectrum.isTopologicalBasis_basic_opens`, `Ideal.exists_minimalPrimes_le`
  and `Ideal.height_le_iff` for the prime spectrum criterion.
-/

public section

open PrimeSpectrum

namespace TauCeti.PrimeSpectrum

variable {R : Type*} [CommRing R] [IsDomain R]

/-- The generic point of the spectrum of a domain which is not a field is not closed. -/
theorem not_isClosed_singleton_bot (hR : ¬ IsField R) :
    ¬ IsClosed ({⊥} : Set (PrimeSpectrum R)) := fun h ↦
  Ring.ne_bot_of_isMaximal_of_not_isField ((isClosed_singleton_iff_isMaximal _).1 h) hR asIdeal_bot

/-- Openness of the generic point in a nonfield domain implies the existence of
a height-one prime, without any comparability hypothesis. -/
theorem exists_height_eq_one_of_isOpen_singleton_bot (hR : ¬ IsField R)
    (hopen : IsOpen ({⊥} : Set (PrimeSpectrum R))) :
    ∃ p : PrimeSpectrum R, p.asIdeal.height = 1 := by
  obtain ⟨_, ⟨f, rfl⟩, hf, hsub⟩ :=
    isTopologicalBasis_basic_opens.exists_subset_of_mem_open (Set.mem_singleton ⊥) hopen
  have hf0 : f ∉ (⊥ : Ideal R) := by
    simpa only [asIdeal_bot] using (mem_basicOpen f ⊥).mp hf
  have : Nontrivial (PrimeSpectrum R) :=
    not_subsingleton_iff_nontrivial.mp (subsingleton_iff_isField_of_isReduced.not.mpr hR)
  obtain ⟨x, hx⟩ := exists_ne (⊥ : PrimeSpectrum R)
  have hxf : f ∈ x.asIdeal := by
    by_contra h
    exact hx (hsub ((mem_basicOpen f x).mpr h))
  obtain ⟨p, hp, _⟩ := Ideal.exists_minimalPrimes_le
    ((Ideal.span_singleton_le_iff_mem _).mpr hxf)
  have := hp.isPrime
  refine ⟨⟨p, hp.isPrime⟩, le_antisymm ?_ ?_⟩
  · refine (Ideal.height_le_iff (n := 1)).mpr fun q hq hlt => ?_
    have hqf : f ∉ q := fun hx =>
      hlt.not_ge (hp.2 ⟨hq, (Ideal.span_singleton_le_iff_mem _).mpr hx⟩ hlt.le)
    have eq : (⟨q, hq⟩ : PrimeSpectrum R) = ⊥ := hsub ((mem_basicOpen f ⟨q, hq⟩).mpr hqf)
    have hqb : q = ⊥ := by
      simpa only [asIdeal_bot] using congrArg asIdeal eq
    simp [hqb]
  · exact Ideal.one_le_height_of_mem_minimalPrimes_span_singleton
      (by simpa [IsDomain.minimalPrimes_eq_singleton_bot] using hf0) hp

/-- If a height-one prime is comparable with every prime, each of its nonzero elements
defines the singleton generic point as a principal open. -/
theorem basicOpen_eq_singleton_bot_of_height_eq_one
    {p : PrimeSpectrum R} (hchain : ∀ q : PrimeSpectrum R, q ≤ p ∨ p ≤ q)
    (hp : p.asIdeal.height = 1) {f : R}
    (hf : f ∈ p.asIdeal) (hf0 : f ∉ (⊥ : Ideal R)) :
    (basicOpen f : Set (PrimeSpectrum R)) = {⊥} := by
  ext q
  rw [SetLike.mem_coe, mem_basicOpen, Set.mem_singleton_iff]
  constructor
  · intro hq
    have hn : ¬ p ≤ q := fun h => hq ((asIdeal_le_asIdeal p q).mpr h hf)
    have hlt : q < p := lt_of_le_not_ge ((hchain q).resolve_right hn) hn
    have hh := (Ideal.height_le_iff (n := 1)).mp hp.le q.asIdeal q.isPrime
      ((asIdeal_lt_asIdeal q p).mpr hlt)
    apply PrimeSpectrum.ext
    simpa only [asIdeal_bot, Nat.cast_one, Order.lt_one_iff,
      Ideal.height_eq_zero_iff_eq_bot] using hh
  · rintro rfl
    simpa only [asIdeal_bot] using hf0

/-- In a domain that is not a field and whose prime ideals are totally ordered by inclusion,
the singleton of the generic point is open if and only if a prime of height one exists. -/
theorem isOpen_singleton_bot_iff_exists_height_eq_one (hR : ¬ IsField R)
    (hchain : ∀ p q : PrimeSpectrum R, p ≤ q ∨ q ≤ p) :
    IsOpen ({⊥} : Set (PrimeSpectrum R)) ↔ ∃ p : PrimeSpectrum R, p.asIdeal.height = 1 := by
  refine ⟨exists_height_eq_one_of_isOpen_singleton_bot hR, ?_⟩
  rintro ⟨p, hp⟩
  obtain ⟨f, hf, hf0⟩ := exists_mem_notMem_of_lt
    (bot_lt_iff_ne_bot.mpr (Ideal.ne_bot_of_height_eq_one hp))
  exact basicOpen_eq_singleton_bot_of_height_eq_one (fun q => hchain q p) hp hf hf0 ▸
    (basicOpen f).isOpen

example [ValuationRing R] (hR : ¬ IsField R) :
    IsOpen ({⊥} : Set (PrimeSpectrum R)) ↔ ∃ p : PrimeSpectrum R, p.asIdeal.height = 1 :=
  isOpen_singleton_bot_iff_exists_height_eq_one hR le_total

example (hR : IsField R) : IsOpen ({⊥} : Set (PrimeSpectrum R)) := by
  have := subsingleton_iff_isField_of_isReduced.mpr hR
  exact isOpen_discrete _

/-- The generic point of the spectrum of a domain with finitely many prime ideals is open. This
applies to local domains of dimension at most one, by `PrimeSpectrum.finite_of_krullDimLE_one`. -/
theorem isOpen_singleton_bot_of_finite_primeSpectrum (R : Type*) [CommRing R] [IsDomain R]
    [Finite (PrimeSpectrum R)] : IsOpen ({⊥} : Set (PrimeSpectrum R)) := by
  -- A subset of a finite space is open when it is stable under generization.
  refine isOpen_iff_forall_specializes.2 ?_
  rintro p _ h rfl
  exact le_bot_iff.1 ((le_iff_specializes p ⊥).2 h)

/-- If a domain `A` embeds in a field `K` which is of finite type as an `A`-algebra, then the
generic point of `Spec A` is open. -/
theorem isOpen_singleton_bot_of_finiteType (A K : Type*) [CommRing A] [IsDomain A] [Field K]
    [Algebra A K] [FaithfulSMul A K] [Algebra.FiniteType A K] :
    IsOpen ({⊥} : Set (PrimeSpectrum A)) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ rfl
  exact Filter.mem_of_superset (Module.freeLocus_mem_nhds_bot (B := K) K)
    (Module.freeLocus_subset_singleton_bot A K)

/-- The point of `Spec R` given by a homomorphism of finite type from `R` to a field is locally
closed: it is the generic point of a closed subset in which it is open. -/
theorem _root_.RingHom.FiniteType.isLocallyClosed_singleton_comap {R K : Type*} [CommRing R]
    [Field K] {f : R →+* K} (hf : f.FiniteType) (x : PrimeSpectrum K) :
    IsLocallyClosed {PrimeSpectrum.comap f x} := by
  let I := RingHom.ker f
  let g : R ⧸ I →+* K := RingHom.kerLift f
  have hgf : g.comp (Ideal.Quotient.mk I) = f := RingHom.ext (RingHom.kerLift_mk f)
  have hg : Function.Injective g := RingHom.kerLift_injective f
  algebraize [g]
  have : I.IsPrime := RingHom.ker_isPrime f
  have : FaithfulSMul (R ⧸ I) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hg
  have : Algebra.FiniteType (R ⧸ I) K :=
    RingHom.FiniteType.of_comp_finiteType (f := Ideal.Quotient.mk I) (g := g) (by rwa [hgf])
  have hI := PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective
  have h := (isOpen_singleton_bot_of_finiteType (R ⧸ I) K).isLocallyClosed.image hI.isInducing
    hI.isClosed_range.isLocallyClosed
  have hx : PrimeSpectrum.comap f x = PrimeSpectrum.comap (Ideal.Quotient.mk I) ⊥ := by
    have hgx : PrimeSpectrum.comap g x = ⊥ := PrimeSpectrum.ext <| by
      rw [PrimeSpectrum.comap_asIdeal, Ideal.eq_bot_of_prime x.asIdeal, ← RingHom.ker_eq_comap_bot,
        (RingHom.injective_iff_ker_eq_bot g).1 hg, PrimeSpectrum.asIdeal_bot]
    rw [← hgx, ← PrimeSpectrum.comap_comp_apply, hgf]
  rwa [Set.image_singleton, ← hx] at h

end TauCeti.PrimeSpectrum
