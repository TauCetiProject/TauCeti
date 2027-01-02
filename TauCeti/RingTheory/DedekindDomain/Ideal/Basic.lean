/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.DedekindDomain.Factorization
import TauCeti.RingTheory.UniqueFactorizationDomain.FactorSet
import TauCeti.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import TauCeti.RingTheory.Ideal.Maps
import TauCeti.RingTheory.Ideal.Quotient.Coprime

/-!
# Complements on ideals of a Dedekind domain

This file collects general facts about ideals and height-one primes of a Dedekind domain,
complementing `Mathlib/RingTheory/DedekindDomain/Ideal/Lemmas.lean`. In particular, it develops
the predicate `Ideal.IsPrimeTo I S`, saying that `I` is nonzero and divisible by no prime in `S`,
together with its induction principle `Ideal.IsPrimeTo.induction_on` and its transport
`Ideal.isPrimeTo_comap_iff` along a ring isomorphism.

The predicate is closed under products (`Ideal.isPrimeTo_mul_iff`, its finite form
`Ideal.isPrimeTo_prod_iff`) and powers (`Ideal.isPrimeTo_pow_iff`), and forbidding one more
prime is `Ideal.isPrimeTo_insert_iff`. Complementing a set of primes
turns it into a *support* condition: `IsPrimeTo I Sᶜ` says that every prime factor of `I` lies in
`S`. The two extreme cases are `Ideal.isPrimeTo_univ_iff` (no prime factor at all, so `I = ⊤`) and
`Ideal.isPrimeTo_compl_singleton_iff` (a single allowed prime, so `I` is a prime power), and
`Ideal.IsPrimeTo.exists_eq_pow_mul` splits off one allowed prime at a time. The file also records
the prime-power factorization `Ideal.exists_eq_prod_pow` of an arbitrary nonzero ideal. Together
with the uniqueness statement `Ideal.eq_and_eq_of_pow_mul_eq_pow_mul` and the relative primality
`Ideal.IsPrimeTo.isRelPrime` of ideals supported on complementary sets, these are what turn a
finite set of primes into a finite Euler product in
`TauCeti/NumberTheory/ArithmeticDirichletSeries/EulerProduct/Basic.lean`.

The carrier `IsDedekindDomain.HeightOneSpectrum.primeIdealPow` represents prime powers as nonzero
ideals over any integral domain, with injectivity in the exponent over a Dedekind domain; the
multiplicity of a height-one prime in `P ^ n` is `n` or `0`
(`IsDedekindDomain.HeightOneSpectrum.multiplicity_primeIdealPow_self`,
`IsDedekindDomain.HeightOneSpectrum.multiplicity_primeIdealPow_of_ne`), and multiplicities add
over products of nonzero ideals
(`IsDedekindDomain.HeightOneSpectrum.multiplicity_mul_nonZeroDivisors`).
A nonzero ideal contains a nonzero element with the same multiplicity at a given prime
(`Ideal.exists_mem_multiplicity_span_singleton_eq`).
`Ideal.eventually_isPrimeTo_compl` records that a nonzero ideal is supported on every sufficiently
large finite set of primes. These constructions use only ideal arithmetic, independently of norms.
An element is a unit modulo a nonzero ideal `I` exactly when it lies in no nonzero prime (point of
`HeightOneSpectrum`) containing `I`
(`Ideal.Quotient.isUnit_mk_iff_forall_heightOneSpectrum_notMem`, in any commutative ring); this is
the nonzero-ideal case of `Ideal.Quotient.isUnit_mk_iff_forall_isPrime`. In the same way, an
element and a nonzero element are coprime exactly when no nonzero prime contains both
(`IsDedekindDomain.HeightOneSpectrum.isCoprime_iff_forall_notMem_or_notMem`, in any commutative
ring); this reads the coprimality of two polynomials, such as the invariants `c₄` and `Δ` of a
Weierstrass equation over `k[t]`, as a condition at every closed point.
A nonzero ideal lies in only finitely many height-one primes (`Ideal.finite_heightOneSpectrum_le`),
and so does a nonzero element (`TauCeti.finite_setOf_mem_asIdeal`);
their intersection is its radical (`Ideal.iInf_heightOneSpectrum_eq_radical`, in any commutative
ring), and a power of that intersection lies in the ideal
(`Ideal.exists_iInf_heightOneSpectrum_pow_le`, in any Noetherian ring).
`Ideal.span_singleton_sup_eq` computes `(y) + I = Q` for an element `y` of order one at a prime
`Q ⊇ I` that avoids the other primes containing the nonzero ideal `I`.
`Ideal.eq_of_forall_count_normalizedFactors_eq` recovers a nonzero ideal from the multiplicities
of its prime factors: two nonzero ideals with the same multiplicity at every prime factor of
either are equal.
A member of `IsDedekindDomain.primesOverFinset p B`, that is, a prime factor of the extension to
`B` of an ideal `p`, is a maximal ideal (`Ideal.isMaximal_of_mem_primesOverFinset`).

It also collects how an isomorphism `e : R ≃+* R'` moves ideals: `Ideal.map e` preserves
divisibility (`Ideal.map_dvd_map_iff_of_ringEquiv`, `Ideal.map_pow_dvd_map_iff_of_ringEquiv`,
stated over commutative *semirings*, since the proofs use only that `Ideal.map e` and
`Ideal.map e.symm` are mutually inverse) and factorisation multiplicities
(`Ideal.count_factors_map_of_ringEquiv`), and Mathlib's transport `equivOfRingEquiv e` of height
one primes is `Ideal.map e` on underlying ideals
(`IsDedekindDomain.HeightOneSpectrum.asIdeal_equivOfRingEquiv`). Those four are the ideal-level
input to the adic-valuation transport in
`TauCeti/RingTheory/DedekindDomain/AdicValuation/Transport.lean`; they are adapted from
[AINTLIB](https://github.com/CBirkbeck/AINTLIB) (Apache-2.0), commit `513e83879e2f`,
`projects/HasseWeil/HasseWeil/WeilPairing/DivisorGalois.lean`. The inverse transport
`(equivOfRingEquiv e).symm` is `Ideal.comap e` on underlying ideals
(`IsDedekindDomain.HeightOneSpectrum.asIdeal_equivOfRingEquiv_symm`); a natural number lies in
the transported prime exactly when it lies in the prime itself
(`IsDedekindDomain.HeightOneSpectrum.natCast_mem_asIdeal_equivOfRingEquiv_iff`). The transport
sends the identity, inverses and composites to the identity, inverses and composites
(`IsDedekindDomain.HeightOneSpectrum.equivOfRingEquiv_refl`,
`IsDedekindDomain.HeightOneSpectrum.equivOfRingEquiv_symm`,
`IsDedekindDomain.HeightOneSpectrum.equivOfRingEquiv_trans`), so `equivOfRingEquiv e.symm` carries
back any set of primes that `equivOfRingEquiv e` carries forward
(`IsDedekindDomain.HeightOneSpectrum.image_equivOfRingEquiv_symm`).

In the context of arithmetic Dirichlet series, `Ideal.IsPrimeTo I S` expresses that a nonzero
ideal `I` avoids a set `S` of bad primes; nonzeroness is built into the predicate so that `⊥` is
prime to no set at all.

The file also identifies any height-one prime of a discrete valuation ring with its maximal ideal
(`IsDedekindDomain.HeightOneSpectrum.eq_maximalIdeal`), which is what lets a condition stated at
the height-one primes of such a ring be read as a condition on its valuation. It was split out of
material adapted from Michael Stoll's elliptic-curves formalisation
(`EllipticCurves/Mathlib/AdicCompletionExtension.lean` at commit `66889eada51a`,
Apache 2.0, by Michael Stoll), where it is the step behind `valuation_adicCompletion_algebraMap`.

The theorem `IsDedekindDomain.HeightOneSpectrum.exists_mem_notMem` was split out of material
adapted from Michael Stoll's elliptic-curves formalisation
(`github.com/MichaelStollBayreuth/EllipticCurves`, `EllipticCurves/Mathlib/SIntegers.lean` at
commit `66889eada51a`, Apache 2.0, by Michael Stoll); following this repository's convention for
adapted material, the upstream authorship is credited here rather than in the copyright header.

`IsDedekindDomain.HeightOneSpectrum.comapOfNeBot` and its projection are likewise adapted from that
formalisation (`github.com/MichaelStollBayreuth/EllipticCurves`, `EllipticCurves/Mathlib/Basic.lean`
line 539, at commit `66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e`, Apache 2.0, by Michael Stoll).
The construction is the source's; what changed is the hypothesis — the source and this version
take the nonvanishing of the contraction as a hypothesis, where Mathlib's `HeightOneSpectrum.comap`
instead derives it from surjectivity of the map.

`Ideal.ne_bot_of_comap_ne_bot` plays the role of the source's
`comap_ne_bot_of_comap_comap_ne_bot` (`EllipticCurves/Mathlib/Basic.lean` line 270): it is what
discharges that nonvanishing hypothesis when a prime is contracted through an intermediate ring.
It is stated here in the general form — an arbitrary ideal and an injective ring homomorphism,
with the map producing the ideal dropped, since it plays no role — and proved from Mathlib's
`Ideal.comap_bot_of_injective`.

In a ring where irreducible elements are prime, such as a principal ideal domain, an irreducible
element `q` generates the height-one prime `IsDedekindDomain.HeightOneSpectrum.ofIrreducible`,
and two irreducible elements generate the same prime exactly when they are associated
(`IsDedekindDomain.HeightOneSpectrum.ofIrreducible_eq_ofIrreducible_iff`).
-/

public section

open scoped nonZeroDivisors

namespace Ideal

section CommSemiring

variable {R R' : Type*} [CommSemiring R] [CommSemiring R']

/-- Divisibility of ideals is unchanged by pushing forward along a ring isomorphism: `Ideal.map e`
and `Ideal.map e.symm` are mutually inverse homomorphisms of the semirings of ideals. -/
theorem map_dvd_map_iff_of_ringEquiv (e : R ≃+* R') (I J : Ideal R) :
    Ideal.map (e : R →+* R') I ∣ Ideal.map (e : R →+* R') J ↔ I ∣ J := by
  refine ⟨fun h ↦ ?_, fun h ↦ by
    simpa only [mapHom_apply] using map_dvd (mapHom (e : R →+* R')) h⟩
  simpa only [mapHom_apply, Ideal.map_of_equiv] using
    map_dvd (mapHom (e.symm : R' →+* R)) h

/-- The prime-power divisibility `p ^ n ∣ I` is unchanged by pushing forward along a ring
isomorphism. -/
theorem map_pow_dvd_map_iff_of_ringEquiv (e : R ≃+* R') (p I : Ideal R) (n : ℕ) :
    (Ideal.map (e : R →+* R') p) ^ n ∣ Ideal.map (e : R →+* R') I ↔ p ^ n ∣ I := by
  rw [← Ideal.map_pow]
  exact map_dvd_map_iff_of_ringEquiv e (p ^ n) I

end CommSemiring

section RingEquivDedekind

variable {R R' : Type*} [CommRing R] [IsDedekindDomain R] [CommRing R'] [IsDedekindDomain R']

/-- Multiplicities in the factorisation of an ideal are unchanged by pushing forward along a ring
isomorphism: the number of times `Ideal.map e p` divides `Ideal.map e I` is the number of times
`p` divides `I`. The identity also holds, with both sides `0`, when `p` is not prime or `I = ⊥`. -/
theorem count_factors_map_of_ringEquiv (e : R ≃+* R') {p I : Ideal R} :
    (Associates.mk (Ideal.map (e : R →+* R') p)).count
        (Associates.mk (Ideal.map (e : R →+* R') I)).factors =
      (Associates.mk p).count (Associates.mk I).factors := by
  classical
  by_cases hI : I = ⊥
  · subst hI
    rw [Ideal.map_bot]
    simp only [← zero_eq_bot, Associates.mk_zero, Associates.factors_zero, Associates.count_top]
  by_cases hp : Prime p
  · have hpmap : Prime (Ideal.map (e : R →+* R') p) := Ideal.map_prime_of_equiv e hp hp.ne_zero
    have hI0 : I ≠ 0 := by simpa only [zero_eq_bot] using hI
    have hmkImap : Associates.mk (Ideal.map (e : R →+* R') I) ≠ 0 := Associates.mk_ne_zero.mpr
      (by simpa only [ne_eq, zero_eq_bot,
        map_eq_bot_iff_of_injective (f := (e : R →+* R')) e.injective] using hI)
    have hmkI : Associates.mk I ≠ 0 := Associates.mk_ne_zero.mpr hI0
    -- Both counts are pinned by the same `n ≤ ·` characterisation, through
    -- `prime_pow_dvd_iff_le`.
    have key : ∀ n : ℕ, n ≤ (Associates.mk (Ideal.map (e : R →+* R') p)).count
          (Associates.mk (Ideal.map (e : R →+* R') I)).factors ↔
        n ≤ (Associates.mk p).count (Associates.mk I).factors := fun n ↦ by
      rw [← Associates.prime_pow_dvd_iff_le hmkImap
          (Associates.irreducible_mk.mpr hpmap.irreducible),
        ← Associates.prime_pow_dvd_iff_le hmkI (Associates.irreducible_mk.mpr hp.irreducible),
        ← Associates.mk_pow, ← Associates.mk_pow, Associates.mk_le_mk_iff_dvd,
        Associates.mk_le_mk_iff_dvd]
      exact map_pow_dvd_map_iff_of_ringEquiv e p I n
    exact le_antisymm ((key _).mp le_rfl) ((key _).mpr le_rfl)
  · -- Neither `p` nor `Ideal.map e p` is prime, so both counts are the junk value `0`.
    have hp' : ¬ Prime (Ideal.map (e : R →+* R') p) := fun h ↦ hp <| by
      have := Ideal.map_prime_of_equiv e.symm h h.ne_zero
      -- `Ideal.map_prime_of_equiv` states `Ideal.map` through the isomorphism class coercion; read
      -- it through `RingHom` coercions, as `Ideal.map_of_equiv` is stated.
      change Prime (Ideal.map (e.symm : R' →+* R) (Ideal.map (e : R →+* R') p)) at this
      rwa [Ideal.map_of_equiv] at this
    rw [Associates.count_reducible (mt Associates.irreducible_mk.mp
        (mt (irreducible_iff_prime.mp) hp')),
      Associates.count_reducible (mt Associates.irreducible_mk.mp (mt irreducible_iff_prime.mp hp))]
    rfl

open _root_.IsDedekindDomain UniqueFactorizationMonoid in
/-- The number of times `Ideal.map e p` occurs among the normalized factors of `Ideal.map e I`,
for a ring isomorphism `e`, is the number of times `p` occurs among those of `I`. Both sides are
`0` when `p` is not prime or `I = ⊥`. -/
@[simp]
theorem count_normalizedFactors_map_of_ringEquiv [DecidableEq (Ideal R)] [DecidableEq (Ideal R')]
    (e : R ≃+* R') (p I : Ideal R) :
    (normalizedFactors (I.map (e : R →+* R'))).count (p.map (e : R →+* R')) =
      (normalizedFactors I).count p := by
  rw [← e.idealMapMulEquiv_apply I, ← e.idealMapMulEquiv_apply p,
    normalizedFactors_map_mulEquiv fun J ↦ by rw [normalize_eq, normalize_eq],
    Multiset.count_map_eq_count' e.idealMapMulEquiv _ e.idealMapMulEquiv.injective]

end RingEquivDedekind

section Multiplicity

variable {B : Type*} [CommRing B] [IsDedekindDomain B]

/-- **Distinct nonzero primes have zero multiplicity in one another.** In a Dedekind domain a
nonzero prime is maximal, so `Q ∣ P` would force `Q = P`.

This is the coefficient-level form of "a prime power is supported at one prime": in a weighted
sum over the primes above a fixed ideal, every term but the matching one vanishes. -/
theorem multiplicity_eq_zero_of_isPrime_ne {P Q : Ideal B} (hP0 : P ≠ ⊥) [P.IsPrime]
    [Q.IsPrime] (hne : Q ≠ P) : multiplicity Q P = 0 := by
  refine multiplicity_eq_zero_of_not_dvd fun hdvd => hne ?_
  -- `Q ∣ P` means `P ≤ Q`; `P` is maximal and `Q ≠ ⊤`, so the two agree.
  exact (Ideal.IsMaximal.eq_of_le (‹P.IsPrime›.isMaximal hP0) (Ideal.IsPrime.ne_top ‹Q.IsPrime›)
    (Ideal.dvd_iff_le.mp hdvd)).symm

/-- **Some element of an ideal attains its multiplicity.** For ideals `P` and `I ≠ 0`, some nonzero
`a ∈ I` satisfies `multiplicity P (a) = multiplicity P I`. -/
theorem exists_mem_multiplicity_span_singleton_eq (P : Ideal B) {I : Ideal B} (hI : I ≠ ⊥) :
    ∃ a ∈ I, a ≠ 0 ∧ multiplicity P (span {a}) = multiplicity P I := by
  by_cases hP : IsUnit P
  · obtain ⟨a, haI, ha⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    exact ⟨a, haI, ha, by rw [multiplicity_of_isUnit_left hP, multiplicity_of_isUnit_left hP]⟩
  have h : FiniteMultiplicity P I := .of_not_isUnit hP hI
  -- Some element of `I` lies outside `P ^ (m + 1)`, and its multiplicity is exactly `m`.
  obtain ⟨a, haI, ha⟩ : ∃ a ∈ I, a ∉ P ^ (multiplicity P I + 1) := by
    by_contra! h'
    exact h.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _) (dvd_iff_le.mpr h')
  exact ⟨a, haI, by rintro rfl; exact ha (zero_mem _), multiplicity_eq_of_dvd_of_not_dvd
    ((pow_multiplicity_dvd P I).trans (dvd_span_singleton.mpr haI)) (mt dvd_span_singleton.mp ha)⟩

end Multiplicity

section NormalizedFactors

variable {B : Type*} [CommRing B] [IsDedekindDomain B]

open UniqueFactorizationMonoid in
/-- A prime factor of an ideal of a Dedekind domain is a maximal ideal. -/
theorem isMaximal_of_mem_normalizedFactors {P I : Ideal B} (hP : P ∈ normalizedFactors I) :
    P.IsMaximal :=
  have hPp := prime_of_normalized_factor P hP
  (isPrime_of_prime hPp).isMaximal (by simpa using hPp.ne_zero)

open _root_.IsDedekindDomain UniqueFactorizationMonoid in
/-- In a Dedekind domain `B` that is an algebra over a commutative ring `A`, every member of
`primesOverFinset p B`, that is, every prime factor of the extension to `B` of an ideal `p` of
`A`, is a maximal ideal. -/
theorem isMaximal_of_mem_primesOverFinset {A : Type*} [CommRing A] [Algebra A B] {p : Ideal A}
    {P : Ideal B} (hP : P ∈ primesOverFinset p B) : P.IsMaximal :=
  have hPp := prime_of_factor P (Multiset.mem_toFinset.mp hP)
  (isPrime_of_prime hPp).isMaximal hPp.ne_zero

open UniqueFactorizationMonoid in
/-- In a Dedekind domain, let `I ≠ 0` be an ideal contained in a prime `Q`. An element `y` of order
one at `Q`, and outside every other prime containing `I`, generates `Q` together with `I`:
`(y) + I = Q`. -/
theorem span_singleton_sup_eq {I Q : Ideal B} (hI : I ≠ ⊥) [hQ : Q.IsPrime]
    {y : B} (hyQ : y ∈ Q) (hyQ2 : y ∉ Q ^ 2) (hIQ : I ≤ Q)
    (hy : ∀ P : Ideal B, P.IsPrime → I ≤ P → P ≠ Q → y ∉ P) :
    Ideal.span {y} ⊔ I = Q := by
  classical
  have hy0 : Ideal.span {y} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    rintro rfl
    exact hyQ2 (zero_mem _)
  have hQ0 : Q ≠ ⊥ := ne_bot_of_le_ne_bot hI hIQ
  -- In a Dedekind domain the sup is the greatest common divisor, here `Q` with multiplicity one.
  suffices normalizedFactors (Ideal.span {y}) ∩ normalizedFactors I = {Q} by
    rw [Ideal.sup_eq_prod_inf_factors hy0 hI, this, Multiset.prod_singleton]
  ext P
  rw [Multiset.count_inter, Multiset.count_singleton]
  by_cases hPQ : P = Q
  · subst hPQ
    have h1 : Multiset.count P (normalizedFactors (Ideal.span {y})) = 1 :=
      UniqueFactorizationMonoid.count_normalizedFactors_eq (prime_of_isPrime hQ0 hQ).irreducible
        (normalize_eq P) (by rwa [pow_one, Ideal.dvd_span_singleton])
        (by rwa [Ideal.dvd_span_singleton])
    have h2 : 1 ≤ Multiset.count P (normalizedFactors I) :=
      Multiset.one_le_count_iff_mem.mpr ((Ideal.mem_normalizedFactors_iff hI).mpr ⟨hQ, hIQ⟩)
    rw [h1, ite_eq_left rfl]
    omega
  simp only [hPQ, ↓reduceIte]
  by_cases hP : P ∈ normalizedFactors I
  · obtain ⟨hPp, hle⟩ := (Ideal.mem_normalizedFactors_iff hI).mp hP
    have : Multiset.count P (normalizedFactors (Ideal.span {y})) = 0 :=
      Multiset.count_eq_zero.mpr fun h ↦ hy P hPp hle hPQ
        (((Ideal.mem_normalizedFactors_iff hy0).mp h).2 (Ideal.mem_span_singleton_self y))
    simp [this]
  · simp [Multiset.count_eq_zero.mpr hP]

open UniqueFactorizationMonoid in
/-- Two nonzero ideals of a Dedekind domain are equal as soon as every prime factor of either of
them has the same multiplicity in both. -/
theorem eq_of_forall_count_normalizedFactors_eq [DecidableEq (Ideal B)] {I J : Ideal B}
    (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    (h : ∀ P, P ∈ normalizedFactors I ∨ P ∈ normalizedFactors J →
      (normalizedFactors I).count P = (normalizedFactors J).count P) : I = J := by
  rw [← prod_normalizedFactors_eq_self hI, ← prod_normalizedFactors_eq_self hJ]
  congr 1
  ext P
  by_cases hP : P ∈ normalizedFactors I ∨ P ∈ normalizedFactors J
  · exact h P hP
  · rw [not_or] at hP
    rw [Multiset.count_eq_zero_of_notMem hP.1, Multiset.count_eq_zero_of_notMem hP.2]

end NormalizedFactors

section Injective

/-- If the contraction of `J` along an injective ring homomorphism is nonzero, so is `J` itself.

This is the eliminator that discharges the nonvanishing hypothesis of
`IsDedekindDomain.HeightOneSpectrum.comapOfNeBot` when a prime is contracted through an
intermediate ring: contract all the way down to a base where nonvanishing is already known, and
read the intermediate step off from that. Only injectivity of the *lower* map is needed; the map
producing `J` plays no role, so it does not appear. -/
theorem ne_bot_of_comap_ne_bot {R S F : Type*} [Semiring R] [Semiring S] [FunLike F R S]
    [RingHomClass F R S] (f : F) (hf : Function.Injective f) {J : Ideal S}
    (h : J.comap (f : R →+* S) ≠ ⊥) : J ≠ ⊥ :=
  fun h0 ↦ h (h0 ▸ comap_bot_of_injective (f : R →+* S) hf)

end Injective

section Units

open _root_.IsDedekindDomain

/-- An element is a unit modulo a nonzero ideal `I` exactly when it lies in no nonzero prime
containing `I`. For `I = (2)` in a Dedekind domain, the units modulo `2` are the elements outside
every dyadic prime. The hypothesis `I ≠ ⊥` is needed: in a field the zero ideal lies in no nonzero
prime, but `0` is not a unit. -/
theorem Quotient.isUnit_mk_iff_forall_heightOneSpectrum_notMem {R : Type*} [CommRing R]
    {I : Ideal R} (hI : I ≠ ⊥) {x : R} :
    IsUnit (Quotient.mk I x) ↔ ∀ v : HeightOneSpectrum R, I ≤ v.asIdeal → x ∉ v.asIdeal := by
  -- every prime containing the nonzero ideal `I` is nonzero
  rw [Quotient.isUnit_mk_iff_forall_isPrime]
  exact ⟨fun h v ↦ h v.asIdeal v.isPrime, fun h p hp hIp ↦
    h ⟨p, hp, fun h0 ↦ hI (le_bot_iff.1 (h0 ▸ hIp))⟩ hIp⟩

end Units

end Ideal

namespace IsDedekindDomain.HeightOneSpectrum

section Coprime

variable {R : Type*} [CommRing R]

/-- **Coprimality at the nonzero primes.** In a commutative ring, an element `a` and a nonzero
element `b` are coprime exactly when no nonzero prime ideal contains both of them. For a Dedekind
domain these are the height-one primes. The hypothesis `b ≠ 0` is needed: in a field there are no
height-one primes, but `0` and `0` are not coprime. -/
theorem isCoprime_iff_forall_notMem_or_notMem {a b : R} (hb : b ≠ 0) :
    IsCoprime a b ↔ ∀ v : HeightOneSpectrum R, a ∉ v.asIdeal ∨ b ∉ v.asIdeal := by
  refine ⟨fun h v ↦ (em (a ∈ v.asIdeal)).symm.imp id
    fun ha ↦ Ideal.IsPrime.notMem_of_isCoprime_of_mem h ha, fun h ↦ ?_⟩
  -- a prime containing `a` and `b` is nonzero, as it contains `b`
  refine (Ideal.isCoprime_span_singleton_iff a b).1 <| Ideal.coprime_of_no_prime_ge
    fun P ha hbP hP ↦ ?_
  rw [Ideal.span_singleton_le_iff_mem] at ha hbP
  exact (h ⟨P, hP, fun h0 ↦ hb (by simpa [h0] using hbP)⟩).elim (· ha) (· hbP)

end Coprime

section PrimeIdealPow

variable {R : Type*} [CommRing R] [IsDomain R]

/-- The `e`-th power of a height-one prime, as a nonzero ideal. -/
def primeIdealPow (P : HeightOneSpectrum R) (e : ℕ) : (Ideal R)⁰ :=
  ⟨P.asIdeal ^ e, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero e P.ne_bot)⟩

/-- A prime power, as a nonzero ideal, has the expected underlying ideal. -/
@[simp]
theorem coe_primeIdealPow (P : HeightOneSpectrum R) (e : ℕ) :
    (primeIdealPow P e : Ideal R) = P.asIdeal ^ e :=
  (rfl)

/-- The zeroth power of a height-one prime is the unit ideal in the nonzero-ideal carrier. -/
@[simp]
theorem primeIdealPow_zero (P : HeightOneSpectrum R) : P.primeIdealPow 0 = 1 :=
  Subtype.ext (by simp)

/-- Distinct primes give distinct first powers. -/
theorem primeIdealPow_one_injective :
    Function.Injective fun P : HeightOneSpectrum R ↦ primeIdealPow P 1 := fun P Q h ↦
  HeightOneSpectrum.asIdeal_injective
    (by simpa only [coe_primeIdealPow, pow_one] using
      congrArg (Subtype.val : (Ideal R)⁰ → Ideal R) h)

end PrimeIdealPow

/-- Distinct exponents give distinct powers of a height-one prime of a Dedekind domain. -/
theorem primeIdealPow_injective {R : Type*} [CommRing R] [IsDedekindDomain R]
    (P : HeightOneSpectrum R) : Function.Injective (primeIdealPow P) := fun m n h ↦
  pow_injective_of_not_isUnit P.prime.not_isUnit P.prime.ne_zero
    (by simpa only [coe_primeIdealPow] using congrArg Subtype.val h)

section Multiplicity

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- The multiplicity of a height-one prime `P` in the prime power `P ^ n` is `n`. -/
theorem multiplicity_primeIdealPow_self (P : HeightOneSpectrum R) (n : ℕ) :
    multiplicity P.asIdeal (P.primeIdealPow n : Ideal R) = n := by
  rw [coe_primeIdealPow, multiplicity_pow_self_of_prime P.prime]

/-- A height-one prime `Q` does not occur in a power of a different height-one prime `P`. -/
theorem multiplicity_primeIdealPow_of_ne {P Q : HeightOneSpectrum R} (hQP : Q ≠ P) (n : ℕ) :
    multiplicity Q.asIdeal (P.primeIdealPow n : Ideal R) = 0 := by
  rw [coe_primeIdealPow]
  refine multiplicity_eq_zero_of_not_dvd fun hdvd ↦ hQP ?_
  have hQP' := Q.prime.dvd_of_dvd_pow hdvd
  rw [Q.prime.dvd_prime_iff_associated P.prime, associated_iff_eq] at hQP'
  exact HeightOneSpectrum.ext hQP'

/-- The multiplicity of a height-one prime in a product of nonzero ideals is the sum of its
multiplicities in the factors. -/
theorem multiplicity_mul_nonZeroDivisors (P : HeightOneSpectrum R) (I J : (Ideal R)⁰) :
    multiplicity P.asIdeal ((I * J : (Ideal R)⁰) : Ideal R) =
      multiplicity P.asIdeal (I : Ideal R) + multiplicity P.asIdeal (J : Ideal R) :=
  multiplicity_mul P.prime
    (FiniteMultiplicity.of_prime_left P.prime (nonZeroDivisors.coe_ne_zero (I * J)))

end Multiplicity

section Comap

variable {B C : Type*} [CommRing B] [CommRing C]

/-- The height-one prime of `B` obtained by contracting a height-one prime of `C` along a ring
homomorphism `ψ : B →+* C`, given that the contraction is nonzero.

Mathlib's `IsDedekindDomain.HeightOneSpectrum.comap` is the same construction, but it asks for `ψ`
to be **surjective** and derives the `ne_bot` field from that. `comapOfNeBot` **generalises** it:
the surjective case is recovered by supplying `(Ideal.eq_bot_of_comap_eq_bot' hf).mt w.ne_bot`, and
only the converse fails.

The generality is needed because the maps contracted along here are embeddings into completions —
`R → v.adicCompletionIntegers K` — which are neither surjective, so Mathlib's `comap` does not
apply, nor integral `Algebra` maps, so `HeightOneSpectrum.under` does not either. (`ℤ → ℤ_p` is
flat, not integral.) The `ne_bot` hypothesis has to be supplied by hand.

Adapted from Michael Stoll's `EllipticCurves` (`EllipticCurves/Mathlib/Basic.lean` line 539, Apache
2.0, at commit `66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e`); the `ne_bot`-as-hypothesis formulation
is the source's. -/
def comapOfNeBot (ψ : B →+* C) (w : HeightOneSpectrum C) (hne : w.asIdeal.comap ψ ≠ ⊥) :
    HeightOneSpectrum B where
  asIdeal := w.asIdeal.comap ψ
  isPrime := w.isPrime.comap ψ
  ne_bot := hne

-- `(rfl)` elaborates here, where the definition is visible.
/-- The underlying ideal of `comapOfNeBot` is the contracted ideal. -/
@[simp]
lemma comapOfNeBot_asIdeal (ψ : B →+* C) (w : HeightOneSpectrum C)
    (hne : w.asIdeal.comap ψ ≠ ⊥) :
    (comapOfNeBot ψ w hne).asIdeal = w.asIdeal.comap ψ :=
  (rfl)

end Comap

section RingEquivTransport

variable {R R' : Type*} [CommRing R] [CommRing R']

/-- Mathlib's transport `equivOfRingEquiv e` of height one primes along a ring isomorphism `e`
pushes the underlying ideal forward: `(equivOfRingEquiv e v).asIdeal = Ideal.map e v.asIdeal`. -/
theorem asIdeal_equivOfRingEquiv (e : R ≃+* R') (v : HeightOneSpectrum R) :
    (equivOfRingEquiv e v).asIdeal = Ideal.map (e : R →+* R') v.asIdeal :=
  -- `equivOfRingEquiv` transports a prime by comapping along `e.symm`, and `Ideal.comap_symm`
  -- identifies that comap with the pushforward along `e`.
  Ideal.comap_symm e

/-- The inverse transport `(equivOfRingEquiv e).symm` pulls the underlying ideal back along `e`:
`((equivOfRingEquiv e).symm w).asIdeal = Ideal.comap e w.asIdeal`. -/
theorem asIdeal_equivOfRingEquiv_symm (e : R ≃+* R') (w : HeightOneSpectrum R') :
    ((equivOfRingEquiv e).symm w).asIdeal = Ideal.comap e w.asIdeal := rfl

/-- A natural number lies in the transport of `v` along a ring isomorphism `e` exactly when it lies
in `v`, since `e` fixes the natural numbers: `v` and `equivOfRingEquiv e v` lie over the same
rational prime. -/
theorem natCast_mem_asIdeal_equivOfRingEquiv_iff (e : R ≃+* R') (v : HeightOneSpectrum R)
    (n : ℕ) : (n : R') ∈ (equivOfRingEquiv e v).asIdeal ↔ (n : R) ∈ v.asIdeal := by
  rw [asIdeal_equivOfRingEquiv]
  simpa using Ideal.apply_mem_of_equiv_iff (I := v.asIdeal) (f := e) (x := (n : R))

/-- The identity ring isomorphism induces the identity on height one primes. -/
@[simp]
theorem equivOfRingEquiv_refl : equivOfRingEquiv (RingEquiv.refl R) = Equiv.refl _ :=
  Equiv.ext fun v ↦ HeightOneSpectrum.ext <| by
    rw [asIdeal_equivOfRingEquiv, Equiv.refl_apply, RingEquiv.toRingHom_refl, Ideal.map_id]

/-- Inverting the ring isomorphism inverts the induced bijection of height one primes. -/
@[simp]
theorem equivOfRingEquiv_symm (e : R ≃+* R') :
    (equivOfRingEquiv e).symm = equivOfRingEquiv e.symm :=
  Equiv.ext fun w ↦ HeightOneSpectrum.ext <| by
    rw [asIdeal_equivOfRingEquiv_symm, asIdeal_equivOfRingEquiv, Ideal.map_symm]

/-- Transporting height one primes along a composite of ring isomorphisms is the composite of the
transports. -/
theorem equivOfRingEquiv_trans {R'' : Type*} [CommRing R''] (e : R ≃+* R') (e' : R' ≃+* R'') :
    equivOfRingEquiv (e.trans e') = (equivOfRingEquiv e).trans (equivOfRingEquiv e') :=
  Equiv.ext fun v ↦ HeightOneSpectrum.ext <| by
    rw [Equiv.trans_apply, asIdeal_equivOfRingEquiv, asIdeal_equivOfRingEquiv,
      asIdeal_equivOfRingEquiv, Ideal.map_map, RingEquiv.toRingHom_trans]

/-- If `equivOfRingEquiv e` carries a set `S` of height one primes onto `S'`, then
`equivOfRingEquiv e.symm` carries `S'` back onto `S`. -/
theorem image_equivOfRingEquiv_symm (e : R ≃+* R') {S : Set (HeightOneSpectrum R)}
    {S' : Set (HeightOneSpectrum R')} (hS : equivOfRingEquiv e '' S = S') :
    equivOfRingEquiv e.symm '' S' = S := by
  rw [← hS, ← equivOfRingEquiv_symm, Equiv.symm_image_image]

end RingEquivTransport

section OfIrreducible

variable {R : Type*} [CommRing R] [DecompositionMonoid R]

/-- The height-one prime `(q)` generated by an irreducible element `q` of a ring in which
irreducible elements are prime, such as a principal ideal domain. For `R = K[X]` and `q = X` this
is Mathlib's `Polynomial.idealX`. -/
def ofIrreducible {q : R} (hq : Irreducible q) : HeightOneSpectrum R where
  asIdeal := Ideal.span {q}
  isPrime := (Ideal.span_singleton_prime hq.ne_zero).mpr hq.prime
  ne_bot := Ideal.span_singleton_eq_bot.not.mpr hq.ne_zero

-- `(rfl)` elaborates here, where the definition is visible.
@[simp]
theorem ofIrreducible_asIdeal {q : R} (hq : Irreducible q) :
    (ofIrreducible hq).asIdeal = Ideal.span {q} :=
  (rfl)

/-- Two irreducible elements generate the same height-one prime exactly when they are
associated. -/
@[simp]
theorem ofIrreducible_eq_ofIrreducible_iff {q r : R} (hq : Irreducible q)
    (hr : Irreducible r) : ofIrreducible hq = ofIrreducible hr ↔ Associated q r := by
  rw [HeightOneSpectrum.ext_iff, ofIrreducible_asIdeal, ofIrreducible_asIdeal, le_antisymm_iff,
    Ideal.span_singleton_le_span_singleton, Ideal.span_singleton_le_span_singleton]
  exact ⟨fun h => hq.associated_of_dvd hr h.2, fun h => ⟨h.symm.dvd, h.dvd⟩⟩

end OfIrreducible

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- Distinct height one primes are incomparable: a height one prime is not contained in any
other one, since both are maximal. -/
lemma exists_mem_notMem {v w : HeightOneSpectrum R} (h : w ≠ v) :
    ∃ a ∈ v.asIdeal, a ∉ w.asIdeal := by
  by_contra! hc
  exact h (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top hc).symm)

end IsDedekindDomain.HeightOneSpectrum

namespace Ideal

-- `_root_` disambiguates: inside `namespace Ideal`, a bare `open IsDedekindDomain` would resolve
-- to the `Ideal.IsDedekindDomain` namespace of Mathlib's ramification indices, which the
-- `Factorization` import above makes visible here.
open _root_.IsDedekindDomain

variable {R : Type*} [CommRing R]

/-- An ideal of a Dedekind domain is **prime to** a set `S` of height-one primes when it is
nonzero and no prime of `S` divides it. Nonzeroness is part of the definition, so `⊥` is prime
to no set at all — not even to `∅`. -/
def IsPrimeTo (I : Ideal R) (S : Set (HeightOneSpectrum R)) : Prop :=
  I ≠ ⊥ ∧ ∀ 𝔭 ∈ S, ¬ 𝔭.asIdeal ∣ I

variable {I J : Ideal R} {S T : Set (HeightOneSpectrum R)}

theorem isPrimeTo_iff : IsPrimeTo I S ↔ I ≠ ⊥ ∧ ∀ 𝔭 ∈ S, ¬ 𝔭.asIdeal ∣ I := Iff.rfl

theorem IsPrimeTo.ne_bot (h : IsPrimeTo I S) : I ≠ ⊥ := h.1

theorem IsPrimeTo.not_dvd (h : IsPrimeTo I S) {𝔭 : HeightOneSpectrum R} (h𝔭 : 𝔭 ∈ S) :
    ¬ 𝔭.asIdeal ∣ I := h.2 𝔭 h𝔭

/-- The zero ideal is prime to no set of primes, not even to the empty set. -/
@[simp]
theorem not_isPrimeTo_bot : ¬ IsPrimeTo (⊥ : Ideal R) S := fun h ↦ h.ne_bot rfl

@[simp]
theorem isPrimeTo_empty : IsPrimeTo I ∅ ↔ I ≠ ⊥ := by
  rw [isPrimeTo_iff]
  simp

theorem IsPrimeTo.mono (hST : S ⊆ T) (h : IsPrimeTo I T) : IsPrimeTo I S :=
  ⟨h.ne_bot, fun _𝔭 h𝔭 ↦ h.not_dvd (hST h𝔭)⟩

/-- **Enlarging the set of forbidden primes by one.** An ideal is prime to `insert 𝔭 S` exactly
when it is prime to `S` and not divisible by `𝔭`. -/
@[simp]
theorem isPrimeTo_insert_iff {𝔭 : HeightOneSpectrum R} :
    IsPrimeTo I (insert 𝔭 S) ↔ IsPrimeTo I S ∧ ¬ 𝔭.asIdeal ∣ I := by
  simp only [isPrimeTo_iff, Set.forall_mem_insert]
  tauto

/-- **Being prime to a set of primes transports along a ring isomorphism.** An ideal pulled back
along `e : R ≃+* A` is prime to `T` exactly when the ideal itself is prime to the image of `T`
under the induced bijection of height-one spectra. -/
theorem isPrimeTo_comap_iff {A : Type*} [CommRing A] (e : R ≃+* A)
    {I : Ideal A} {T : Set (HeightOneSpectrum R)} :
    IsPrimeTo (I.comap (e : R →+* A)) T ↔
      IsPrimeTo I (HeightOneSpectrum.equivOfRingEquiv e '' T) := by
  have hbot : I.comap (e : R →+* A) = ⊥ ↔ I = ⊥ := by
    rw [← Ideal.map_symm, Ideal.map_eq_bot_iff_of_injective e.symm.injective]
  have hdvd (𝔭 : HeightOneSpectrum R) :
      𝔭.asIdeal ∣ I.comap (e : R →+* A) ↔ (HeightOneSpectrum.equivOfRingEquiv e 𝔭).asIdeal ∣ I := by
    rw [← Ideal.map_dvd_map_iff_of_ringEquiv e, ← HeightOneSpectrum.asIdeal_equivOfRingEquiv,
      Ideal.map_comap_of_surjective (e : R →+* A) e.surjective I]
  simp only [isPrimeTo_iff, ne_eq, hbot, Set.forall_mem_image, hdvd]

/-- The intersection of the height-one primes containing a nonzero ideal `I` is the radical of
`I`, since every prime containing `I` is nonzero. -/
theorem iInf_heightOneSpectrum_eq_radical (hI : I ≠ ⊥) :
    (⨅ v : {v : HeightOneSpectrum R // I ≤ v.asIdeal}, v.val.asIdeal) = I.radical := by
  refine le_antisymm ?_ (le_iInf fun v ↦ v.val.isPrime.radical_le_iff.mpr v.property)
  rw [radical_eq_sInf]
  refine le_sInf fun P ⟨hIP, hP⟩ ↦ ?_
  exact iInf_le_of_le ⟨⟨P, hP, ne_bot_of_le_ne_bot hI hIP⟩, hIP⟩ le_rfl

/-- A power of the intersection of the height-one primes containing a nonzero ideal `I` of a
Noetherian ring lies in `I`. -/
theorem exists_iInf_heightOneSpectrum_pow_le [IsNoetherianRing R] (hI : I ≠ ⊥) :
    ∃ k : ℕ, (⨅ v : {v : HeightOneSpectrum R // I ≤ v.asIdeal}, v.val.asIdeal) ^ k ≤ I := by
  rw [iInf_heightOneSpectrum_eq_radical hI]
  exact exists_radical_pow_le_of_fg _ (IsNoetherian.noetherian _)

variable [IsDedekindDomain R]

/-- Every nonzero ideal is eventually supported: a sufficiently large finite set of height-one
primes contains all its finitely many prime divisors. -/
theorem eventually_isPrimeTo_compl (hI : I ≠ ⊥) :
    ∀ᶠ S : Finset (HeightOneSpectrum R) in Filter.atTop,
      IsPrimeTo I (S : Set (HeightOneSpectrum R))ᶜ := by
  classical
  have hfinite := Ideal.finite_factors hI
  filter_upwards [Filter.eventually_ge_atTop hfinite.toFinset] with S hS
  rw [isPrimeTo_iff]
  exact ⟨hI, fun P hP hPdvd ↦ hP (hS (hfinite.mem_toFinset.mpr hPdvd))⟩

@[simp]
theorem isPrimeTo_top : IsPrimeTo (⊤ : Ideal R) S := by
  refine ⟨top_ne_bot, fun 𝔭 _ hdvd ↦ 𝔭.prime.not_isUnit ?_⟩
  exact isUnit_of_dvd_one (by simpa [Ideal.one_eq_top] using hdvd)

/-- **Being prime to `S` is multiplicative.** A product of ideals is prime to `S` exactly when
both factors are: neither factor may vanish, and a prime of `S` divides the product exactly when
it divides one of the factors. -/
@[simp]
theorem isPrimeTo_mul_iff : IsPrimeTo (I * J) S ↔ IsPrimeTo I S ∧ IsPrimeTo J S := by
  simp only [IsPrimeTo, ne_eq, Ideal.mul_eq_bot, not_or]
  refine ⟨fun ⟨h0, h⟩ ↦ ⟨⟨h0.1, fun 𝔭 h𝔭 hdvd ↦ h 𝔭 h𝔭 (hdvd.mul_right _)⟩,
    ⟨h0.2, fun 𝔭 h𝔭 hdvd ↦ h 𝔭 h𝔭 (hdvd.mul_left _)⟩⟩, fun ⟨hI, hJ⟩ ↦ ⟨⟨hI.1, hJ.1⟩, ?_⟩⟩
  intro 𝔭 h𝔭 hdvd
  rcases 𝔭.prime.dvd_mul.mp hdvd with h | h
  · exact hI.2 𝔭 h𝔭 h
  · exact hJ.2 𝔭 h𝔭 h

/-- A height-one prime ideal is prime to `S` exactly when its spectrum point is not in `S`. -/
@[simp]
theorem isPrimeTo_asIdeal_iff {𝔭 : HeightOneSpectrum R} :
    IsPrimeTo 𝔭.asIdeal S ↔ 𝔭 ∉ S := by
  refine ⟨fun h h𝔭 ↦ h.not_dvd h𝔭 dvd_rfl, fun h𝔭 ↦ ⟨𝔭.ne_bot, fun 𝔮 h𝔮 hdvd ↦ h𝔭 ?_⟩⟩
  exact HeightOneSpectrum.asIdeal_injective
    ((prime_dvd_prime_iff_eq 𝔮.prime 𝔭.prime).mp hdvd) ▸ h𝔮

/-- **Induction on ideals prime to `S`.** Such an ideal is a finite product of height-one
primes outside `S`, so a property holding at `⊤` and stable under multiplication by a
height-one prime outside `S` holds for all of them. -/
@[elab_as_elim]
theorem IsPrimeTo.induction_on {motive : Ideal R → Prop} (h : IsPrimeTo I S)
    (top : motive ⊤)
    (mul_prime : ∀ (𝔭 : HeightOneSpectrum R) (J : Ideal R), 𝔭 ∉ S →
      IsPrimeTo J S → motive J → motive (𝔭.asIdeal * J)) :
    motive I := by
  revert h
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact fun h ↦ absurd rfl h.ne_bot
  | h₂ x hx => exact fun _ ↦ (Ideal.isUnit_iff.mp hx) ▸ top
  | h₃ J p _ hp ih =>
      intro hprime
      have hJ : IsPrimeTo J S := (isPrimeTo_mul_iff.mp hprime).2
      have hbad : HeightOneSpectrum.ofPrime hp ∉ S :=
        fun h ↦ hprime.2 _ h (dvd_mul_right p J)
      exact mul_prime (HeightOneSpectrum.ofPrime hp) J hbad hJ (ih hJ)

/-- Powers of an ideal prime to `S` are again prime to `S`. -/
theorem IsPrimeTo.pow (h : IsPrimeTo I S) (n : ℕ) : IsPrimeTo (I ^ n) S := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact isPrimeTo_mul_iff.mpr ⟨ih, h⟩

/-- A nonzero power of an ideal is prime to `S` exactly when the ideal is. -/
@[simp]
theorem isPrimeTo_pow_iff {n : ℕ} (hn : n ≠ 0) : IsPrimeTo (I ^ n) S ↔ IsPrimeTo I S := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.pow n⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [pow_succ] at h
  exact (isPrimeTo_mul_iff.mp h).2

/-- **Being prime to `S` passes to finite products.** A finite product of ideals is prime to `S`
exactly when every factor is; the empty product is `⊤`, which is prime to everything. -/
@[simp]
theorem isPrimeTo_prod_iff {ι : Type*} {t : Finset ι} {I : ι → Ideal R} :
    IsPrimeTo (∏ i ∈ t, I i) S ↔ ∀ i ∈ t, IsPrimeTo (I i) S := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
      rw [Finset.prod_insert hi, isPrimeTo_mul_iff, ih, Finset.forall_mem_insert]

/-- An ideal divisible by no height-one prime at all is the unit ideal. -/
@[simp]
theorem isPrimeTo_univ_iff : IsPrimeTo I Set.univ ↔ I = ⊤ := by
  refine ⟨fun h ↦ h.induction_on rfl fun 𝔭 _ h𝔭 _ _ ↦ absurd (Set.mem_univ 𝔭) h𝔭, ?_⟩
  rintro rfl
  exact isPrimeTo_top

/-- An ideal divisible by no height-one prime other than `𝔭` is a power of `𝔭`. -/
theorem isPrimeTo_compl_singleton_iff {𝔭 : HeightOneSpectrum R} :
    IsPrimeTo I {𝔭}ᶜ ↔ ∃ n : ℕ, I = 𝔭.asIdeal ^ n := by
  constructor
  · intro h
    refine h.induction_on ⟨0, by simp⟩ ?_
    rintro 𝔮 J h𝔮 - ⟨n, rfl⟩
    rw [Set.notMem_compl_iff, Set.mem_singleton_iff] at h𝔮
    exact ⟨n + 1, by rw [h𝔮, pow_succ']⟩
  · rintro ⟨n, rfl⟩
    exact (isPrimeTo_asIdeal_iff.mpr (by simp)).pow n

/-- **Ideals supported on complementary sets of primes are relatively prime.** -/
theorem IsPrimeTo.isRelPrime (hI : IsPrimeTo I S) (hJ : IsPrimeTo J Sᶜ) : IsRelPrime I J := by
  refine (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors
    (by simpa using hI.ne_bot)).mpr fun d hdI hdJ hd ↦ ?_
  have h𝔭 : HeightOneSpectrum.ofPrime hd ∉ Sᶜ := fun h ↦ hJ.not_dvd h hdJ
  exact hI.not_dvd (Set.notMem_compl_iff.mp h𝔭) hdI

/-- **Every nonzero ideal is a finite product of prime powers.** This produces the prime-power
factorizations consumed by multiplicativity statements such as
`TauCeti.IdealArithmeticFunction.IsMultiplicative.map_prod_pow`. -/
theorem exists_eq_prod_pow (hI : I ≠ ⊥) :
    ∃ (S : Finset (HeightOneSpectrum R)) (e : HeightOneSpectrum R → ℕ),
      I = ∏ 𝔭 ∈ S, 𝔭.asIdeal ^ e 𝔭 := by
  classical
  -- Mathlib's `finprod_heightOneSpectrum_factorization` is the same product over *all* height-one
  -- primes; its multiplicative support is finite, and restricting to it gives a `Finset` product.
  have hI0 : I ≠ 0 := by simpa using hI
  have hfin : (Function.mulSupport fun 𝔭 : HeightOneSpectrum R ↦ 𝔭.maxPowDividing I).Finite :=
    Ideal.hasFiniteMulSupport I
  have hprod := finprod_eq_finsetProd_of_mulSupport_subset
    (fun 𝔭 : HeightOneSpectrum R ↦ 𝔭.maxPowDividing I) (s := hfin.toFinset) (by simp)
  exact ⟨hfin.toFinset, fun 𝔭 ↦ multiplicity 𝔭.asIdeal I,
    (Ideal.finprod_heightOneSpectrum_factorization hI0).symm.trans hprod⟩

/-- **Splitting off one allowed prime.** An ideal all of whose prime factors lie in `insert 𝔭 S`
is a power of `𝔭` times an ideal all of whose prime factors lie in `S`. -/
theorem IsPrimeTo.exists_eq_pow_mul {𝔭 : HeightOneSpectrum R} (h : IsPrimeTo I (insert 𝔭 S)ᶜ) :
    ∃ (n : ℕ) (J : Ideal R), IsPrimeTo J Sᶜ ∧ I = 𝔭.asIdeal ^ n * J := by
  have hmax := 𝔭.isMaximal
  obtain ⟨Q, hQsup, heq⟩ := Ideal.eq_prime_pow_mul_coprime h.ne_bot 𝔭.asIdeal
  refine ⟨_, Q, ⟨fun hQ ↦ h.ne_bot (by rw [heq, hQ, Ideal.mul_bot]), fun 𝔮 h𝔮 hdvd ↦ ?_⟩, heq⟩
  -- A prime dividing the cofactor divides the whole ideal, so it is excluded unless it is `𝔭`;
  -- and `𝔭` cannot divide the cofactor, which Mathlib returns coprime to `𝔭`.
  refine h.not_dvd ?_ (by rw [heq]; exact hdvd.mul_left _)
  rw [Set.mem_compl_iff, Set.mem_insert_iff]
  rintro (rfl | h𝔮')
  · exact hmax.ne_top (by rwa [sup_eq_left.mpr (Ideal.le_of_dvd hdvd)] at hQsup)
  · exact h𝔮 h𝔮'

private theorem multiplicity_pow_mul {p J : Ideal R} (hp : p ≠ ⊥) (hJ : ¬ p ∣ J) (n : ℕ) :
    multiplicity p (p ^ n * J) = n := by
  refine multiplicity_eq_of_dvd_of_not_dvd (Dvd.intro _ rfl) fun hdvd ↦ hJ ?_
  rw [pow_succ] at hdvd
  exact (mul_dvd_mul_iff_left (pow_ne_zero n (by simpa using hp))).mp hdvd

/-- **Uniqueness of the splitting.** The exponent and the prime-to-`p` cofactor of a nonzero
ideal are determined by it. Only nonzeroness of `p` is used, not primality. -/
theorem eq_and_eq_of_pow_mul_eq_pow_mul {p : Ideal R} (hp : p ≠ ⊥) {m n : ℕ} {I J : Ideal R}
    (hI : ¬ p ∣ I) (hJ : ¬ p ∣ J) (h : p ^ m * I = p ^ n * J) : m = n ∧ I = J := by
  have hmn : m = n := by
    have hm := multiplicity_pow_mul hp hI m
    rw [h, multiplicity_pow_mul hp hJ n] at hm
    exact hm.symm
  refine ⟨hmn, ?_⟩
  subst hmn
  exact mul_left_cancel₀ (pow_ne_zero _ (by simpa using hp)) h

/-- A nonzero ideal of a Dedekind domain lies in only finitely many height-one primes. -/
theorem finite_heightOneSpectrum_le (hI : I ≠ ⊥) :
    Finite {v : HeightOneSpectrum R // I ≤ v.asIdeal} :=
  ((finite_factors hI).subset (t := {v : HeightOneSpectrum R | I ≤ v.asIdeal})
    fun _ hv ↦ dvd_iff_le.mpr hv).to_subtype

end Ideal

namespace TauCeti

open IsDedekindDomain

/-- A nonzero element of a Dedekind domain lies in only finitely many height-one primes. This is
the element form of `Ideal.finite_heightOneSpectrum_le`. -/
theorem finite_setOf_mem_asIdeal {R : Type*} [CommRing R] [IsDedekindDomain R] {x : R}
    (hx : x ≠ 0) : {v : HeightOneSpectrum R | x ∈ v.asIdeal}.Finite := by
  have := Ideal.finite_heightOneSpectrum_le (I := Ideal.span {x}) (by simpa using hx)
  simpa only [Ideal.span_singleton_le_iff_mem] using
    Set.toFinite {v : HeightOneSpectrum R | Ideal.span {x} ≤ v.asIdeal}

end TauCeti

section DiscreteValuationRing

namespace IsDedekindDomain.HeightOneSpectrum

/-- The maximal ideal is the only height-one prime of a discrete valuation ring.

Mathlib has `IsDiscreteValuationRing.maximalIdeal` as a `HeightOneSpectrum` and
`IsLocalRing.eq_maximalIdeal` for ideals, but not that the two agree at the level of
`HeightOneSpectrum`. That identification is what lets a statement about the height-one primes of a
discrete valuation ring be read as a statement about its valuation. -/
-- Not `@[simp]`: the left-hand side is the bare variable `P`, so its head symbol is a variable and
-- the compiler rejects the annotation outright ("the theorem will be tried on every simp step").
lemma eq_maximalIdeal {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    (P : HeightOneSpectrum A) : P = IsDiscreteValuationRing.maximalIdeal A :=
  HeightOneSpectrum.ext (IsLocalRing.eq_maximalIdeal P.isMaximal)

end IsDedekindDomain.HeightOneSpectrum

end DiscreteValuationRing

end
