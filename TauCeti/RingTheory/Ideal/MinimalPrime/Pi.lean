/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-!
# Minimal primes of a finite product of domains

Let `A` be a commutative ring with a ring isomorphism `e : A ≃+* Π i, D i` onto a finite product
of domains. The minimal primes of `A` are exactly the kernels of the projections
`A → Π i, D i → D i`, and every prime of `A` contains exactly one of them: two distinct kernels
are comaximal, since `e⁻¹ (Pi.single i 1)` lies in the `j`-th kernel and `1 - e⁻¹ (Pi.single i 1)`
in the `i`-th. Geometrically, the irreducible components of `Spec A` are the pairwise disjoint
pieces `Spec (D i)`.

The same uniqueness descends along a localization: if a localization `R[S⁻¹]` of a ring `R` is a
finite product of domains, then every prime of `R` disjoint from `S` contains at most one minimal
prime of `R`. For instance, when the generic fibre `R[1/ϖ]` of a ring `R` flat over a discrete
valuation ring with uniformizer `ϖ` is a finite product of domains, a point of `Spec R[1/ϖ]` lies
on exactly one irreducible component of `Spec R`, although a point of the special fibre may lie
on several.

## Main results

* `RingEquiv.eq_of_ker_evalRingHom_comp_le`: a prime of a ring isomorphic to a product contains
  the kernel of at most one projection.
* `RingEquiv.exists_ker_evalRingHom_comp_le`: a prime of a ring isomorphic to a finite product
  contains the kernel of some projection.
* `RingEquiv.minimalPrimes_eq_range_ker_evalRingHom_comp`: the minimal primes of a finite product
  of domains are the kernels of the projections.
* `RingEquiv.eq_of_mem_minimalPrimes_of_le`: two minimal primes of a finite product of domains
  contained in a common prime are equal.
* `RingEquiv.eq_of_mem_minimalPrimes_of_le_of_isLocalization`: if a localization `R[S⁻¹]` is a
  finite product of domains, two minimal primes of `R` contained in a common prime disjoint from
  `S` are equal.
-/

public section

namespace RingEquiv

variable {A : Type*} [CommRing A] {ι : Type*} {D : ι → Type*} [∀ i, CommRing (D i)]

/-- A prime of a ring isomorphic to a product contains the kernel of at most one of the
projections. -/
theorem eq_of_ker_evalRingHom_comp_le (e : A ≃+* Π i, D i) {P : Ideal A} [P.IsPrime]
    {i j : ι}
    (hi : RingHom.ker ((Pi.evalRingHom D i).comp (e : A →+* Π i, D i)) ≤ P)
    (hj : RingHom.ker ((Pi.evalRingHom D j).comp (e : A →+* Π i, D i)) ≤ P) : i = j := by
  classical
  by_contra hij
  -- `e⁻¹ (Pi.single i 1)` and its complement lie in the `j`-th and `i`-th kernels.
  have h₁ : e.symm (Pi.single i 1) ∈ P := hj <| RingHom.mem_ker.2 <| by
    simp [Ne.symm hij]
  have h₂ : 1 - e.symm (Pi.single i 1) ∈ P := hi <| RingHom.mem_ker.2 <| by simp
  exact Ideal.IsPrime.ne_top ‹_› <| (Ideal.eq_top_iff_one P).2 <| by
    simpa using P.add_mem h₁ h₂

variable [Finite ι]

/-- Every prime of a ring isomorphic to a finite product contains the kernel of one of the
projections. -/
theorem exists_ker_evalRingHom_comp_le (e : A ≃+* Π i, D i) (P : Ideal A) [P.IsPrime] :
    ∃ i, RingHom.ker ((Pi.evalRingHom D i).comp (e : A →+* Π i, D i)) ≤ P := by
  obtain ⟨i, q, hq⟩ := PrimeSpectrum.exists_comap_evalRingHom_eq
    ⟨P.comap (e.symm : (Π i, D i) →+* A), inferInstance⟩
  refine ⟨i, fun x hx ↦ ?_⟩
  have hq' := congrArg PrimeSpectrum.asIdeal hq
  rw [PrimeSpectrum.comap_asIdeal] at hq'
  have hx' : e x ∈ q.asIdeal.comap (Pi.evalRingHom D i) := by
    have hx0 : e x i = 0 := by simpa using RingHom.mem_ker.1 hx
    rw [Ideal.mem_comap, Pi.evalRingHom_apply, hx0]
    exact q.asIdeal.zero_mem
  rw [hq'] at hx'
  simpa using hx'

variable [∀ i, IsDomain (D i)]

/-- The minimal primes of a ring isomorphic to a finite product of domains are the kernels of the
projections. -/
theorem minimalPrimes_eq_range_ker_evalRingHom_comp (e : A ≃+* Π i, D i) :
    minimalPrimes A =
      Set.range fun i ↦ RingHom.ker ((Pi.evalRingHom D i).comp (e : A →+* Π i, D i)) := by
  ext p
  constructor
  · intro hp
    have := Ideal.IsMinimalPrime.isPrime hp
    obtain ⟨i, hi⟩ := exists_ker_evalRingHom_comp_le e p
    exact ⟨i, le_antisymm hi (hp.2 ⟨RingHom.ker_isPrime _, bot_le⟩ hi)⟩
  · rintro ⟨i, rfl⟩
    refine ⟨⟨RingHom.ker_isPrime _, bot_le⟩, fun q hq hqi ↦ ?_⟩
    have := hq.1
    have := RingHom.ker_isPrime ((Pi.evalRingHom D i).comp (e : A →+* Π i, D i))
    obtain ⟨j, hj⟩ := exists_ker_evalRingHom_comp_le e q
    obtain rfl := eq_of_ker_evalRingHom_comp_le e (le_refl _) (hj.trans hqi)
    exact hj

/-- In a ring isomorphic to a finite product of domains, two minimal primes contained in a common
prime are equal: every point of the spectrum lies on exactly one irreducible component. -/
theorem eq_of_mem_minimalPrimes_of_le (e : A ≃+* Π i, D i) {p q P : Ideal A}
    [P.IsPrime] (hp : p ∈ minimalPrimes A) (hq : q ∈ minimalPrimes A) (hpP : p ≤ P)
    (hqP : q ≤ P) : p = q := by
  rw [minimalPrimes_eq_range_ker_evalRingHom_comp e] at hp hq
  obtain ⟨i, rfl⟩ := hp
  obtain ⟨j, rfl⟩ := hq
  rw [eq_of_ker_evalRingHom_comp_le e hpP hqP]

/-- If a localization `R[S⁻¹]` of `R` is isomorphic to a finite product of domains, two minimal
primes of `R` contained in a common prime disjoint from `S` are equal. -/
theorem eq_of_mem_minimalPrimes_of_le_of_isLocalization {R : Type*} [CommSemiring R]
    (e : A ≃+* Π i, D i) (S : Submonoid R) [Algebra R A] [IsLocalization S A]
    {p q P : Ideal R} [P.IsPrime] (hPS : Disjoint (S : Set R) P) (hp : p ∈ minimalPrimes R)
    (hq : q ∈ minimalPrimes R) (hpP : p ≤ P) (hqP : q ≤ P) : p = q := by
  have hmin : minimalPrimes A = Ideal.under R ⁻¹' minimalPrimes R := by
    simpa [Ideal.map_bot] using IsLocalization.minimalPrimes_map S A (⊥ : Ideal R)
  have hp' := Ideal.IsMinimalPrime.isPrime hp
  have hq' := Ideal.IsMinimalPrime.isPrime hq
  have hpS : Disjoint (S : Set R) p := hPS.mono_right hpP
  have hqS : Disjoint (S : Set R) q := hPS.mono_right hqP
  have hpA : p.map (algebraMap R A) ∈ minimalPrimes A := by
    rw [hmin, Set.mem_preimage, IsLocalization.under_map_of_isPrime_disjoint S A hp' hpS]
    exact hp
  have hqA : q.map (algebraMap R A) ∈ minimalPrimes A := by
    rw [hmin, Set.mem_preimage, IsLocalization.under_map_of_isPrime_disjoint S A hq' hqS]
    exact hq
  have := IsLocalization.isPrime_of_isPrime_disjoint S A P ‹_› hPS
  have h := e.eq_of_mem_minimalPrimes_of_le hpA hqA (Ideal.map_mono hpP)
    (Ideal.map_mono hqP)
  rw [← IsLocalization.under_map_of_isPrime_disjoint S A hp' hpS,
    ← IsLocalization.under_map_of_isPrime_disjoint S A hq' hqS, h]

end RingEquiv
