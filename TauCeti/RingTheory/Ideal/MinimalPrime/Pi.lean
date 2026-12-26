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

* `RingEquiv.eq_of_ker_evalRingHom_comp_le`: a proper ideal of a ring isomorphic to a product
  contains the kernel of at most one projection.
* `RingEquiv.exists_ker_evalRingHom_comp_le`: a prime of a ring isomorphic to a finite product
  contains the kernel of some projection.
* `RingHom.exists_comp_evalRingHom_eq`: a ring homomorphism from a finite product to a ring
  without zero divisors factors through a projection.
* `RingEquiv.minimalPrimes_eq_range_ker_evalRingHom_comp`: the minimal primes of a finite product
  of domains are the kernels of the projections.
* `RingEquiv.eq_of_mem_minimalPrimes_of_le`: two minimal primes of a finite product of domains
  contained in a common proper ideal are equal.
* `RingEquiv.eq_of_mem_minimalPrimes_of_le_of_isLocalization`: if a localization `R[S⁻¹]` is a
  finite product of domains, two minimal primes of `R` contained in a common prime disjoint from
  `S` are equal.
-/

public section

namespace RingEquiv

variable {A : Type*} [CommRing A] {ι : Type*} {D : ι → Type*} [∀ i, CommRing (D i)]

/-- A proper ideal of a ring isomorphic to a product contains the kernel of at most one of the
projections, since distinct projection kernels are comaximal. -/
theorem eq_of_ker_evalRingHom_comp_le (e : A ≃+* Π i, D i) {P : Ideal A} (hP : P ≠ ⊤)
    {i j : ι}
    (hi : RingHom.ker ((Pi.evalRingHom D i).comp (e : A →+* Π i, D i)) ≤ P)
    (hj : RingHom.ker ((Pi.evalRingHom D j).comp (e : A →+* Π i, D i)) ≤ P) : i = j := by
  classical
  by_contra hij
  -- `e⁻¹ (Pi.single i 1)` and its complement lie in the `j`-th and `i`-th kernels.
  have h₁ : e.symm (Pi.single i 1) ∈ P := hj <| RingHom.mem_ker.2 <| by
    simp [Ne.symm hij]
  have h₂ : 1 - e.symm (Pi.single i 1) ∈ P := hi <| RingHom.mem_ker.2 <| by simp
  exact hP <| (Ideal.eq_top_iff_one P).2 <| by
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
    obtain rfl := eq_of_ker_evalRingHom_comp_le e (Ideal.IsPrime.ne_top this) (le_refl _)
      (hj.trans hqi)
    exact hj

/-- In a ring isomorphic to a finite product of domains, two minimal primes contained in a common
proper ideal are equal: every point of the spectrum lies on exactly one irreducible component. -/
theorem eq_of_mem_minimalPrimes_of_le (e : A ≃+* Π i, D i) {p q P : Ideal A}
    (hP : P ≠ ⊤) (hp : p ∈ minimalPrimes A) (hq : q ∈ minimalPrimes A) (hpP : p ≤ P)
    (hqP : q ≤ P) : p = q := by
  rw [minimalPrimes_eq_range_ker_evalRingHom_comp e] at hp hq
  obtain ⟨i, rfl⟩ := hp
  obtain ⟨j, rfl⟩ := hq
  rw [eq_of_ker_evalRingHom_comp_le e hP hpP hqP]

/-- If a localization `R[S⁻¹]` of `R` is isomorphic to a finite product of domains, two minimal
primes of `R` contained in a common prime disjoint from `S` are equal. -/
theorem eq_of_mem_minimalPrimes_of_le_of_isLocalization {R : Type*} [CommSemiring R]
    (e : A ≃+* Π i, D i) (S : Submonoid R) [Algebra R A] [IsLocalization S A]
    {p q P : Ideal R} [P.IsPrime] (hPS : Disjoint (S : Set R) P) (hp : p ∈ minimalPrimes R)
    (hq : q ∈ minimalPrimes R) (hpP : p ≤ P) (hqP : q ≤ P) : p = q := by
  have hmin : minimalPrimes A = Ideal.under R ⁻¹' minimalPrimes R := by
    simpa [Ideal.map_bot] using IsLocalization.minimalPrimes_map S A (⊥ : Ideal R)
  -- A minimal prime of `R` below `P` is disjoint from `S`, so it is recovered from its image in
  -- `A`, and that image is a minimal prime of `A`.
  have key : ∀ p' ∈ minimalPrimes R, p' ≤ P →
      p'.map (algebraMap R A) ∈ minimalPrimes A ∧ (p'.map (algebraMap R A)).under R = p' := by
    intro p' hp' hp'P
    have h := IsLocalization.under_map_of_isPrime_disjoint S A
      (Ideal.IsMinimalPrime.isPrime hp') (hPS.mono_right hp'P)
    refine ⟨?_, h⟩
    rw [hmin, Set.mem_preimage, h]
    exact hp'
  obtain ⟨hpA, hpR⟩ := key p hp hpP
  obtain ⟨hqA, hqR⟩ := key q hq hqP
  have := IsLocalization.isPrime_of_isPrime_disjoint S A P ‹_› hPS
  rw [← hpR, ← hqR,
    e.eq_of_mem_minimalPrimes_of_le this.ne_top hpA hqA (Ideal.map_mono hpP) (Ideal.map_mono hqP)]

end RingEquiv

/-- A homomorphism from a finite product of semirings to a nontrivial semiring without zero divisors
factors through one of the projections. -/
theorem RingHom.exists_comp_evalRingHom_eq {ι : Type*} [_root_.Finite ι] {B : ι → Type*}
    [∀ i, Semiring (B i)] {D : Type*} [Semiring D] [NoZeroDivisors D] [Nontrivial D]
    (g : (Π i, B i) →+* D) :
    ∃ (i : ι) (h : B i →+* D), h.comp (Pi.evalRingHom B i) = g := by
  classical
  have := Fintype.ofFinite ι
  -- The images of the idempotents of the factors are orthogonal with sum `1`: one of them is `1`.
  have hsum : ∑ i, g (Pi.single i 1) = 1 := by
    rw [← map_sum, ← map_one g]
    exact congrArg g (Finset.univ_sum_single 1)
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
  have h1 : g (Pi.single i 1) = 1 := by
    rw [← hsum, Finset.sum_eq_single i (fun j _ hj ↦ ?_) (by simp)]
    refine (mul_eq_zero.1 ?_).resolve_left hi
    rw [← map_mul, ← Pi.single_mul_left, Pi.single_eq_of_ne hj.symm, mul_zero, Pi.single_zero,
      map_zero]
  refine ⟨i, { toFun b := g (Pi.single i b)
               map_one' := h1
               map_mul' b c := by rw [Pi.single_mul, map_mul]
               map_zero' := by rw [Pi.single_zero, map_zero]
               map_add' b c := by rw [Pi.single_add, map_add] }, RingHom.ext fun x ↦ ?_⟩
  calc g (Pi.single i (x i)) = g (Pi.single i 1 * x) := by rw [← Pi.single_mul_left, one_mul]
    _ = g x := by rw [map_mul, h1, one_mul]
