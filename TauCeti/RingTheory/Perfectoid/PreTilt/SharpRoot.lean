/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Perfectoid.Untilt
public import TauCeti.RingTheory.Huber.Pair
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Divisibility by powers of sharps

Let `O` be a commutative ring, complete for the `p`-adic topology, with `p` prime and not a
unit in `O`. Write `bₙ` for the sharp of the `n`-th inverse Frobenius iterate of `z : PreTilt O p`.

* `PreTilt.untilt_iterate_frobeniusEquiv_symm_pow_dvd_of_dvd_pow`: if `O` is integrally closed
  in an algebra in which `z.untilt` is a unit, then `z.untilt ∣ a ^ N` and `k * N ≤ p ^ n`
  imply `bₙ ^ k ∣ a` in `O`.
* `TauCeti.Huber.IsPseudoUniformizer.untilt_iterate_frobeniusEquiv_symm`: when `O` is a
  subring of a commutative ring `R` with separately continuous multiplication and `z.untilt`
  is a pseudouniformiser of `R`, so is every `bₙ`.
* In `TauCeti.Huber.IsRingOfIntegralElements`,
  `isPseudoUniformizer_untilt_iterate_frobeniusEquiv_symm_and_pow_dvd_of_dvd_pow` combines
  these conclusions for a ring of integral elements `O` in a nonarchimedean ring `R`.
  If a pseudouniformiser `t` of `R` in `O` is associated to `z.untilt` in `O` and divides
  `a ^ N`, then `b_{k * N}` is a pseudouniformiser of `R` whose `k`-th power divides `a` in `O`.

With `a = p` and `k = p` this supplies a pseudouniformiser `ϖ` of `R` in `O` with `ϖ ^ p ∣ p`,
as required for a perfectoid Tate ring. The divisibility `t ∣ p ^ N` must be supplied separately.

## References

* B. Bhatt, M. Morrow, P. Scholze, *Integral p-adic Hodge theory*, §3.2, Lemma 3.20
  and the preceding discussion, comparing perfectoidness of a complete Tate ring with
  boundedness and integral perfectoidness of a ring of integral elements.
* `PreTilt.untilt_iterate_frobeniusEquiv_symm_pow` for the sharp of an inverse Frobenius iterate.
-/

public section

open PreTilt

/-- Let `O` be a `p`-adically complete ring with `p` prime and not a unit, integrally closed in a
commutative `O`-algebra `R`. If the sharp of `z` is a unit in `R` and divides `a ^ N` in `O`, then
the sharp of the `n`-th inverse Frobenius iterate of `z` has `k`-th power dividing `a` whenever
`k * N ≤ p ^ n`. -/
theorem PreTilt.untilt_iterate_frobeniusEquiv_symm_pow_dvd_of_dvd_pow
    {O R : Type*} [CommRing O] [CommRing R] [Algebra O R] [IsIntegrallyClosedIn O R]
    {p : ℕ} [hp : Fact p.Prime] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O]
    (z : PreTilt O p) (hz : IsUnit (algebraMap O R z.untilt))
    {a : O} {N : ℕ} (hd : z.untilt ∣ a ^ N) {k n : ℕ} (hn : k * N ≤ p ^ n) :
    ((frobeniusEquiv (PreTilt O p) p).symm^[n] z).untilt ^ k ∣ a := by
  have hb := untilt_iterate_frobeniusEquiv_symm_pow z n
  have hp0 := pow_ne_zero n hp.out.ne_zero
  by_cases hN : N = 0
  · rw [hN, pow_zero, ← hb] at hd
    exact (((isUnit_pow_iff hp0).mp (isUnit_of_dvd_one hd)).pow k).dvd
  rw [← hb, map_pow, isUnit_pow_iff hp0] at hz
  refine (IsIntegrallyClosedIn.pow_dvd_pow_iff (A := R) hN ?_).mp ?_
  · rw [map_pow]
    exact hz.pow k
  · rw [← pow_mul]
    rw [← hb] at hd
    exact (pow_dvd_pow _ hn).trans hd

namespace TauCeti.Huber

/-- Let `A` be a `p`-adically complete subring of a commutative ring `R` with separately
continuous multiplication, with `p` prime and not a unit in `A`. If the sharp of `z` is a
pseudouniformiser of `R`, then so is the sharp of every inverse Frobenius iterate of `z`. -/
theorem IsPseudoUniformizer.untilt_iterate_frobeniusEquiv_symm
    {R : Type*} [CommRing R] [TopologicalSpace R] [SeparatelyContinuousMul R]
    {A : Subring R} {p : ℕ} [hp : Fact p.Prime] [Fact ¬IsUnit (p : A)]
    [IsAdicComplete (Ideal.span {(p : A)}) A] {z : PreTilt A p}
    (hz : IsPseudoUniformizer (z.untilt : R)) (n : ℕ) :
    IsPseudoUniformizer (((frobeniusEquiv (PreTilt A p) p).symm^[n] z).untilt : R) := by
  apply IsPseudoUniformizer.of_pow (pow_ne_zero n hp.out.ne_zero)
  rwa [← Subring.coe_pow, untilt_iterate_frobeniusEquiv_symm_pow]

namespace IsRingOfIntegralElements

/-- Let `A` be a ring of integral elements in a nonarchimedean ring `R`. Assume `A` is
`p`-adically complete with `p` prime and not a unit in `A`. If a pseudouniformiser `t` of `R`
in `A` is associated in `A` to `z.untilt` and divides `a ^ N`, then the sharp of the `k * N`-th
inverse Frobenius iterate of `z` is a pseudouniformiser of `R` whose `k`-th power divides `a`
in `A`. -/
theorem isPseudoUniformizer_untilt_iterate_frobeniusEquiv_symm_and_pow_dvd_of_dvd_pow
    {R : Type*} [CommRing R] [TopologicalSpace R] [NonarchimedeanRing R]
    {A : Subring R} (hA : IsRingOfIntegralElements A)
    {p : ℕ} [hp : Fact p.Prime] [Fact ¬IsUnit (p : A)] [IsAdicComplete (Ideal.span {(p : A)}) A]
    {t a : A} {z : PreTilt A p} (ht : IsPseudoUniformizer (t : R)) (hz : Associated t z.untilt)
    {N : ℕ} (hd : t ∣ a ^ N) (k : ℕ) :
    IsPseudoUniformizer (((frobeniusEquiv (PreTilt A p) p).symm^[k * N] z).untilt : R) ∧
      ((frobeniusEquiv (PreTilt A p) p).symm^[k * N] z).untilt ^ k ∣ a := by
  have hunit : IsPseudoUniformizer (z.untilt : R) := by
    obtain ⟨u, hu⟩ := hz
    rw [← hu, Subring.coe_mul, mul_comm]
    exact ht.mul_left_of_isUnit_of_isPowerBounded (u.isUnit.map A.subtype)
      (hA.isPowerBounded_of_mem (u : A).property)
  have := hA.isIntegrallyClosedIn
  exact ⟨hunit.untilt_iterate_frobeniusEquiv_symm (k * N),
    z.untilt_iterate_frobeniusEquiv_symm_pow_dvd_of_dvd_pow (R := R) hunit.isUnit
      (hz.dvd'.trans hd) (Nat.lt_pow_self hp.out.one_lt).le⟩

end IsRingOfIntegralElements

end TauCeti.Huber
