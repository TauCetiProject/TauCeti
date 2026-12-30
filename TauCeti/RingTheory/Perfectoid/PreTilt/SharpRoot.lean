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

For a ring of integral elements `A` in a nonarchimedean ring `R`,
`PreTilt.isPseudoUniformizer_and_untilt_pow_dvd_of_dvd_pow` gives a sharp whose prescribed
power divides `a` in `A`. It assumes that `A` is `p`-adically complete for a prime `p`
that is not a unit in `A` and that a pseudouniformiser of `R` in `A` associated to a sharp
divides a positive power of `a`.

## References

* B. Bhatt, M. Morrow, P. Scholze, *Integral p-adic Hodge theory*, §3.2, Lemma 3.20
  and the preceding discussion, for the perfectoid comparison.
* `PreTilt.untilt_iterate_frobeniusEquiv_symm_pow` for the sharp of an inverse Frobenius iterate.
-/

public section

open TauCeti.Huber

namespace PreTilt

/-- Let `A` be a ring of integral elements in a nonarchimedean ring `R`, complete for the
`p`-adic topology with `p` prime and not a unit in `A`. Suppose `t ∈ A` is a pseudouniformiser
of `R`, associated in `A` to `z.untilt`, and `t ∣ a ^ N` for `N ≠ 0`. Then the sharp of the
`k * N`-th inverse Frobenius iterate of `z` is a pseudouniformiser of `R` whose `k`-th power
divides `a` in `A`. -/
theorem isPseudoUniformizer_and_untilt_pow_dvd_of_dvd_pow
    {R : Type*} [CommRing R] [TopologicalSpace R] [NonarchimedeanRing R]
    {A : Subring R} (hA : IsRingOfIntegralElements A)
    {p : ℕ} [hp : Fact p.Prime] [Fact ¬IsUnit (p : A)] [IsAdicComplete (Ideal.span {(p : A)}) A]
    {t a : A} {z : PreTilt A p} (ht : IsPseudoUniformizer (t : R)) (hz : Associated t z.untilt)
    {N : ℕ} (hd : t ∣ a ^ N) (hN : N ≠ 0) (k : ℕ) :
    IsPseudoUniformizer (((frobeniusEquiv (PreTilt A p) p).symm^[k * N] z).untilt : R) ∧
      ((frobeniusEquiv (PreTilt A p) p).symm^[k * N] z).untilt ^ k ∣ a := by
  have hb := untilt_iterate_frobeniusEquiv_symm_pow z (k * N)
  have hdiv := hz.dvd'.trans hd
  obtain ⟨u, hu⟩ := hz
  have hunit : IsPseudoUniformizer (z.untilt : R) := by
    rw [← hu, Subring.coe_mul, mul_comm]
    exact isPseudoUniformizer_iff.mpr ⟨(u.isUnit.map A.subtype).mul ht.isUnit,
      (hA.isPowerBounded_of_mem (u : A).property).isTopologicallyNilpotent_mul
        ht.isTopologicallyNilpotent⟩
  have hroot : IsPseudoUniformizer
      (((frobeniusEquiv (PreTilt A p) p).symm^[k * N] z).untilt : R) := by
    apply IsPseudoUniformizer.of_pow (pow_ne_zero (k * N) hp.out.ne_zero)
    rw [← Subring.coe_pow, hb]
    exact hunit
  have := hA.isIntegrallyClosedIn
  refine ⟨hroot, (IsIntegrallyClosedIn.pow_dvd_pow_iff (A := R) hN (hroot.isUnit.pow k)).mp ?_⟩
  rw [← pow_mul]
  refine (pow_dvd_pow _ (Nat.lt_pow_self hp.out.one_lt).le).trans ?_
  rw [hb]
  exact hdiv

end PreTilt
