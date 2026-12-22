/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Defs
import TauCeti.RingTheory.Ideal.GoingUp
import TauCeti.RingTheory.Ideal.MinimalPrime.Basic
import TauCeti.RingTheory.Ideal.MinimalPrime.Finite

/-!
# Minimal primes of torsion-free algebras

Let `T` be a torsion-free algebra over a commutative ring `A`. A nonzerodivisor of `A` remains a
nonzerodivisor in `T`, while a minimal prime `q` of `T` consists of zero divisors. So `q ∩ A`
consists of zero divisors of `A`. If `A` is reduced with finitely many minimal primes, for
instance reduced and Noetherian, then prime avoidance shows that `q ∩ A` is a minimal prime of
`A`; if `A` is a domain, then `q ∩ A = 0`. Geometrically, every irreducible component of `Spec T`
dominates an irreducible component of `Spec A`.

No finiteness of `T` over `A` is assumed, and `T` need not be reduced. For reduced `T` the
conclusion characterizes torsion-freeness. For flat algebras the same conclusion follows from going
down, with no condition on `A` (`Ideal.under_mem_minimalPrimes`).

## Main results

* `Ideal.disjoint_nonZeroDivisors_under`: if an ideal of a torsion-free `A`-algebra consists of
  zero divisors, then so does its contraction to `A`.
* `Ideal.under_mem_minimalPrimes_of_isTorsionFree`: the minimal primes of a torsion-free algebra
  over a reduced ring with finitely many minimal primes contract to minimal primes.
* `Ideal.under_eq_bot_of_mem_minimalPrimes_of_isTorsionFree`: over a domain they contract to
  zero.
* `Ideal.under_mem_minimalPrimes_of_isIntegral_of_isTorsionFree`: they also contract to minimal
  primes of every intermediate ring that is integral over the base.
* `TauCeti.isTorsionFree_iff_forall_under_mem_minimalPrimes`: a reduced algebra over a reduced
  ring with finitely many minimal primes is torsion-free exactly when its minimal primes contract
  to minimal primes.

## References

* G. Chenevier, *Familles p-adiques de formes automorphes pour GL_n*, J. reine angew. Math. 570
  (2004), Lemme 6.2.10
-/

public section

namespace Ideal

variable {A T : Type*} [CommRing A] [CommRing T] [Algebra A T]

/-- Let `T` be a torsion-free `A`-algebra. If an ideal `J` of `T` consists of zero divisors, then
so does its contraction to `A`, since nonzerodivisors of `A` remain nonzerodivisors in `T`. -/
theorem disjoint_nonZeroDivisors_under [Module.IsTorsionFree A T] {J : Ideal T}
    (hJ : Disjoint (J : Set T) (nonZeroDivisors T)) :
    Disjoint (J.under A : Set A) (nonZeroDivisors A) := by
  refine Set.disjoint_left.mpr fun a ha haA ↦ Set.disjoint_left.mp hJ ha ?_
  have h : IsSMulRegular T a :=
    Module.IsTorsionFree.isSMulRegular (isRegular_iff_mem_nonZeroDivisors.mpr haA)
  exact mem_nonZeroDivisors_iff_left.mpr fun t ht ↦ h (by simpa [Algebra.smul_def] using ht)

/-- **Minimal primes of a torsion-free algebra contract to minimal primes.** Let `A` be a reduced
ring with finitely many minimal primes, for instance a reduced Noetherian ring, and let `T` be a
torsion-free `A`-algebra. Then every minimal prime of `T` lies over a minimal prime of `A`. -/
theorem under_mem_minimalPrimes_of_isTorsionFree [IsReduced A] (hfin : (minimalPrimes A).Finite)
    [Module.IsTorsionFree A T] {q : Ideal T} (hq : q ∈ minimalPrimes T) :
    q.under A ∈ minimalPrimes A := by
  have := hq.1.1
  exact (mem_minimalPrimes_iff_disjoint_nonZeroDivisors hfin).mpr
    (disjoint_nonZeroDivisors_under (disjoint_nonZeroDivisors_of_mem_minimalPrimes hq))

/-- Every minimal prime of a torsion-free algebra over a domain lies over the zero ideal. -/
theorem under_eq_bot_of_mem_minimalPrimes_of_isTorsionFree [IsDomain A] [Module.IsTorsionFree A T]
    {q : Ideal T} (hq : q ∈ minimalPrimes T) : q.under A = ⊥ := by
  simpa [IsDomain.minimalPrimes_eq_singleton_bot] using
    under_mem_minimalPrimes_of_isTorsionFree (minimalPrimes A).toFinite hq

/-- **Minimal primes of a torsion-free algebra and intermediate rings.** Let `A` be a reduced ring
with finitely many minimal primes, `B` an integral `A`-algebra and `T` a `B`-algebra that is
torsion-free over `A`. Then every minimal prime of `T` lies over a minimal prime of `B`: it lies
over a minimal prime of `A`, and there are no inclusions between primes of `B` over the same prime
of `A`. -/
theorem under_mem_minimalPrimes_of_isIntegral_of_isTorsionFree [IsReduced A]
    (hfin : (minimalPrimes A).Finite) {B : Type*} [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] [Algebra B T] [IsScalarTower A B T] [Module.IsTorsionFree A T]
    {q : Ideal T} (hq : q ∈ minimalPrimes T) : q.under B ∈ minimalPrimes B := by
  have := hq.1.1
  have hA : q.under A ∈ (⊥ : Ideal A).minimalPrimes :=
    under_mem_minimalPrimes_of_isTorsionFree hfin hq
  have : (q.under B).LiesOver (q.under A) := ⟨(under_under q).symm⟩
  simpa [minimalPrimes] using mem_minimalPrimes_map_of_liesOver hA (q.under B)

end Ideal

namespace TauCeti

/-- **Torsion-freeness in terms of minimal primes.** Let `A` be a reduced ring with finitely many
minimal primes. A reduced `A`-algebra is torsion-free if and only if each of its minimal primes
lies over a minimal prime of `A`. -/
theorem isTorsionFree_iff_forall_under_mem_minimalPrimes {A T : Type*} [CommRing A] [CommRing T]
    [Algebra A T] [IsReduced A] (hfin : (minimalPrimes A).Finite) [IsReduced T] :
    Module.IsTorsionFree A T ↔ ∀ q ∈ minimalPrimes T, q.under A ∈ minimalPrimes A := by
  refine ⟨fun _ q hq ↦ Ideal.under_mem_minimalPrimes_of_isTorsionFree hfin hq, fun h ↦
    isTorsionFree_of_algebraMap_quotient_minimalPrimes_ne_zero fun q hq a ha ha0 ↦ ?_⟩
  refine notMem_nonZeroDivisors_of_mem_mem_minimalPrimes ?_ (h q hq) ha
  rwa [Ideal.mem_under, ← Ideal.Quotient.eq_zero_iff_mem]

end TauCeti
