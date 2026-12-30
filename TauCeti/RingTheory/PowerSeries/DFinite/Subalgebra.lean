/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.DFinite.Basic
import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# The subalgebra of D-finite series and positive characteristic

Let `k` be a field and `K` a commutative `k`-algebra. This file shows that every series over `K`
is D-finite over `k` when `k` has positive characteristic and collects the D-finite series into the
`k`-subalgebra `PowerSeries.dfiniteSubalgebra k K`.

## Main definitions

* `PowerSeries.dfiniteSubalgebra k K`: the D-finite series over `k`, as a `k`-subalgebra.

## Main results

* `PowerSeries.exists_equation_of_natCast_eq_zero`: if a positive integer `p` vanishes in the
  nontrivial coefficient semiring, every series satisfies an equation of order `p`.
* `PowerSeries.isDFinite_of_charP`: in characteristic `p`, every series is D-finite, since
  `(d⁄dX)^[p] = 0`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, 2nd ed., Cambridge University Press,
  2024, Note after Theorem 6.4.6 and Theorem 6.4.9.
-/

public section

open Polynomial

namespace PowerSeries

section CommSemiring

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- If a positive integer `p` vanishes in a nontrivial semiring `R`, then every series over an
`R`-algebra satisfies a linear differential equation of order `p` over `R[X]`. For the identity
`f⁽ᵖ⁾ = 0`, see `PowerSeries.iterate_derivative_eq_zero_of_natCast_eq_zero`. -/
theorem exists_equation_of_natCast_eq_zero [Nontrivial R] {p : ℕ} (hp : p ≠ 0)
    (hpR : (p : R) = 0) (f : A⟦X⟧) :
    ∃ c : Fin (p + 1) → R[X], c (Fin.last p) ≠ 0 ∧ ∑ i, c i • (d⁄dX)^[i] f = 0 := by
  refine ⟨Pi.single (Fin.last p) 1, by simp, ?_⟩
  rw [Fintype.sum_single_smul]
  simp [iterate_derivative_eq_zero_of_natCast_eq_zero hp
    (by rw [← map_natCast (algebraMap R A), hpR, map_zero])]

end CommSemiring

variable {k K : Type*} [Field k] [CommRing K] [Algebra k K]

/-- **Positive characteristic** (Stanley EC2, Note after Theorem 6.4.6): if `k` has
characteristic `p`, every series over `K` is D-finite over `k`, since `(d⁄dX)^[p] f = 0`. -/
theorem isDFinite_of_charP (p : ℕ) [Fact p.Prime] [CharP k p] (f : K⟦X⟧) : IsDFinite k f :=
  isDFinite_def.2 ⟨p, exists_equation_of_natCast_eq_zero (Nat.Prime.ne_zero Fact.out)
    (CharP.cast_eq_zero k p) f⟩

variable (k K) in
/-- The D-finite series over `k` form a `k`-subalgebra of `K⟦X⟧` (Stanley EC2, Theorem 6.4.9). -/
def dfiniteSubalgebra : Subalgebra k K⟦X⟧ where
  carrier := {f | IsDFinite k f}
  mul_mem' hf hg := hf.mul hg
  add_mem' hf hg := hf.add hg
  algebraMap_mem' c := by
    have h := isDFinite_algebraMap (k := k) (K := K) (Polynomial.C c)
    rwa [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply] at h

/-- Membership in the D-finite subalgebra is D-finiteness. -/
@[simp]
theorem mem_dfiniteSubalgebra {f : K⟦X⟧} : f ∈ dfiniteSubalgebra k K ↔ IsDFinite k f :=
  Iff.rfl

end PowerSeries
