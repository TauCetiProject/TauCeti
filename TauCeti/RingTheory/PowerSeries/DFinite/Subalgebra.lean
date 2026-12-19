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

* `PowerSeries.iterate_derivative_eq_zero_of_natCast_eq_zero`: if a positive integer `p` vanishes
  in `A`, then `(d⁄dX)^[p] = 0` on `A⟦X⟧`.
* `PowerSeries.isDFinite_of_charP`: in characteristic `p`, every series is D-finite, since
  `(d⁄dX)^[p] = 0`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, 2nd ed., Cambridge University Press,
  2024, Note after Theorem 6.4.6 and Theorem 6.4.9.
-/

public section

open Polynomial

namespace PowerSeries

/-- If a positive integer `p` vanishes in `A`, then the `p`-th derivative of every series over
`A` vanishes, since every coefficient of `f⁽ᵖ⁾` is a multiple of `p!`. -/
theorem iterate_derivative_eq_zero_of_natCast_eq_zero {A : Type*} [CommSemiring A] {p : ℕ}
    (hp : p ≠ 0) (hpA : (p : A) = 0) (f : A⟦X⟧) : (d⁄dX)^[p] f = 0 := by
  ext n
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_ascFactorial (n + 1) p
  obtain ⟨d, hd⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero hp) (le_refl p)
  simp [coeff_iterate_derivative, hc, hd, hpA]

variable {k K : Type*} [Field k] [CommRing K] [Algebra k K]

/-- **Positive characteristic** (Stanley EC2, Note after Theorem 6.4.6): if `k` has
characteristic `p`, every series over `K` is D-finite over `k`, since `(d⁄dX)^[p] f = 0`. -/
theorem isDFinite_of_charP (p : ℕ) [Fact p.Prime] [CharP k p] (f : K⟦X⟧) : IsDFinite k f := by
  have hp : (d⁄dX)^[p] f = 0 := iterate_derivative_eq_zero_of_natCast_eq_zero
    (Nat.Prime.ne_zero Fact.out) (by rw [← map_natCast (algebraMap k K), CharP.cast_eq_zero,
      map_zero]) f
  refine isDFinite_def.2 ⟨p, fun i ↦ if i = Fin.last p then 1 else 0, by simp, ?_⟩
  rw [Fin.sum_univ_castSucc]
  simp [hp, Fin.castSucc_ne_last]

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
