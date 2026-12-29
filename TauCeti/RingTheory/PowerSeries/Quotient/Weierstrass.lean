/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation

import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.RingTheory.PowerSeries.Trunc

/-!
# Quotients of power series rings by Weierstrass divisors

Let `A` be a commutative ring, `I` an ideal of `A` and `g : A⟦X⟧` a Weierstrass divisor at `I`: the
`n`-th coefficient of `g` is a unit, where `n` is the order of vanishing of `g` modulo `I`. Then
`X ^ n` lies in `I (A⟦X⟧ ⧸ (g))`, so the class of `X` is nilpotent modulo `I`. This needs no
completeness of `A`. If `A` is `I`-adically complete, Weierstrass division gives more: the quotient
is free with basis `1, X, …, X ^ (n - 1)`; see
`TauCeti.RingTheory.PowerSeries.Weierstrass.Charpoly`.

## Main results

* `PowerSeries.IsWeierstrassDivisorAt.mk_X_pow_mem_map`: `X ^ n` lies in `I (A⟦X⟧ ⧸ (g))`.
-/

public section

namespace PowerSeries.IsWeierstrassDivisorAt

variable {A : Type*} [CommRing A] {g : A⟦X⟧} {I : Ideal A}

/-- If `g` is a Weierstrass divisor at `I`, then `X ^ n` lies in `I (A⟦X⟧ ⧸ (g))`, where `n` is the
order of vanishing of `g` modulo `I`. The ring `A` need not be `I`-adically complete. Over a local
ring, `PowerSeries.IsWeierstrassDivisor.of_map_ne_zero` provides the hypothesis for every `g` which
is nonzero modulo the maximal ideal. -/
theorem mk_X_pow_mem_map (hg : g.IsWeierstrassDivisorAt I) :
    Ideal.Quotient.mk (Ideal.span {g}) X ^ (g.map (Ideal.Quotient.mk I)).order.toNat ∈
      I.map (algebraMap A (A⟦X⟧ ⧸ Ideal.span {g})) := by
  set n := (g.map (Ideal.Quotient.mk I)).order.toNat
  let q := Ideal.Quotient.mk (Ideal.span {g})
  -- Write `g = X ^ n * u + p` with `u` a unit and `p` a polynomial with coefficients in `I`.
  have hp : trunc n g ∈ I.map Polynomial.C := by
    rw [← I.mk_ker, ← Polynomial.ker_mapRingHom, RingHom.mem_ker, Polynomial.coe_mapRingHom,
      ← trunc_map, trunc_eq_zero_iff_le_order]
    exact ENat.natCast_toNat_le_self _
  have hq : (q.comp Polynomial.coeToPowerSeries.ringHom).comp Polynomial.C =
      algebraMap A (A⟦X⟧ ⧸ Ideal.span {g}) := by
    ext r
    simp [q, ← Ideal.Quotient.mk_algebraMap]
  have hp' : q (trunc n g : A⟦X⟧) ∈ I.map (algebraMap A (A⟦X⟧ ⧸ Ideal.span {g})) := by
    simpa [Ideal.map_map, hq] using
      Ideal.mem_map_of_mem (q.comp Polynomial.coeToPowerSeries.ringHom) hp
  have h : q X ^ n * q (mk fun i ↦ coeff (i + n) g) + q (trunc n g : A⟦X⟧) = 0 := by
    rw [← map_pow, ← map_mul, ← map_add, ← eq_X_pow_mul_shift_add_trunc]
    exact Ideal.Quotient.mk_singleton_self _
  refine (Ideal.mul_unit_mem_iff_mem _ (hg.isUnit_shift.map q)).mp ?_
  rw [eq_neg_of_add_eq_zero_left h]
  exact neg_mem hp'

end PowerSeries.IsWeierstrassDivisorAt
