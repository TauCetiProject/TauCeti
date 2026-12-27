/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.RamificationInertia.Basic

import TauCeti.RingTheory.Ideal.PrimesOver

/-!
# The absolute norms of the primes above a prime

Let `B / A` be a finite extension of Dedekind domains, with `B` torsion-free over `A`, and let `v`
be a nonzero prime of `A`. Each prime `w` of `B` above `v` has absolute norm
`N w = N v ^ f(w | v)`, where `f` is the residue degree, so the fundamental identity
`∑_{w | v} e(w | v) f(w | v) = [B : A]` becomes the multiplicative identity

```
∏_{w | v} N w ^ e(w | v) = N v ^ [B : A].
```

At a prime `v` over which every prime of `B` is unramified, the primes above `v` therefore have
norms multiplying to `N v ^ [B : A]`. This is how a rational prime contributes to the norm-type
heights of a number field, such as the square-class height.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.finprod_absNorm_pow_ramificationIdx`:
  `∏_{w | v} N w ^ e(w | v) = N v ^ [B : A]`.
-/

public section

namespace IsDedekindDomain.HeightOneSpectrum

open Module

variable {A B : Type*} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
  [Algebra A B] [Module.IsTorsionFree A B] [Module.Finite A B]

/-- **The norms of the primes above a prime.** In a finite torsion-free extension `B / A` of
Dedekind domains, the absolute norms of the primes `w` of `B` above a nonzero prime `v` of `A`,
each raised to its ramification index, multiply to `N v ^ [B : A]`. -/
theorem finprod_absNorm_pow_ramificationIdx (v : HeightOneSpectrum A) :
    ∏ᶠ w : {w : HeightOneSpectrum B // w.asIdeal.LiesOver v.asIdeal},
        Ideal.absNorm w.val.asIdeal ^ w.val.asIdeal.ramificationIdx A =
      Ideal.absNorm v.asIdeal ^ finrank A B := by
  have : Fintype (v.asIdeal.primesOver B) :=
    (IsDedekindDomain.primesOver_finite v.asIdeal B).fintype
  have := Fintype.ofFinite {w : HeightOneSpectrum B // w.asIdeal.LiesOver v.asIdeal}
  have := v.isMaximal
  -- Write `[B : A] = ∑ e f` and compare the factors through the primes over `v`.
  rw [finprod_eq_prod_of_fintype, ← Ideal.sum_ramification_inertia_eq_finrank v.asIdeal B,
    ← Finset.prod_pow_eq_pow_sum]
  refine Fintype.prod_equiv (liesOverEquivPrimesOver B v) _ _ fun w ↦ ?_
  have := w.val.isMaximal
  rw [liesOverEquivPrimesOver_apply, mul_comm, pow_mul, Ideal.absNorm_of_ne_bot v.ne_bot,
    Ideal.absNorm_of_ne_bot w.val.ne_bot, Ideal.cardQuot_pow_inertiaDeg v.asIdeal w.val.asIdeal]

end IsDedekindDomain.HeightOneSpectrum
