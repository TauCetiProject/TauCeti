/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Monic
public import TauCeti.RingTheory.CanonicalSubmonoid.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Basic

/-!
# The canonical submonoid of a polynomial ring

For a commutative ring `R`, the canonical submonoid `TauCeti.canonicalSubmonoid R R[X]` consists
of the polynomials `f` for which `R[X] ⧸ (f)` is a finitely generated `R`-module. Monic
polynomials are canonical, and over a field `K` the canonical submonoid of `K[X]` is the set of
nonzero polynomials. Together with the power-series computation in
`TauCeti.RingTheory.CanonicalSubmonoid.PowerSeries`, this shows that whether `0` or a given
element is canonical depends on the base ring `B` and not only on the ring `A`.

## Main results

* `Polynomial.Monic.mem_canonicalSubmonoid`: a monic polynomial is canonical.
* `Polynomial.mem_canonicalSubmonoid_iff_ne_zero`: over a field, the canonical polynomials are the
  nonzero ones.
-/

public section

open TauCeti

namespace Polynomial

/-- A monic polynomial `f` is canonical: `R[X] ⧸ (f)` is free over `R` on the classes of
`1, X, …, X ^ (deg f - 1)`. -/
theorem Monic.mem_canonicalSubmonoid {R : Type*} [CommRing R] {f : R[X]} (hf : f.Monic) :
    f ∈ canonicalSubmonoid R R[X] :=
  TauCeti.mem_canonicalSubmonoid.mpr hf.finite_quotient

/-- Over a field `K`, the canonical submonoid of `K[X]` consists of the nonzero polynomials. -/
theorem mem_canonicalSubmonoid_iff_ne_zero {K : Type*} [Field K] {f : K[X]} :
    f ∈ canonicalSubmonoid K K[X] ↔ f ≠ 0 := by
  refine ⟨?_, fun hf ↦ ?_⟩
  · rintro hf rfl
    exact not_finite (zero_mem_canonicalSubmonoid_iff.mp hf)
  · have hc := leadingCoeff_ne_zero.mpr hf
    have h := mul_mem (monic_mul_leadingCoeff_inv hf).mem_canonicalSubmonoid
      (mem_canonicalSubmonoid_of_isUnit (B := K) (isUnit_C.mpr hc.isUnit))
    rwa [mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, mul_one] at h

end Polynomial
