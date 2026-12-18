/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.RingTheory.Patching.GlueingPair
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# The glueing pair of polynomials and power series

For every commutative ring `R`, the inclusion `R[X] → R⟦X⟧` together with the variable `X` is a
glueing pair (`TauCeti.GlueingPair`): truncation shows that it induces isomorphisms
`R[X] ⧸ (Xⁿ) ≃ R⟦X⟧ ⧸ (Xⁿ)`, and `X` is a nonzerodivisor in both rings, so neither has
`X`-power torsion. The localizations away from `X` are the Laurent polynomials `R[T;T⁻¹]` and the
Laurent series `R⸨X⸩`, so the square

```
R[X]       ⟶ R⟦X⟧
↓              ↓
R[T;T⁻¹]   ⟶ R⸨X⸩
```

is exact (`TauCeti.GlueingPair.exactSquare`), and the Beauville–Laszlo theorem
(`TauCeti.GlueingPair.isIso_counit`) glues modules over `R⟦X⟧` and over `R[T;T⁻¹]` that agree over
`R⸨X⸩` to modules over `R[X]`: geometrically, a module on the formal disc and one on the punctured
affine line glue to a module on the affine line. No hypothesis on `R` is needed; it may be
nonreduced or non-noetherian.

## Main results

* `TauCeti.glueingPair_powerSeries_X`: `(R[X] → R⟦X⟧, X)` is a glueing pair.
* `TauCeti.isLocalization_away_powerSeries_X`: `R⸨X⸩` is the localization of `R⟦X⟧` away from
  the image of the polynomial `X`, the instance that the exact square and the Beauville–Laszlo
  theorem for this pair ask for; `TauCeti.isLocalization_algebraMapSubmonoid_powers_X` is the same
  localization in the form that base change of lattices asks for.

## References

* [The Stacks Project, Section 15.92](https://stacks.math.columbia.edu/tag/0BNI).
* A. Beauville, Y. Laszlo, *Un lemme de descente*, C. R. Acad. Sci. Paris Sér. I Math. 320
  (1995), 335–340.
-/

public section

open Polynomial
open scoped PowerSeries LaurentSeries

namespace TauCeti

variable (R : Type*) [CommRing R]

/-- The image of the polynomial `X` in the power series ring is the power series `X`. -/
private theorem algebraMap_polynomial_X :
    algebraMap R[X] R⟦X⟧ X = PowerSeries.X := by
  simp [PowerSeries.algebraMap_apply']

/-- **Polynomials and power series form a glueing pair.** For every commutative ring `R`, the
inclusion `R[X] → R⟦X⟧` induces isomorphisms `R[X] ⧸ (Xⁿ) ≃ R⟦X⟧ ⧸ (Xⁿ)`, and neither ring has
`X`-power torsion. -/
theorem glueingPair_powerSeries_X : GlueingPair R⟦X⟧ (X : R[X]) where
  quotient_surjective n y := by
    refine ⟨PowerSeries.trunc n y, ?_⟩
    rw [algebraMap_polynomial_X, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
    intro m hm
    simp [PowerSeries.algebraMap_apply', PowerSeries.coeff_coe_trunc_of_lt hm]
  quotient_injective n := by
    ext p
    rw [Ideal.mem_comap, algebraMap_polynomial_X, Ideal.mem_span_singleton,
      Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff, Polynomial.X_pow_dvd_iff]
    simp [PowerSeries.algebraMap_apply']
  torsion_bijOn := by
    rw [algebraMap_polynomial_X, isRegular_X.left.isSMulRegular.torsion'_powers_eq_bot,
      (show IsSMulRegular R⟦X⟧ (PowerSeries.X : R⟦X⟧) from
        PowerSeries.X_mul_injective).torsion'_powers_eq_bot]
    simp

/-- Laurent series are the localization of power series away from the image of the polynomial
`X`. -/
instance isLocalization_away_powerSeries_X :
    IsLocalization.Away (algebraMap R[X] R⟦X⟧ X) R⸨X⸩ := by
  rw [algebraMap_polynomial_X]
  infer_instance

/-- Laurent series are the localization of power series at the image of the powers of the
polynomial `X`, the localization that the base change of modules and lattices along
`R[X] → R⟦X⟧` asks for. -/
instance isLocalization_algebraMapSubmonoid_powers_X :
    IsLocalization (Algebra.algebraMapSubmonoid R⟦X⟧ (Submonoid.powers (X : R[X]))) R⸨X⸩ := by
  rw [Algebra.algebraMapSubmonoid, Submonoid.map_powers]
  exact isLocalization_away_powerSeries_X R

end TauCeti
