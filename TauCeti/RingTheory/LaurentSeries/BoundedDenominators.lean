/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.HahnSeries.BoundedDenominators
public import TauCeti.RingTheory.LaurentSeries.Ramified

/-!
# Bounded denominators of power series and under `X ↦ X ^ d`

The substitution `X ↦ X ^ d` of Laurent series (`LaurentSeries.expand`) preserves and reflects
bounded denominators (`HahnSeries.HasBoundedDenominators`), so whether a Laurent series has
bounded denominators does not depend on the choice of a root of the expansion variable.

A power series `f` has bounded denominators, read as a Hahn or Laurent series through
`HahnSeries.ofPowerSeries`, exactly when one non-zero-divisor clears the denominators of all its
coefficients (`HahnSeries.hasBoundedDenominators_ofPowerSeries_iff`). By the root property of
bounded denominators, a power series some power of which is integral has bounded denominators
exactly when it is integral
(`HahnSeries.hasBoundedDenominators_ofPowerSeries_iff_of_isInteger_coeff_pow`).

## Main results

* `LaurentSeries.hasBoundedDenominators_expand_iff`: `expand A d f` has bounded denominators
  exactly when `f` does.
* `HahnSeries.hasBoundedDenominators_ofPowerSeries_iff`: bounded denominators of a power series,
  in terms of its coefficients.
* `HahnSeries.hasBoundedDenominators_ofPowerSeries_iff_of_isInteger_coeff_pow`: a power series
  some power of which is integral has bounded denominators exactly when it is integral.
-/

public section

open scoped LaurentSeries

namespace LaurentSeries

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- The substitution `X ↦ X ^ d` preserves and reflects bounded denominators: it moves the
coefficient of `X ^ k` to `X ^ (d * k)` and fills in zeros. -/
@[simp]
theorem hasBoundedDenominators_expand_iff (d : ℕ+) {f : A⸨X⸩} :
    (expand A d f).HasBoundedDenominators R ↔ f.HasBoundedDenominators R := by
  rw [expand_apply, HahnSeries.hasBoundedDenominators_embDomain_iff]

end LaurentSeries

namespace HahnSeries

open IsLocalization

variable {Γ R A : Type*} [Semiring Γ] [PartialOrder Γ] [IsStrictOrderedRing Γ]

/-- A power series, read as a Hahn series, has bounded denominators exactly when one
non-zero-divisor `d` makes all its coefficients `d • coeff n f` integral. -/
theorem hasBoundedDenominators_ofPowerSeries_iff [CommSemiring R] [CommSemiring A] [Algebra R A]
    {f : PowerSeries A} : (ofPowerSeries Γ A f).HasBoundedDenominators R ↔
      ∃ d ∈ nonZeroDivisors R, ∀ n, IsInteger R (d • PowerSeries.coeff n f) := by
  rw [ofPowerSeries_apply, hasBoundedDenominators_embDomain_iff, hasBoundedDenominators_iff]
  simp only [coeff_toPowerSeries_symm]

/-- **The root property for power series.** Over a unique factorization domain `R`, let `f` be a
power series some power `f ^ n`, `n ≠ 0`, of which has integral coefficients. Then `f` has bounded
denominators exactly when it has integral coefficients. -/
theorem hasBoundedDenominators_ofPowerSeries_iff_of_isInteger_coeff_pow [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [CommRing A] [IsDomain A] [Algebra R A] [FaithfulSMul R A]
    {f : PowerSeries A} {n : ℕ} (hn : n ≠ 0)
    (hfn : ∀ k, IsInteger R (PowerSeries.coeff k (f ^ n))) :
    (ofPowerSeries Γ A f).HasBoundedDenominators R ↔ ∀ k, IsInteger R (PowerSeries.coeff k f) := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ hasBoundedDenominators_ofPowerSeries_iff.mpr
    ⟨1, one_mem _, fun k ↦ by simpa using hf k⟩⟩
  rw [ofPowerSeries_apply, hasBoundedDenominators_embDomain_iff] at hf
  exact hf.isInteger_coeff_of_isInteger_coeff_pow hn fun k ↦ by simpa [← map_pow] using hfn k

end HahnSeries
