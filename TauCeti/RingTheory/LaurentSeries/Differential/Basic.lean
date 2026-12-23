/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Derivation.DifferentialRing
public import TauCeti.RingTheory.LaurentSeries.Derivative

/-!
# Laurent series as a differential ring

The ring `R⸨X⸩` of Laurent series is a differential ring for `f′ = df/dX`, which makes the theory
of differential modules (`TauCeti.IsDifferentialModuleMap`) available over it: a connection
`∂ + A` on the punctured formal disc is a differential module over `k⸨X⸩`.

Over a `ℤ`-torsion-free ring the constants are the coefficients: this is Mathlib's
`Differential.ContainConstants R R⸨X⸩`. In characteristic `p` it fails, since `(X ^ p)′ = 0`.
-/

public section

open HahnSeries LaurentSeries
open scoped Differential

variable {R : Type*} [CommRing R]

namespace TauCeti.LaurentSeries

/-- Laurent series form a differential ring with the derivation `d/dX`. -/
noncomputable instance instDifferential : Differential R⸨X⸩ where
  -- The `ℤ`-algebra structure is given explicitly: instance search finds the one which `R⸨X⸩`
  -- inherits from its coefficients, which is not reducibly the one that `Differential` uses.
  deriv := @Derivation.mk' ℤ _ R⸨X⸩ _ (Ring.toIntAlgebra _) R⸨X⸩ _ _ _
    (derivative R).toAddMonoidHom.toIntLinearMap fun f g ↦ by
      simpa only [laurentSeriesDerivation_apply, smul_eq_mul, AddMonoidHom.coe_toIntLinearMap,
        LinearMap.toAddMonoidHom_coe] using (laurentSeriesDerivation R).leibniz f g

end TauCeti.LaurentSeries

namespace LaurentSeries

/-- The derivation of the differential ring `R⸨X⸩` is the coefficientwise derivative. -/
theorem deriv_eq_derivative (f : R⸨X⸩) : f′ = derivative R f :=
  (rfl)

/-- The coefficient of `Xⁿ` in `f′` is `n + 1` times that of `Xⁿ⁺¹` in `f`. -/
@[simp]
theorem coeff_deriv (f : R⸨X⸩) (n : ℤ) : (f′).coeff n = (n + 1) • f.coeff (n + 1) := by
  rw [deriv_eq_derivative, coeff_derivative]

end LaurentSeries

namespace TauCeti.LaurentSeries

/-- The coefficients are constants of the differential ring `R⸨X⸩`. -/
@[simp]
theorem deriv_algebraMap (r : R) : (algebraMap R R⸨X⸩ r)′ = 0 := by
  rw [deriv_eq_derivative, ← laurentSeriesAlgebraDerivation_apply]
  exact @Derivation.map_algebraMap R R⸨X⸩ R⸨X⸩ _ _ _ _ _ Algebra.toModule
    (laurentSeriesAlgebraDerivation R) r

/-- The derivation of `R⸨X⸩` is not zero, since `X′ = 1`. -/
theorem deriv_ne_zero [Nontrivial R] : Differential.deriv (R := R⸨X⸩) ≠ 0 := by
  intro h
  have := congr(($h (single 1 1)).coeff 0)
  simp at this

/-- Over a ring without additive torsion, every constant of `R⸨X⸩` is a coefficient. -/
instance instContainConstants [IsAddTorsionFree R] : Differential.ContainConstants R R⸨X⸩ where
  mem_range_of_deriv_eq_zero {f} hf := by
    rw [deriv_eq_derivative, derivative_eq_zero_iff_exists_C] at hf
    simpa only [RingHom.mem_range, algebraMap_eq_C] using hf

end TauCeti.LaurentSeries
