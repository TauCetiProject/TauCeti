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

namespace TauCeti.LaurentSeries

variable {R : Type*} [CommRing R]

/-- Laurent series form a differential ring with the derivation `d/dX`. The algebra structure over
`ℤ` is given explicitly: instance search finds the one which `R⸨X⸩` inherits from its coefficients,
which is not reducibly the canonical one that `Differential` uses. -/
noncomputable instance instDifferential : Differential R⸨X⸩ where
  deriv := @Derivation.mk' ℤ _ R⸨X⸩ _ (Ring.toIntAlgebra _) R⸨X⸩ _ _ _
    (derivative R).toAddMonoidHom.toIntLinearMap fun f g ↦
      (derivative_mul f g).trans (by rw [add_comm, mul_comm (derivative R f)]; rfl)

/-- The derivation of the differential ring `R⸨X⸩` is the coefficientwise derivative. -/
theorem deriv_eq_derivative (f : R⸨X⸩) : f′ = derivative R f :=
  (rfl)

/-- The coefficient of `Xⁿ` in `f′` is `n + 1` times that of `Xⁿ⁺¹` in `f`. -/
@[simp]
theorem coeff_deriv (f : R⸨X⸩) (n : ℤ) : (f′).coeff n = (n + 1) • f.coeff (n + 1) := by
  rw [deriv_eq_derivative, coeff_derivative]

/-- The coefficients are constants of the differential ring `R⸨X⸩`. -/
@[simp]
theorem deriv_algebraMap (r : R) : (algebraMap R R⸨X⸩ r)′ = 0 := by
  rw [← mul_one (algebraMap R R⸨X⸩ r), laurentSeries_algebraMap_mul_eq_smul, deriv_eq_derivative,
    map_smul, ← laurentSeriesDerivation_apply, Derivation.map_one_eq_zero, smul_zero]

/-- The derivation of `R⸨X⸩` is not zero, since `X′ = 1`. -/
theorem deriv_ne_zero [Nontrivial R] : Differential.deriv (R := R⸨X⸩) ≠ 0 := by
  intro h
  have := congr(($h (single 1 1)).coeff 0)
  simp at this

/-- Over a ring without additive torsion, every constant of `R⸨X⸩` is a coefficient. -/
instance instContainConstants [IsAddTorsionFree R] : Differential.ContainConstants R R⸨X⸩ where
  mem_range_of_deriv_eq_zero {f} hf := by
    rw [deriv_eq_derivative, derivative_eq_zero_iff_eq_single] at hf
    refine ⟨f.coeff 0, ?_⟩
    rw [← mul_one (algebraMap R R⸨X⸩ _), laurentSeries_algebraMap_mul_eq_smul,
      ← single_zero_mul_eq_smul, mul_one, ← hf]

end TauCeti.LaurentSeries
