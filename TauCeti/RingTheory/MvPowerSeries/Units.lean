/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.MvPowerSeries.Inverse

/-!
# Units of multivariate power series rings

Over a ring, a multivariate power series is a unit exactly when its constant coefficient is. This
file records this as an `IsLocalHom` instance for `MvPowerSeries.constantCoeff`.

The units whose constant coefficient is `1` form a subgroup of the group of units, the kernel of the
constant coefficient. This file records its closure properties in terms of
`MvPowerSeries.constantCoeff`.

## Main results

* `MvPowerSeries.isLocalHom_constantCoeff`: the constant coefficient is a local homomorphism.
* `MvPowerSeries.constantCoeff_val_inv_eq_one`: closure under inverses.
* `MvPowerSeries.constantCoeff_val_prod_zpow_eq_one`: closure under finite products of integer
  powers.
-/

public section

namespace MvPowerSeries

/-- The constant coefficient is a local homomorphism: a power series is a unit exactly when its
constant coefficient is. -/
instance isLocalHom_constantCoeff {σ R : Type*} [Ring R] :
    IsLocalHom (constantCoeff (σ := σ) (R := R)) :=
  ⟨fun _ ↦ isUnit_iff_constantCoeff.mpr⟩

/-- The inverse of a unit with constant coefficient `1` has constant coefficient `1`. -/
theorem constantCoeff_val_inv_eq_one {σ R : Type*} [Semiring R] {u : (MvPowerSeries σ R)ˣ}
    (hu : constantCoeff (u : MvPowerSeries σ R) = 1) :
    constantCoeff ((u⁻¹ : (MvPowerSeries σ R)ˣ) : MvPowerSeries σ R) = 1 := by
  have h := congrArg constantCoeff u.mul_inv
  rwa [map_mul, hu, one_mul, map_one] at h

/-- A finite product of integer powers of units with constant coefficient `1` has constant
coefficient `1`. -/
theorem constantCoeff_val_prod_zpow_eq_one {σ R κ : Type*} [CommSemiring R] {s : Finset κ}
    {u : κ → (MvPowerSeries σ R)ˣ} (hu : ∀ i ∈ s, constantCoeff (u i : MvPowerSeries σ R) = 1)
    (a : κ → ℤ) :
    constantCoeff ((∏ i ∈ s, u i ^ a i : (MvPowerSeries σ R)ˣ) : MvPowerSeries σ R) = 1 := by
  let H : Subgroup (MvPowerSeries σ R)ˣ :=
    (Units.map (constantCoeff : MvPowerSeries σ R →+* R).toMonoidHom).ker
  have hH (v : (MvPowerSeries σ R)ˣ) : v ∈ H ↔ constantCoeff (v : MvPowerSeries σ R) = 1 := by
    simp [H, MonoidHom.mem_ker, Units.ext_iff]
  exact (hH _).1 (H.prod_mem fun i hi ↦ H.zpow_mem ((hH _).2 (hu i hi)) _)

end MvPowerSeries
