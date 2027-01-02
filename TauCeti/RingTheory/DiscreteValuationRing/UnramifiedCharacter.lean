/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.OrderOfVanishing.Noetherian

/-!
# Unramified characters of a split torus over a discretely valued field

Let `R` be a discrete valuation ring with fraction field `K` and uniformizer `ϖ`. A character of the
split torus `(Kˣ) ^ m` is unramified if it is trivial on the points `(Rˣ) ^ m`. This file shows that
its values at the points `ϖ ^ l`, for `l : m → ℤ`, can be prescribed by any homomorphism on `ℤ ^ m`.

## Main results

* `IsDiscreteValuationRing.exists_monoidHom_apply_zpow_eq`: the statement above.

## References

* P. Cartier, *Representations of p-adic groups: a survey*, Proc. Sympos. Pure Math. 33.1 (1979),
  §3.
-/

public section

open scoped WithZero

/-- **Unramified characters of a split torus.** Let `π` be the image in the fraction field `K` of a
uniformizer of the discrete valuation ring `R`. Every homomorphism `ψ` on `ℤ ^ m` is the function
`l ↦ χ (π ^ l)` for a homomorphism `χ` on `(Kˣ) ^ m` that is trivial on `(Rˣ) ^ m`. -/
theorem IsDiscreteValuationRing.exists_monoidHom_apply_zpow_eq {R K m M : Type*} [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    [MulOneClass M] {ϖ : R} {π : Kˣ} (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (ψ : Multiplicative (m → ℤ) →* M) :
    ∃ χ : (m → Kˣ) →* M, (∀ r : m → Rˣ, χ (fun i ↦ Units.map (algebraMap R K) (r i)) = 1) ∧
      ∀ l : m → ℤ, χ (fun i ↦ π ^ l i) = ψ (.ofAdd l) := by
  -- the normalized valuation `v` of `Kˣ`, and the homomorphism `L` applying it to each coordinate
  let v : Kˣ →* Multiplicative ℤ := WithZero.unitsWithZeroEquiv.toMonoidHom.comp
    (Units.map (Ring.ordFrac R : K →*₀ ℤᵐ⁰).toMonoidHom)
  have hv (x : Kˣ) : (v x : ℤᵐ⁰) = Ring.ordFrac R (x : K) := by simp [v]
  let L : (m → Kˣ) →* Multiplicative (m → ℤ) :=
    (MulEquiv.funMultiplicative m ℤ).symm.toMonoidHom.comp (v.compLeft m)
  have hL {x : m → Kˣ} {l : m → ℤ} (h : ∀ i, v (x i) = .ofAdd (l i)) : L x = .ofAdd l := by
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_eq]
    funext i
    rw [MonoidHom.compLeft_apply, Function.comp_apply, h, MulEquiv.piMultiplicative_apply,
      toAdd_ofAdd]
  refine ⟨ψ.comp L, fun r ↦ ?_, fun l ↦ ?_⟩
  · rw [MonoidHom.comp_apply, hL (l := 0) fun i ↦ WithZero.coe_injective ?_, ofAdd_zero, map_one]
    rw [hv, Units.coe_map, MonoidHom.coe_ofClass, Ring.ordFrac_of_isUnit (r i).isUnit,
      Pi.zero_apply, ofAdd_zero, WithZero.coe_one]
  · have hvπ : v π = .ofAdd 1 := WithZero.coe_injective <| by
      rw [hv, ← hπ, Ring.ordFrac_irreducible hϖ, WithZero.exp_eq_coe_ofAdd]
    rw [MonoidHom.comp_apply, hL fun i ↦ ?_]
    rw [map_zpow, hvπ, ← ofAdd_zsmul, smul_eq_mul, mul_one]
