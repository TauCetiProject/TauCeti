/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Pairing
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.ExteriorPower.PairingDual

/-!
# Polyvector fields and differential forms

The universal property of Kähler differentials identifies derivations with the dual of the
Kähler module. Taking exterior powers and applying the exterior-power dual pairing pairs
polyvectors with differential forms. When the Kähler module is finite projective, this map is
an isomorphism to the dual of the corresponding exterior power.

## Main declarations

* `KaehlerDifferential.Polyvector` is the module of polyvector fields of a given degree.
* `KaehlerDifferential.polyvectorPairing` is the map to the dual of differential forms.
* `KaehlerDifferential.polyvectorPairingEquiv` is its finite-projective refinement.

## References

* V. Ginzburg, *Lectures on noncommutative geometry*, arXiv:math/0506603, §6.1.
* G. Hochschild, B. Kostant and A. Rosenberg, *Differential forms on regular affine algebras*,
  Trans. Amer. Math. Soc. 102 (1962), §5.
-/

public section

open Module

namespace KaehlerDifferential

variable (k A : Type*) [CommRing k] [CommRing A] [Algebra k A]

/-- Polyvectors of degree `n` are the `n`th exterior power of the module of derivations. -/
abbrev Polyvector (n : ℕ) := ⋀[A]^n (Derivation k A A)

/-- The exterior pairing of polyvector fields with differential forms. -/
noncomputable def polyvectorPairing (n : ℕ) :
    Polyvector k A n →ₗ[A] Module.Dual A (⋀[A]^n Ω[A⁄k]) :=
  (exteriorPower.pairingDual A Ω[A⁄k] n).comp
    (exteriorPower.map n (linearMapEquivDerivation k A).symm.toLinearMap)

variable {k A}

/-- The pairing of pure wedges is the determinant of the pairings in degree one. -/
@[simp]
lemma polyvectorPairing_ιMulti_ιMulti (n : ℕ) (derivs : Fin n → Derivation k A A)
    (forms : Fin n → Ω[A⁄k]) :
    polyvectorPairing k A n (exteriorPower.ιMulti A n derivs) (exteriorPower.ιMulti A n forms) =
      (Matrix.of fun i j ↦ (derivs j).liftKaehlerDifferential (forms i)).det := by
  rw [polyvectorPairing, LinearMap.comp_apply, exteriorPower.map_apply_ιMulti,
    exteriorPower.pairingDual_ιMulti_ιMulti]
  simp only [Function.comp_apply, LinearEquiv.coe_toLinearMap, linearMapEquivDerivation_symm_apply]

/-- On a wedge of differentials the pairing is the determinant of the derivation evaluations. -/
lemma polyvectorPairing_ιMulti_ιMulti_D (n : ℕ) (derivs : Fin n → Derivation k A A)
    (a : Fin n → A) :
    polyvectorPairing k A n (exteriorPower.ιMulti A n derivs)
      (exteriorPower.ιMulti A n (fun i ↦ D k A (a i))) =
      (Matrix.of fun i j ↦ derivs j (a i)).det := by
  simp only [polyvectorPairing_ιMulti_ιMulti, Derivation.liftKaehlerDifferential_comp_D]

variable (k A)

/-- Polyvectors are the dual of differential forms when the Kähler module is finite projective. -/
noncomputable def polyvectorPairingEquiv [Module.Finite A Ω[A⁄k]] [Module.Projective A Ω[A⁄k]]
    (n : ℕ) : Polyvector k A n ≃ₗ[A] Module.Dual A (⋀[A]^n Ω[A⁄k]) :=
  ((linearMapEquivDerivation k A).symm.exteriorPower n).trans
    (exteriorPower.pairingDualEquiv A Ω[A⁄k] n)

@[simp] lemma polyvectorPairingEquiv_apply
    [Module.Finite A Ω[A⁄k]] [Module.Projective A Ω[A⁄k]] (n : ℕ) (w : Polyvector k A n) :
    polyvectorPairingEquiv k A n w = polyvectorPairing k A n w := by
  rw [polyvectorPairingEquiv, polyvectorPairing, LinearEquiv.trans_apply,
    exteriorPower.coe_pairingDualEquiv, LinearMap.comp_apply, ← LinearEquiv.coe_toLinearMap,
    LinearEquiv.exteriorPower_toLinearMap]

/-- The linear map underlying `KaehlerDifferential.polyvectorPairingEquiv` is
`KaehlerDifferential.polyvectorPairing`. -/
@[simp] lemma toLinearMap_polyvectorPairingEquiv
    [Module.Finite A Ω[A⁄k]] [Module.Projective A Ω[A⁄k]] (n : ℕ) :
    (polyvectorPairingEquiv k A n).toLinearMap = polyvectorPairing k A n :=
  LinearMap.ext (polyvectorPairingEquiv_apply k A n)

/-- Under the degree-one identifications, the exterior pairing is the Kähler pairing. -/
@[simp]
lemma polyvectorPairing_one (w : Polyvector k A 1) (z : ⋀[A]^1 Ω[A⁄k]) :
    polyvectorPairing k A 1 w z =
      (exteriorPower.oneEquiv A (Derivation k A A) w).liftKaehlerDifferential
        (exteriorPower.oneEquiv A Ω[A⁄k] z) := by
  rw [polyvectorPairing, LinearMap.comp_apply, exteriorPower.pairingDual_one,
    ← LinearEquiv.coe_toLinearMap (exteriorPower.oneEquiv A (Dual A Ω[A⁄k])),
        ← LinearMap.comp_apply,
    exteriorPower.oneEquiv_naturality]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, linearMapEquivDerivation_symm_apply]

/-- Under the degree-zero identifications, the exterior pairing is scalar multiplication. -/
@[simp]
lemma polyvectorPairing_zero (w : Polyvector k A 0) (z : ⋀[A]^0 Ω[A⁄k]) :
    polyvectorPairing k A 0 w z =
      exteriorPower.zeroEquiv A (Derivation k A A) w * exteriorPower.zeroEquiv A Ω[A⁄k] z := by
  rw [polyvectorPairing, LinearMap.comp_apply, exteriorPower.pairingDual_zero,
    ← LinearEquiv.coe_toLinearMap (exteriorPower.zeroEquiv A (Dual A Ω[A⁄k])),
        ← LinearMap.comp_apply,
    exteriorPower.zeroEquiv_naturality, LinearEquiv.coe_toLinearMap]

end KaehlerDifferential
