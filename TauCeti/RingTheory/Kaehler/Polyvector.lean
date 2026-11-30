/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Pairing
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
lemma polyvectorPairing_ιMulti (n : ℕ) (derivs : Fin n → Derivation k A A)
    (forms : Fin n → Ω[A⁄k]) :
    polyvectorPairing k A n (exteriorPower.ιMulti A n derivs) (exteriorPower.ιMulti A n forms) =
      (Matrix.of fun i j ↦ (derivs j).liftKaehlerDifferential (forms i)).det := by
  rw [polyvectorPairing, LinearMap.comp_apply, exteriorPower.map_apply_ιMulti,
    exteriorPower.pairingDual_ιMulti_ιMulti]
  rfl

/-- On a wedge of differentials the pairing is the determinant of the derivation evaluations. -/
lemma polyvectorPairing_ιMulti_D (n : ℕ) (derivs : Fin n → Derivation k A A) (a : Fin n → A) :
    polyvectorPairing k A n (exteriorPower.ιMulti A n derivs)
      (exteriorPower.ιMulti A n (fun i ↦ D k A (a i))) =
      (Matrix.of fun i j ↦ derivs j (a i)).det := by
  rw [polyvectorPairing_ιMulti]
  simp only [Derivation.liftKaehlerDifferential_comp_D]

variable (k A)

/-- Polyvectors are the dual of differential forms when the Kähler module is finite projective. -/
noncomputable def polyvectorPairingEquiv [Module.Finite A Ω[A⁄k]] [Module.Projective A Ω[A⁄k]]
    (n : ℕ) : Polyvector k A n ≃ₗ[A] Module.Dual A (⋀[A]^n Ω[A⁄k]) :=
  LinearEquiv.ofBijective (polyvectorPairing k A n) <| by
    let e : Module.Dual A Ω[A⁄k] ≃ₗ[A] Derivation k A A := linearMapEquivDerivation k A
    have h : e.toLinearMap ∘ₗ e.symm.toLinearMap = LinearMap.id := e.comp_symm
    have hmap : Function.Bijective (exteriorPower.map n e.symm.toLinearMap) :=
      ⟨exteriorPower.map_injective _ h, exteriorPower.map_surjective e.symm.surjective⟩
    simpa only [polyvectorPairing, LinearMap.coe_comp, exteriorPower.coe_pairingDualEquiv, e] using
      (exteriorPower.pairingDualEquiv A Ω[A⁄k] n).bijective.comp hmap

@[simp] lemma polyvectorPairingEquiv_apply
    [Module.Finite A Ω[A⁄k]] [Module.Projective A Ω[A⁄k]] (n : ℕ) (w : Polyvector k A n) :
    polyvectorPairingEquiv k A n w = polyvectorPairing k A n w := by
  unfold polyvectorPairingEquiv
  rfl

/-- Under the degree-one identifications, the exterior pairing is the Kähler pairing. -/
lemma polyvectorPairing_one (w : Polyvector k A 1) (z : ⋀[A]^1 Ω[A⁄k]) :
    polyvectorPairing k A 1 w z =
      (exteriorPower.oneEquiv A (Derivation k A A) w).liftKaehlerDifferential
        (exteriorPower.oneEquiv A Ω[A⁄k] z) := by
  have hw : exteriorPower.ιMulti A 1 (fun _ ↦ exteriorPower.oneEquiv A (Derivation k A A) w) = w :=
    (exteriorPower.oneEquiv A (Derivation k A A)).injective (by simp)
  have hz : exteriorPower.ιMulti A 1 (fun _ ↦ exteriorPower.oneEquiv A Ω[A⁄k] z) = z :=
    (exteriorPower.oneEquiv A Ω[A⁄k]).injective (by simp)
  conv_lhs => rw [← hw, ← hz, polyvectorPairing_ιMulti, Matrix.det_fin_one]
  rfl

/-- Under the degree-zero identifications, the exterior pairing is scalar multiplication. -/
lemma polyvectorPairing_zero (w : Polyvector k A 0) (z : ⋀[A]^0 Ω[A⁄k]) :
    polyvectorPairing k A 0 w z =
      exteriorPower.zeroEquiv A (Derivation k A A) w * exteriorPower.zeroEquiv A Ω[A⁄k] z := by
  let dw : Fin 0 → Derivation k A A := Fin.elim0
  let dz : Fin 0 → Ω[A⁄k] := Fin.elim0
  have hw : exteriorPower.zeroEquiv A (Derivation k A A) w • exteriorPower.ιMulti A 0 dw = w :=
    (exteriorPower.zeroEquiv A (Derivation k A A)).injective (by simp)
  have hz : exteriorPower.zeroEquiv A Ω[A⁄k] z • exteriorPower.ιMulti A 0 dz = z :=
    (exteriorPower.zeroEquiv A Ω[A⁄k]).injective (by simp)
  calc
    _ = polyvectorPairing k A 0
        (exteriorPower.zeroEquiv A (Derivation k A A) w • exteriorPower.ιMulti A 0 dw)
        (exteriorPower.zeroEquiv A Ω[A⁄k] z • exteriorPower.ιMulti A 0 dz) := by rw [hw, hz]
    _ = _ := by
      rw [(polyvectorPairing k A 0).map_smul, LinearMap.smul_apply, map_smul,
        polyvectorPairing_ιMulti, Matrix.det_fin_zero]
      simp only [smul_eq_mul, mul_one]

/-- The dual of differential forms vanishes above the size of a finite generating family. -/
lemma subsingleton_dual_exteriorPower_of_span_eq_top_of_card_lt
    {ι : Type*} [Finite ι] (g : ι → Ω[A⁄k])
    (hg : Submodule.span A (Set.range g) = ⊤) {n : ℕ} (hn : Nat.card ι < n) :
    Subsingleton (Module.Dual A (⋀[A]^n Ω[A⁄k])) := by
  let := exteriorPower.subsingleton_of_span_eq_top_of_card_lt g hg n hn
  infer_instance

end KaehlerDifferential
