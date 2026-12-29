/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.LocallyConstant.Algebra
public import TauCeti.RingTheory.Spectrum.Prime.LocallyConstant.Basic
import TauCeti.RingTheory.Localization.AtPrime.Basic
import TauCeti.RingTheory.Spectrum.Prime.LocallyConstant.AlgHom

/-!
# Locally constant powers of units

Let `R` be a commutative ring and `H(R) = LocallyConstant (Spec R) ℤ` the ring of locally constant
integer functions on its prime spectrum. A unit `u` of `R` can be raised to a power `f ∈ H(R)`: the
function `f` takes finitely many values `n`, on clopen fibres `f⁻¹{n}`, and `u ^ f` is the unit
which is `u ^ n` on the fibre `f⁻¹{n}`. It is characterised by its images in the localizations of
`R`: in `R_𝔭` the unit `u ^ f` becomes `u ^ f(𝔭)`. Such exponents are needed because the rank of a
finite projective module is a locally constant function rather than an integer, and determinants of
automorphisms are raised to such ranks when modules are tensored.

The exponent laws `u ^ (f + g) = u ^ f u ^ g`, `u ^ (f g) = (u ^ g) ^ f`, `u ^ 0 = 1`, `u ^ 1 = u`
and `(u v) ^ f = u ^ f v ^ f` say that the additive group `Additive Rˣ` is a module over `H(R)`, and
this is how the powers are packaged: `u ^ f` is `f • Additive.ofMul u`. This is the analogue for
units of the action of `H(R)` on the Picard group
(`CommRing.Pic.instModuleLocallyConstantAdditive`).

## Main definitions

* `Units.locallyConstantToEnd`: the ring homomorphism `H(R) →+* Module.End ℤ (Additive Rˣ)` sending
  `f` to `u ↦ u ^ f`.
* `Units.instModuleLocallyConstantAdditive`: the `H(R)`-module structure on `Additive Rˣ`.

## Main results

* `Units.val_locallyConstant_smul`: `u ^ f = ∑ₙ uⁿ eₙ`, for `eₙ` the idempotent of the fibre
  `f⁻¹{n}`.
* `Units.map_atPrime_locallyConstant_smul`: the image of `u ^ f` in `R_𝔭` is `u ^ f(𝔭)`, and
  `Units.eq_locallyConstant_smul_iff`: this characterises `u ^ f`.
* `Units.const_locallyConstant_smul`: constant exponents give the usual powers.
* `Units.map_locallyConstant_smul`: along `ψ : R →+* S`, the image of `u ^ f` is
  `ψ(u) ^ (f ∘ Spec ψ)`.
-/

public section

open PrimeSpectrum

namespace Units

variable {R : Type*} [CommRing R]

/-- The unit which is `u ^ n` on the fibre `f⁻¹{n}`: the element of `R` defined by the locally
constant function `p ↦ u ^ f p` on `Spec R`. -/
private noncomputable def pow (f : LocallyConstant (PrimeSpectrum R) ℤ) (u : Rˣ) : Rˣ :=
  Units.map (locallyConstantAlgHom R R : LocallyConstant (PrimeSpectrum R) R →* R)
    { val := f.map fun n ↦ ((u ^ n : Rˣ) : R)
      inv := f.map fun n ↦ ((u⁻¹ ^ n : Rˣ) : R)
      val_inv := by ext; simp
      inv_val := by ext; simp }

private theorem val_pow (f : LocallyConstant (PrimeSpectrum R) ℤ) (u : Rˣ) :
    (pow f u : R) = locallyConstantAlgHom R R (f.map fun n ↦ ((u ^ n : Rˣ) : R)) :=
  rfl

private theorem map_pow_atPrime (f : LocallyConstant (PrimeSpectrum R) ℤ) (u : Rˣ)
    (p : PrimeSpectrum R) (L : Type*) [CommRing L] [Algebra R L]
    [IsLocalization.AtPrime L p.asIdeal] :
    Units.map (algebraMap R L : R →* L) (pow f u) =
      Units.map (algebraMap R L : R →* L) u ^ f p := by
  ext
  simp [val_pow, algebraMap_atPrime_locallyConstantAlgHom _ p, ← map_zpow]

/-- The ring homomorphism `H(R) →+* Module.End ℤ (Additive Rˣ)` through which locally constant
integer functions act on the additive group of units: it sends `f` to `u ↦ u ^ f`. -/
noncomputable def locallyConstantToEnd :
    LocallyConstant (PrimeSpectrum R) ℤ →+* Module.End ℤ (Additive Rˣ) where
  toFun f := AddMonoidHom.toIntLinearMap <| MonoidHom.toAdditive
    { toFun := pow f
      map_one' := ext_of_localization_atPrime fun p ↦ by
        rw [map_pow_atPrime _ _ p, map_one, one_zpow]
      map_mul' := fun u v ↦ ext_of_localization_atPrime fun p ↦ by
        rw [map_mul, map_pow_atPrime _ _ p, map_pow_atPrime _ _ p, map_pow_atPrime _ _ p, map_mul,
          mul_zpow] }
  map_one' := LinearMap.ext fun x ↦ Additive.toMul.injective <|
    ext_of_localization_atPrime fun p ↦ by simp [map_pow_atPrime _ _ p]
  map_zero' := LinearMap.ext fun x ↦ Additive.toMul.injective <|
    ext_of_localization_atPrime fun p ↦ by simp [map_pow_atPrime _ _ p]
  map_add' f g := LinearMap.ext fun x ↦ Additive.toMul.injective <|
    ext_of_localization_atPrime fun p ↦ by simp [map_pow_atPrime _ _ p, zpow_add]
  map_mul' f g := LinearMap.ext fun x ↦ Additive.toMul.injective <|
    ext_of_localization_atPrime fun p ↦ by simp [map_pow_atPrime _ _ p, zpow_mul']

/-- **Locally constant powers of units.** The additive group `Additive Rˣ` is a module over the ring
`H(R) = LocallyConstant (Spec R) ℤ`: the unit `f • Additive.ofMul u`, that is `u ^ f`, is `u ^ n` on
the fibre `f⁻¹{n}` (`Units.val_locallyConstant_smul`, `Units.map_atPrime_locallyConstant_smul`). -/
noncomputable instance instModuleLocallyConstantAdditive :
    Module (LocallyConstant (PrimeSpectrum R) ℤ) (Additive Rˣ) :=
  Module.compHom _ locallyConstantToEnd

/-- `Units.locallyConstantToEnd f` is the action of `f` on the additive group of units. -/
theorem locallyConstantToEnd_apply (f : LocallyConstant (PrimeSpectrum R) ℤ) (x : Additive Rˣ) :
    locallyConstantToEnd f x = f • x :=
  rfl

private theorem toMul_smul (f : LocallyConstant (PrimeSpectrum R) ℤ) (x : Additive Rˣ) :
    (f • x).toMul = pow f x.toMul := by
  rw [← locallyConstantToEnd_apply]
  simp [locallyConstantToEnd]

/-- **Localization of a locally constant power.** In a localization of `R` at a prime `p`, the unit
`u ^ f` becomes the power of `u` with exponent the integer `f p`. -/
theorem map_atPrime_locallyConstant_smul (f : LocallyConstant (PrimeSpectrum R) ℤ)
    (x : Additive Rˣ) (p : PrimeSpectrum R) (L : Type*) [CommRing L] [Algebra R L]
    [IsLocalization.AtPrime L p.asIdeal] :
    Units.map (algebraMap R L : R →* L) (f • x).toMul =
      Units.map (algebraMap R L : R →* L) x.toMul ^ f p := by
  rw [toMul_smul, map_pow_atPrime f x.toMul p L]

/-- **Characterization of locally constant powers.** A unit is `u ^ f` if and only if it becomes
`u ^ f(p)` in the localization of `R` at every prime `p`. -/
theorem eq_locallyConstant_smul_iff {f : LocallyConstant (PrimeSpectrum R) ℤ}
    {x y : Additive Rˣ} :
    y = f • x ↔ ∀ p : PrimeSpectrum R,
      Units.map
          (algebraMap R (Localization.AtPrime p.asIdeal) : R →* Localization.AtPrime p.asIdeal)
          y.toMul =
        Units.map
          (algebraMap R (Localization.AtPrime p.asIdeal) : R →* Localization.AtPrime p.asIdeal)
          x.toMul ^ f p := by
  refine ⟨?_, fun h ↦ Additive.toMul.injective <| ext_of_localization_atPrime fun p ↦ ?_⟩
  · rintro rfl p
    exact map_atPrime_locallyConstant_smul f x p _
  · exact (h p).trans (map_atPrime_locallyConstant_smul f x p _).symm

/-- **Locally constant powers on fibres.** Over any finite set of integers containing the values of
`f`, the unit `u ^ f` is `∑ₙ uⁿ eₙ`, for `eₙ` the idempotent of the fibre `f⁻¹{n}`. -/
theorem val_locallyConstant_smul (f : LocallyConstant (PrimeSpectrum R) ℤ) {s : Finset ℤ}
    (hs : Set.range f ⊆ s) (x : Additive Rˣ) :
    ((f • x).toMul : R) =
      ∑ n ∈ s, ((x.toMul ^ n : Rˣ) : R) * fiberIdempotent f.isLocallyConstant n := by
  rw [toMul_smul, val_pow]
  exact (eq_locallyConstantAlgHom_of_algebraMap_atPrime _ fun p ↦
    algebraMap_atPrime_sum_mul_fiberIdempotent f.isLocallyConstant
      (fun n ↦ ((x.toMul ^ n : Rˣ) : R)) p (hs ⟨p, rfl⟩)).symm

/-- Constant exponents act by the usual powers. -/
@[simp]
theorem const_locallyConstant_smul (n : ℤ) (x : Additive Rˣ) :
    LocallyConstant.const (PrimeSpectrum R) n • x = n • x :=
  (eq_locallyConstant_smul_iff.2 fun p ↦ by simp).symm

/-- **Locally constant powers and ring homomorphisms.** Along `ψ : R →+* S`, the image of `u ^ f` is
`ψ(u) ^ (f ∘ Spec ψ)`. -/
theorem map_locallyConstant_smul {S : Type*} [CommRing S] (ψ : R →+* S)
    (f : LocallyConstant (PrimeSpectrum R) ℤ) (x : Additive Rˣ) :
    (Units.map (ψ : R →* S)).toAdditive (f • x) =
      f.comap ⟨comap ψ, continuous_comap ψ⟩ • (Units.map (ψ : R →* S)).toAdditive x := by
  refine Additive.toMul.injective <| Units.ext ?_
  simp only [MonoidHom.toAdditive_apply_apply, toMul_ofMul, toMul_smul, Units.coe_map, val_pow]
  refine (map_locallyConstantAlgHom ψ ψ rfl _).trans (congrArg _ <| LocallyConstant.ext fun p ↦ ?_)
  simp [← map_zpow]

end Units
