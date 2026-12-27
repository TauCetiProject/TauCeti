/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.LocallyConstant.Algebra
public import TauCeti.RingTheory.Spectrum.Prime.LocallyConstant.Basic
import Mathlib.RingTheory.LocalProperties.Submodule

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

/-- Two units of `R` agree if they agree in the localization at every prime. -/
private theorem ext_atPrime {u v : Rˣ} (h : ∀ p : PrimeSpectrum R,
    Units.map
        (algebraMap R (Localization.AtPrime p.asIdeal) : R →* Localization.AtPrime p.asIdeal) u =
      Units.map
        (algebraMap R (Localization.AtPrime p.asIdeal) : R →* Localization.AtPrime p.asIdeal) v) :
    u = v :=
  Units.ext <| Module.eq_of_localization_maximal (fun P _ ↦ Localization.AtPrime P)
    (fun P _ ↦ Algebra.linearMap R (Localization.AtPrime P)) _ _ fun P _ ↦
      congrArg Units.val (h ⟨P, inferInstance⟩)

/-- The element `∑ₙ uⁿ eₙ` of `R`, for `eₙ` the idempotent of the fibre `f⁻¹{n}`. -/
private noncomputable def powVal (f : LocallyConstant (PrimeSpectrum R) ℤ) (u : Rˣ) : R :=
  ∑ n ∈ f.range_finite.toFinset, ((u ^ n : Rˣ) : R) * fiberIdempotent f.isLocallyConstant n

private theorem algebraMap_powVal (f : LocallyConstant (PrimeSpectrum R) ℤ) (u : Rˣ)
    (p : PrimeSpectrum R) {L : Type*} [CommRing L] [Algebra R L]
    [IsLocalization.AtPrime L p.asIdeal] :
    algebraMap R L (powVal f u) = algebraMap R L ((u ^ f p : Rˣ) : R) :=
  algebraMap_atPrime_sum_mul_fiberIdempotent f.isLocallyConstant (fun n ↦ ((u ^ n : Rˣ) : R)) p
    (by simp)

private theorem powVal_mul_powVal_inv (f : LocallyConstant (PrimeSpectrum R) ℤ) (u : Rˣ) :
    powVal f u * powVal f u⁻¹ = 1 :=
  Module.eq_of_localization_maximal (fun P _ ↦ Localization.AtPrime P)
    (fun P _ ↦ Algebra.linearMap R (Localization.AtPrime P)) _ _ fun P _ ↦ by
      simp only [Algebra.linearMap_apply, map_mul, algebraMap_powVal _ _ ⟨P, inferInstance⟩]
      rw [← map_mul, ← Units.val_mul, ← mul_zpow, mul_inv_cancel, one_zpow, Units.val_one]

/-- The unit which is `u ^ n` on the fibre `f⁻¹{n}`. -/
private noncomputable def pow (f : LocallyConstant (PrimeSpectrum R) ℤ) (u : Rˣ) : Rˣ where
  val := powVal f u
  inv := powVal f u⁻¹
  val_inv := powVal_mul_powVal_inv f u
  inv_val := by rw [mul_comm, powVal_mul_powVal_inv]

private theorem map_pow_atPrime (f : LocallyConstant (PrimeSpectrum R) ℤ) (u : Rˣ)
    (p : PrimeSpectrum R) (L : Type*) [CommRing L] [Algebra R L]
    [IsLocalization.AtPrime L p.asIdeal] :
    Units.map (algebraMap R L : R →* L) (pow f u) =
      Units.map (algebraMap R L : R →* L) u ^ f p := by
  rw [← map_zpow]
  exact Units.ext (algebraMap_powVal f u p)

/-- The ring homomorphism `H(R) →+* Module.End ℤ (Additive Rˣ)` through which locally constant
integer functions act on the additive group of units: it sends `f` to `u ↦ u ^ f`. -/
noncomputable def locallyConstantToEnd :
    LocallyConstant (PrimeSpectrum R) ℤ →+* Module.End ℤ (Additive Rˣ) where
  toFun f := AddMonoidHom.toIntLinearMap <| MonoidHom.toAdditive
    { toFun := pow f
      map_one' := ext_atPrime fun p ↦ by
        rw [map_pow_atPrime _ _ p, map_one, one_zpow]
      map_mul' := fun u v ↦ ext_atPrime fun p ↦ by
        rw [map_mul, map_pow_atPrime _ _ p, map_pow_atPrime _ _ p, map_pow_atPrime _ _ p, map_mul,
          mul_zpow] }
  map_one' := LinearMap.ext fun x ↦ Additive.toMul.injective <| ext_atPrime fun p ↦ by
    simp [map_pow_atPrime _ _ p]
  map_zero' := LinearMap.ext fun x ↦ Additive.toMul.injective <| ext_atPrime fun p ↦ by
    simp [map_pow_atPrime _ _ p]
  map_add' f g := LinearMap.ext fun x ↦ Additive.toMul.injective <| ext_atPrime fun p ↦ by
    simp [map_pow_atPrime _ _ p, zpow_add]
  map_mul' f g := LinearMap.ext fun x ↦ Additive.toMul.injective <| ext_atPrime fun p ↦ by
    simp [map_pow_atPrime _ _ p, zpow_mul']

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
  refine ⟨?_, fun h ↦ Additive.toMul.injective <| ext_atPrime fun p ↦ ?_⟩
  · rintro rfl p
    exact map_atPrime_locallyConstant_smul f x p _
  · exact ((h p).trans (map_atPrime_locallyConstant_smul f x p _).symm)

/-- **Locally constant powers on fibres.** Over any finite set of integers containing the values of
`f`, the unit `u ^ f` is `∑ₙ uⁿ eₙ`, for `eₙ` the idempotent of the fibre `f⁻¹{n}`. -/
theorem val_locallyConstant_smul (f : LocallyConstant (PrimeSpectrum R) ℤ) {s : Finset ℤ}
    (hs : Set.range f ⊆ s) (x : Additive Rˣ) :
    ((f • x).toMul : R) =
      ∑ n ∈ s, ((x.toMul ^ n : Rˣ) : R) * fiberIdempotent f.isLocallyConstant n := by
  rw [toMul_smul]
  refine Finset.sum_subset (by simpa using hs) fun n _ hn ↦ ?_
  rw [(fiberIdempotent_eq_zero_iff f.isLocallyConstant).2 (by simpa using hn), mul_zero]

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
  have hs : Set.range (f.comap ⟨comap ψ, continuous_comap ψ⟩) ⊆ f.range_finite.toFinset := by
    rintro _ ⟨p, rfl⟩
    simp
  refine Additive.toMul.injective <| Units.ext ?_
  rw [val_locallyConstant_smul _ hs]
  simp [val_locallyConstant_smul f (s := f.range_finite.toFinset) (by simp),
    map_fiberIdempotent_comap, ← map_zpow]

end Units
