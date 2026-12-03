/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.NNRat.Defs
public import TauCeti.RingTheory.DividedPowers.FactorialDvdPowIdeal
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Period
import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits

/-!
# Cyclotomic divisibility for rational powers and Teichmüller lifts

Let `A`, `B`, `S` be commutative rings with `A` a domain, `f : A →+* S`, and `π : B →+* S` a local
homomorphism. If `π x = f ζ` for a primitive `l`-th root of unity `ζ ∈ A` (`1 < l`), then for every
`m` coprime to `l`, `∑ i ∈ Finset.range m, x ^ i` is a unit in `B`, so `x ^ m - 1` is associated to
`x - 1` and any `d ∣ ∑ i ∈ Finset.range l, x ^ i` satisfies `d * (x ^ m - 1) ∣ x ^ l - 1`.

Applying this to a compatible `ℚ≥0`-power system `χ : Multiplicative ℚ≥0 →* B` at `a : ℚ≥0` with
`1 < a.den` gives `d * (χ (.ofAdd a) - 1) ∣ χ (.ofAdd 1) - 1`. For a `p`-adically complete domain
`A` with tilt `A♭ = PreTilt A p` and `ι : WittVector p A♭ →+* B` into a `p`-adically complete ring
`B` whose reduction modulo `TauCeti.factorialDvdPowIdeal B` factors through
`WittVector.fontaineTheta A p`, this yields
`(p : B) * (ι (teichmuller p (χ (.ofAdd a))) - 1) ∣ ι (mu p (χ (.ofAdd 1)))`.

## Main results

* `TauCeti.Perfectoid.isUnit_geom_sum_of_isPrimitiveRoot`,
  `TauCeti.Perfectoid.associated_pow_sub_one_of_isPrimitiveRoot`,
  `TauCeti.Perfectoid.mul_pow_sub_one_dvd_pow_sub_one_of_isPrimitiveRoot`: lifting cyclotomic
  geometric sums to units along a local homomorphism and the resulting divisibility.
* `TauCeti.Perfectoid.pow_num_apply_inv_den`, `TauCeti.Perfectoid.pow_den_apply_inv_den`,
  `TauCeti.Perfectoid.associated_apply_sub_one_of_isPrimitiveRoot`,
  `TauCeti.Perfectoid.mul_apply_sub_one_dvd_apply_one_sub_one`: rational-power versions for
  `χ : Multiplicative ℚ≥0 →* B`.
* `TauCeti.Perfectoid.fontaineTheta_geom_sum_teichmuller_eq_zero`,
  `TauCeti.Perfectoid.mul_map_teichmuller_sub_one_dvd_map_mu`,
  `TauCeti.Perfectoid.natCast_mul_map_teichmuller_sub_one_dvd_map_mu`: Fontaine's map kills the
  Teichmüller geometric sum, giving divisibility of `ι (mu p (χ (.ofAdd 1)))` in general and
  modulo `TauCeti.factorialDvdPowIdeal B`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`cf8d57980d503952316f62ee86a46790e7d60e8c`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicComparison/Crystalline/ComparisonMap.lean`
(`New.Variety.CrysPeriodAlgebra.p_mul_teichmuller_sub_one_dvd`).
-/

public section

namespace TauCeti.Perfectoid

section LocalHom

variable {A B S : Type*} [CommRing A] [IsDomain A] [CommRing B] [CommRing S]
  {f : A →+* S} {π : B →+* S} [IsLocalHom π] {ζ : A} {x : B} {m l : ℕ}

/-- If `π : B →+* S` is a local homomorphism sending `x` to `f ζ` for a primitive `l`-th root of
unity `ζ` in a domain `A` (`1 < l`), then `∑ i ∈ Finset.range m, x ^ i` is a unit in `B` for every
`m` coprime to `l`. -/
theorem isUnit_geom_sum_of_isPrimitiveRoot (hζ : IsPrimitiveRoot ζ l) (hl : 1 < l)
    (hm : m.Coprime l) (hx : π x = f ζ) : IsUnit (∑ i ∈ Finset.range m, x ^ i) := by
  have hmod : IsUnit (π (∑ i ∈ Finset.range m, x ^ i)) := by
    simpa [map_sum, map_pow, hx] using (hζ.geom_sum_isUnit hl hm).map f
  exact IsLocalHom.map_nonunit _ hmod

/-- Under the hypotheses of `isUnit_geom_sum_of_isPrimitiveRoot`, `x ^ m - 1` is associated to
`x - 1` in `B`. -/
theorem associated_pow_sub_one_of_isPrimitiveRoot (hζ : IsPrimitiveRoot ζ l) (hl : 1 < l)
    (hm : m.Coprime l) (hx : π x = f ζ) : Associated (x ^ m - 1) (x - 1) := by
  rw [← geom_sum_mul, mul_comm]
  exact (associated_mul_unit_right (x - 1) _ (isUnit_geom_sum_of_isPrimitiveRoot hζ hl hm hx)).symm

/-- If `π : B →+* S` is a local homomorphism sending `x` to `f ζ` for a primitive `l`-th root of
unity `ζ` in a domain `A` (`1 < l`), `m` is coprime to `l`, and `d ∣ ∑ i ∈ Finset.range l, x ^ i`,
then `d * (x ^ m - 1) ∣ x ^ l - 1`. -/
theorem mul_pow_sub_one_dvd_pow_sub_one_of_isPrimitiveRoot (hζ : IsPrimitiveRoot ζ l) (hl : 1 < l)
    (hm : m.Coprime l) (hx : π x = f ζ) {d : B} (hd : d ∣ ∑ i ∈ Finset.range l, x ^ i) :
    d * (x ^ m - 1) ∣ x ^ l - 1 := by
  simpa [geom_sum_mul] using mul_dvd_mul hd
    ((isUnit_geom_sum_of_isPrimitiveRoot hζ hl hm hx).mul_left_dvd.mpr (dvd_refl (x - 1)))

end LocalHom
section RationalPower

variable {A B S : Type*} [CommRing A] [IsDomain A] [CommRing B] [CommRing S]

/-- For `χ : Multiplicative ℚ≥0 →* B` and `a : ℚ≥0`, raising `χ (.ofAdd (a.den : ℚ≥0)⁻¹)` to the
`a.num`-th power gives `χ (.ofAdd a)`. -/
theorem pow_num_apply_inv_den (χ : Multiplicative ℚ≥0 →* B) (a : ℚ≥0) :
    χ (.ofAdd (a.den : ℚ≥0)⁻¹) ^ a.num = χ (.ofAdd a) := by
  rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, ← div_eq_mul_inv, NNRat.num_div_den]

/-- For `χ : Multiplicative ℚ≥0 →* B` and `a : ℚ≥0`, raising `χ (.ofAdd (a.den : ℚ≥0)⁻¹)` to the
`a.den`-th power gives `χ (.ofAdd 1)`. -/
theorem pow_den_apply_inv_den (χ : Multiplicative ℚ≥0 →* B) (a : ℚ≥0) :
    χ (.ofAdd (a.den : ℚ≥0)⁻¹) ^ a.den = χ (.ofAdd 1) := by
  rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr a.den_pos.ne')]

/-- If `1 < a.den` and a local homomorphism `π : B →+* S` sends `χ (.ofAdd (a.den : ℚ≥0)⁻¹)` to
`f ζ` for a primitive `a.den`-th root of unity `ζ` in `A`, then `χ (.ofAdd a) - 1` is associated
to `χ (.ofAdd (a.den : ℚ≥0)⁻¹) - 1`. -/
theorem associated_apply_sub_one_of_isPrimitiveRoot {f : A →+* S} {π : B →+* S} [IsLocalHom π]
    (χ : Multiplicative ℚ≥0 →* B) {a : ℚ≥0} (ha : 1 < a.den) {ζ : A}
    (hζ : IsPrimitiveRoot ζ a.den) (hx : π (χ (.ofAdd (a.den : ℚ≥0)⁻¹)) = f ζ) :
    Associated (χ (.ofAdd a) - 1) (χ (.ofAdd (a.den : ℚ≥0)⁻¹) - 1) := by
  rw [← pow_num_apply_inv_den χ a]
  exact associated_pow_sub_one_of_isPrimitiveRoot hζ ha a.coprime_num_den hx

/-- Under the hypotheses of `associated_apply_sub_one_of_isPrimitiveRoot`, if
`d ∣ ∑ i ∈ Finset.range a.den, χ (.ofAdd (a.den : ℚ≥0)⁻¹) ^ i`, then
`d * (χ (.ofAdd a) - 1) ∣ χ (.ofAdd 1) - 1`. -/
theorem mul_apply_sub_one_dvd_apply_one_sub_one {f : A →+* S} {π : B →+* S} [IsLocalHom π]
    (χ : Multiplicative ℚ≥0 →* B) {a : ℚ≥0} (ha : 1 < a.den) {ζ : A}
    (hζ : IsPrimitiveRoot ζ a.den) (hx : π (χ (.ofAdd (a.den : ℚ≥0)⁻¹)) = f ζ) {d : B}
    (hd : d ∣ ∑ i ∈ Finset.range a.den, χ (.ofAdd (a.den : ℚ≥0)⁻¹) ^ i) :
    d * (χ (.ofAdd a) - 1) ∣ χ (.ofAdd 1) - 1 := by
  rw [← pow_num_apply_inv_den χ a, ← pow_den_apply_inv_den χ a]
  exact mul_pow_sub_one_dvd_pow_sub_one_of_isPrimitiveRoot hζ ha a.coprime_num_den hx hd

end RationalPower

section Perfectoid

open Ideal _root_.WittVector

variable {p : ℕ} [hp : Fact p.Prime] {A B S : Type*} [CommRing A] [IsDomain A]
  [Fact ¬IsUnit (p : A)] [IsAdicComplete (span {(p : A)}) A] [CommRing B] [CommRing S]

/-- If the untilt of `χ (.ofAdd (a.den : ℚ≥0)⁻¹)` is a primitive `a.den`-th root of unity in `A`
(`1 < a.den`), then Fontaine's map kills the geometric sum of its Teichmüller lift. -/
theorem fontaineTheta_geom_sum_teichmuller_eq_zero (χ : Multiplicative ℚ≥0 →* PreTilt A p)
    {a : ℚ≥0} (ha : 1 < a.den)
    (hζ : IsPrimitiveRoot (χ (.ofAdd (a.den : ℚ≥0)⁻¹)).untilt a.den) :
    fontaineTheta A p
        (∑ i ∈ Finset.range a.den, teichmuller p (χ (.ofAdd (a.den : ℚ≥0)⁻¹)) ^ i) = 0 := by
  simpa [map_sum, map_pow, fontaineTheta_teichmuller] using hζ.geom_sum_eq_zero ha

/-- Given `ι : WittVector p (PreTilt A p) →+* B`, a local homomorphism `π : B →+* S`, and
`f : A →+* S` with `π ∘ ι = f ∘ θ`, if `ξ` divides every element of `ker θ` and `d ∣ ι ξ`, then
`d * (ι [χ(a)] - 1) ∣ ι (μ(χ(1)))` for `a : ℚ≥0` (`1 < a.den`) with primitive `a.den`-th untilt. -/
theorem mul_map_teichmuller_sub_one_dvd_map_mu (ι : WittVector p (PreTilt A p) →+* B)
    {π : B →+* S} [IsLocalHom π] {f : A →+* S}
    (hcompat : π.comp ι = f.comp (fontaineTheta A p))
    {ξ : WittVector p (PreTilt A p)} (hker : ∀ z, fontaineTheta A p z = 0 → ξ ∣ z) {d : B}
    (hd : d ∣ ι ξ) (χ : Multiplicative ℚ≥0 →* PreTilt A p) {a : ℚ≥0} (ha : 1 < a.den)
    (hζ : IsPrimitiveRoot (χ (.ofAdd (a.den : ℚ≥0)⁻¹)).untilt a.den) :
    d * (ι (teichmuller p (χ (.ofAdd a))) - 1) ∣ ι (mu p (χ (.ofAdd 1))) := by
  let ψ : Multiplicative ℚ≥0 →* B := ι.toMonoidHom.comp ((teichmuller p).comp χ)
  have hd_sum : d ∣ ∑ i ∈ Finset.range a.den, ψ (.ofAdd (a.den : ℚ≥0)⁻¹) ^ i := hd.trans <| by
    simpa [ψ, map_sum, map_pow] using
      map_dvd ι (hker _ (fontaineTheta_geom_sum_teichmuller_eq_zero χ ha hζ))
  have hx : π (ψ (.ofAdd (a.den : ℚ≥0)⁻¹)) = f (χ (.ofAdd (a.den : ℚ≥0)⁻¹)).untilt := by
    simpa [ψ, fontaineTheta_teichmuller] using
      RingHom.congr_fun hcompat (teichmuller p (χ (.ofAdd (a.den : ℚ≥0)⁻¹)))
  simpa [ψ, mu_eq, map_sub, map_one] using
    mul_apply_sub_one_dvd_apply_one_sub_one ψ ha hζ hx hd_sum

/-- Specialization of `mul_map_teichmuller_sub_one_dvd_map_mu` to a `p`-adically complete ring `B`
whose reduction modulo `TauCeti.factorialDvdPowIdeal B` factors through Fontaine's map: if
`ker θ = Ideal.span {ξ}` and `(p : B) ∣ ι ξ`, then `(p : B) * (ι [χ(a)] - 1) ∣ ι (μ(χ(1)))`. -/
theorem natCast_mul_map_teichmuller_sub_one_dvd_map_mu [IsAdicComplete (span {(p : B)}) B]
    (ι : WittVector p (PreTilt A p) →+* B) {f : A →+* B ⧸ TauCeti.factorialDvdPowIdeal B}
    (hcompat : (Ideal.Quotient.mk (TauCeti.factorialDvdPowIdeal B)).comp ι =
      f.comp (fontaineTheta A p))
    {ξ : WittVector p (PreTilt A p)} (hker : RingHom.ker (fontaineTheta A p) = Ideal.span {ξ})
    (hd : (p : B) ∣ ι ξ) (χ : Multiplicative ℚ≥0 →* PreTilt A p) {a : ℚ≥0} (ha : 1 < a.den)
    (hζ : IsPrimitiveRoot (χ (.ofAdd (a.den : ℚ≥0)⁻¹)).untilt a.den) :
    (p : B) * (ι (teichmuller p (χ (.ofAdd a))) - 1) ∣ ι (mu p (χ (.ofAdd 1))) := by
  have : IsLocalHom (Ideal.Quotient.mk (TauCeti.factorialDvdPowIdeal B)) :=
    TauCeti.isLocalHom_mk_factorialDvdPowIdeal hp.out.ne_zero
      (IsAdicComplete.le_jacobson (I := span {(p : B)}) (R := B) (Ideal.mem_span_singleton_self _))
  exact mul_map_teichmuller_sub_one_dvd_map_mu ι hcompat
    (fun _ hz ↦ Ideal.mem_span_singleton.mp (hker ▸ RingHom.mem_ker.mpr hz)) hd χ ha hζ

end Perfectoid
end TauCeti.Perfectoid
