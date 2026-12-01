/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.Exactness
public import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Adic completion of the units of an integrally closed subring

Let `R` be integrally closed in a commutative ring `A`, for instance the ring of integers `𝓞 F`
of a number field `F` inside `F`. Regard the unit groups as abelian groups, `Additive Rˣ` and
`Additive Aˣ`, and complete them at an ideal `I` of `ℤ`; for `I = (p)` this is the `p`-adic
completion `lim Aˣ / (Aˣ)^(p^m)` of the multiplicative group. The completion of `Rˣ` injects
into that of `Aˣ` (`IsIntegrallyClosedIn.adicCompletion_map_units_injective`).

The reason is that `Rˣ` is saturated in `Aˣ`: an element of `Aˣ` with a nonzero power in `Rˣ` is
integral over `R`, so it lies in `R`, and it is a unit of `R` because a power of it is
(`IsIntegrallyClosedIn.exists_algebraMap_eq_of_pow_eq_algebraMap`). Integral closedness is needed:
`ℤˣ = {±1}` has `2`-adic completion `ℤ/2`, while `-1` is a `2^m`-th power in `ℂˣ` for every `m`,
so the map from the completion of `ℤˣ` to that of `ℂˣ` is zero. Hence
`Rˣ ∩ (Aˣ)^(p^m) = (Rˣ)^(p^m)` for every `m`, and
`AdicCompletion.map_injective_of_smul_mem_range` applies. No finite generation is needed;
`Fˣ` is not finitely generated, so Mathlib's `AdicCompletion.map_injective` for finite modules
over a Noetherian ring does not apply. When `Rˣ` is finitely generated, as for `𝓞 F` by
Dirichlet's unit theorem, its `p`-adic completion is `ℤ_[p] ⊗ Rˣ`
(`PadicInt.tensorAdicCompletionEquiv`).

## Main results

* `IsIntegrallyClosedIn.adicCompletion_map_units_injective`: completion at any ideal of `ℤ`
  carries the inclusion `Rˣ → Aˣ` to an injective map.

## References

* K. Rubin, *Euler Systems* (1999 draft), Chapter I, §6.2, Definition 6.2 (the completion of
  the global units).
-/

public section

namespace IsIntegrallyClosedIn

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [IsIntegrallyClosedIn R A]

/-- **The completion of the units of an integrally closed subring injects.** If `R` is integrally
closed in `A`, then for every ideal `I` of `ℤ` the inclusion `Rˣ → Aˣ`, regarded as a map of
abelian groups, stays injective after `I`-adic completion. For the ring of integers of a number
field `F` and `I = (p)`, this embeds the `p`-adic completion of the global units in that of
`Fˣ`. -/
theorem adicCompletion_map_units_injective (I : Ideal ℤ) :
    Function.Injective (AdicCompletion.map I
      (MonoidHom.toAdditive (Units.map (algebraMap R A : R →* A))).toIntLinearMap) := by
  refine AdicCompletion.map_injective_of_smul_mem_range I
    (fun x y h ↦ Units.ext (IsIntegralClosure.algebraMap_injective R R A congr(($h).toMul.val)))
    fun a ha y ⟨x, hx⟩ ↦ ?_
  -- `a • y = x` reads `y ^ a = x` in `Aˣ`; rewrite it with a natural exponent `n ≠ 0`.
  obtain ⟨n, hn, w, hw⟩ : ∃ n : ℕ, n ≠ 0 ∧ ∃ w : Rˣ,
      ((Additive.toMul y : Aˣ) : A) ^ n = algebraMap R A (w : R) := by
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg a
    · exact ⟨n, by rintro rfl; exact ha rfl, x.toMul,
        by simpa using congr(((Additive.toMul $hx : Aˣ) : A)).symm⟩
    · exact ⟨n, by rintro rfl; exact ha rfl, x.toMul⁻¹,
        by simpa using congr((((Additive.toMul $hx)⁻¹ : Aˣ) : A)).symm⟩
  obtain ⟨v, hv⟩ := exists_algebraMap_eq_of_pow_eq_algebraMap hn hw
  exact ⟨Additive.ofMul v, Additive.toMul.injective (Units.ext (by simpa using hv))⟩

end IsIntegrallyClosedIn
