/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.Exactness
public import TauCeti.RingTheory.DedekindDomain.SInteger.Power

/-!
# Adic completion of the `S`-units

Let `R` be a Dedekind domain with fraction field `K` and `S` any set of height-one primes of `R`.
Regard the `S`-units `Set.unit S K` and `Kˣ` as abelian groups and complete them at an ideal `I`
of `ℤ`; for `I = (p)` this is the `p`-adic completion `lim Kˣ / (Kˣ)^(p^m)` of the
multiplicative group. The completion of the `S`-units injects into that of `Kˣ`
(`Set.adicCompletion_map_unit_injective`).

The reason is that an element of `Kˣ` with a nonzero power in the `S`-units has valuation zero
outside `S`, so it is itself an `S`-unit (`Set.zpow_mem_unit_iff`). Hence the `S`-units meet
`(Kˣ)^(p^m)` in their own `p^m`-th powers, and `AdicCompletion.map_injective_of_smul_mem_range`
applies. Neither `S` nor `Kˣ` need be finite or finitely generated. When `S` is finite and `Rˣ`
is finitely generated, as for the ring of integers of a number field, the `S`-units are a finitely
generated `ℤ`-module (`AddMonoid.FG.to_moduleFinite_int`), so their `p`-adic completion is
`ℤ_[p] ⊗ Set.unit S K` (`PadicInt.tensorAdicCompletionEquiv`).

## Main results

* `Set.adicCompletion_map_unit_injective`: completion at any ideal of `ℤ` carries the inclusion
  of the `S`-units into `Kˣ` to an injective map.

## References

* K. Rubin, *Euler Systems* (1999 draft), Chapter I, §6.2, Definition 6.2 (the completion of the
  `S`-units).
-/

public section

open IsDedekindDomain

namespace Set

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  (S : Set (HeightOneSpectrum R)) (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

/-- **The completion of the `S`-units injects into the completion of `Kˣ`.** For every ideal `I`
of `ℤ`, the inclusion of the `S`-units into `Kˣ`, regarded as a map of abelian groups, stays
injective after `I`-adic completion. For `I = (p)`, this embeds the `p`-adic completion of the
`S`-units in that of `Kˣ`. -/
theorem adicCompletion_map_unit_injective (I : Ideal ℤ) :
    Function.Injective (AdicCompletion.map I
      (MonoidHom.toAdditive (S.unit K).subtype).toIntLinearMap) :=
  AdicCompletion.map_injective_of_smul_mem_range I
    (fun _ _ h ↦ Additive.toMul.injective (Subtype.ext (by simpa using congr(($h).toMul))))
    fun a ha y ⟨x, hx⟩ ↦ by
      have hy : Additive.toMul y ^ a = x.toMul := by
        rw [← toMul_zsmul, ← hx]
        simp
      exact ⟨Additive.ofMul ⟨y.toMul, (zpow_mem_unit_iff S K ha).mp (hy ▸ x.toMul.property)⟩,
        by simp⟩

end Set
