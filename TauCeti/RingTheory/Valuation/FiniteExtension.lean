/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.Extension
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.Valuation.Algebraic
import Mathlib.RingTheory.Valuation.LocalSubring
import TauCeti.RingTheory.Valuation.AlgebraicExtension
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Field extensions with an integral or finite extension of valuation subrings

Let `w` be a valuation on a field `L` extending a valuation `v` on a subfield `K`. If the valuation
subring of `w` is integral over that of `v`, it is the integral closure of the latter in `L`. So it
depends only on `v`, and `w` is invariant under every `K`-automorphism of `L`. Every valuation on an
extension of `L` that extends `v` therefore extends `w`. If the extension of valuation subrings is
finite, then so is `L / K`; the proof passes to the fraction fields using integrality and
localization.

## Main results

* `Valuation.comap_algEquiv_eq_of_isEquiv`: an automorphism of an algebraic extension that preserves
  a valuation up to equivalence preserves it.
* `Valuation.HasExtension.comap_algEquiv_eq`: `w ∘ σ = w` for `σ ∈ Gal(L/K)` if the extension of
  valuation subrings is integral.
* `Valuation.HasExtension.of_isIntegral_valuationSubring`: a valuation on an extension of `L`
  that extends `v` extends `w`, if the extension of valuation subrings is integral.
* `Valuation.moduleFinite_of_moduleFinite_valuationSubring`: `L / K` is finite if the extension of
  valuation subrings is.
-/

public section

open scoped nonZeroDivisors

namespace Valuation

/-- If an automorphism `σ` of an algebraic extension `L / K` preserves a valuation `w` of `L` up to
equivalence, then `w ∘ σ = w`. -/
theorem comap_algEquiv_eq_of_isEquiv {K L Δ : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] [LinearOrderedCommGroupWithZero Δ] {w : Valuation L Δ}
    {σ : L ≃ₐ[K] L} (hσ : (w.comap (σ : L →+* L)).IsEquiv w) : w.comap (σ : L →+* L) = w := by
  -- Some positive power of `w x` is the value of an element of `K`, which `σ` fixes.
  ext x
  obtain ⟨n, r, hn, -, hr⟩ := w.exists_map_pow_eq_map_algebraMap_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic (R := K) x)
  have hx : w (σ (x ^ n)) = w (σ (algebraMap K L r)) := hσ.eq_iff.2 (by rw [map_pow, hr])
  rw [σ.commutes, ← hr, map_pow, map_pow] at hx
  exact (pow_left_inj₀ zero_le zero_le hn.ne').1 hx

namespace HasExtension

variable {K Γ L Δ : Type*} [Field K] [Field L] [LinearOrderedCommGroupWithZero Γ]
  [LinearOrderedCommGroupWithZero Δ] [Algebra K L] (v : Valuation K Γ) (w : Valuation L Δ)
  [v.HasExtension w] [Algebra.IsIntegral v.valuationSubring w.valuationSubring]

include v in
/-- **Automorphisms preserve the valuation.** If the valuation subring of an extension `w` of `v` to
`L` is integral over that of `v`, every `K`-automorphism `σ` of `L` satisfies `w ∘ σ = w`. -/
theorem comap_algEquiv_eq (σ : L ≃ₐ[K] L) : w.comap (σ : L →+* L) = w := by
  have : IsIntegralClosure w.valuationSubring v.valuationSubring L :=
    IsIntegralClosure.of_isIntegrallyClosed _ _ _
  have : Algebra.IsAlgebraic K L :=
    isAlgebraic_of_isFractionRing v.valuationSubring w.valuationSubring K L
  have hw (x : L) : w x ≤ 1 ↔ IsIntegral v.valuationSubring x := by
    rw [IsIntegralClosure.isIntegral_iff (A := w.valuationSubring)]
    exact ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.property⟩
  refine comap_algEquiv_eq_of_isEquiv (isEquiv_iff_val_le_one.2 fun {x} ↦ ?_)
  rw [comap_apply, hw, hw]
  exact isIntegral_algEquiv (σ.restrictScalars v.valuationSubring)

/-- **Extending an integral extension.** Let `w` be an extension of `v` to `L` whose valuation
subring is integral over that of `v`. A valuation `u` on an extension `M` of `L` that extends `v`
also extends `w`. -/
theorem of_isIntegral_valuationSubring {M Θ : Type*} [Field M] [LinearOrderedCommGroupWithZero Θ]
    [Algebra L M] [Algebra K M] [IsScalarTower K L M] (u : Valuation M Θ) [v.HasExtension u] :
    w.HasExtension u := by
  have : Algebra.IsAlgebraic K L :=
    isAlgebraic_of_isFractionRing v.valuationSubring w.valuationSubring K L
  -- The valuation subring of `w` is contained in that of `u`, and both restrict to that of `v`.
  have hu : (u.comap (algebraMap L M)).valuationSubring.comap (algebraMap K L) =
      v.valuationSubring := by
    rw [valuationSubring_comap, ValuationSubring.comap_comap_algebraMap,
      comap_valuationSubring_eq v u]
  have hle : w.valuationSubring ≤ (u.comap (algebraMap L M)).valuationSubring := fun x hx ↦
    (ValuationSubring.isIntegral_iff_forall_comap_le _).1
      ((Algebra.IsIntegral.isIntegral (R := v.valuationSubring)
        (⟨x, hx⟩ : w.valuationSubring)).algebraMap (B := L)) _ hu.ge
  exact ⟨(isEquiv_iff_valuationSubring _ _).2 (ValuationSubring.eq_of_le_of_comap_eq (K := K) hle
    ((comap_valuationSubring_eq v w).trans hu.symm))⟩

end HasExtension

variable {K Γ L Δ : Type*} [Field K] [Field L] [LinearOrderedCommGroupWithZero Γ]
  [LinearOrderedCommGroupWithZero Δ] [Algebra K L] (v : Valuation K Γ) (w : Valuation L Δ)
  [v.HasExtension w] [Module.Finite v.valuationSubring w.valuationSubring]

include v w in
/-- A finite extension of compatible valuation subrings gives a finite extension of their
fraction fields. -/
theorem moduleFinite_of_moduleFinite_valuationSubring : Module.Finite K L := by
  have : Algebra.IsAlgebraic K L :=
    isAlgebraic_of_isFractionRing v.valuationSubring w.valuationSubring K L
  have : IsIntegralClosure w.valuationSubring v.valuationSubring L :=
    IsIntegralClosure.of_isIntegrallyClosed _ _ _
  have : IsLocalization (Algebra.algebraMapSubmonoid w.valuationSubring v.valuationSubring⁰) L :=
    IsIntegralClosure.isLocalization v.valuationSubring K L w.valuationSubring
  exact Module.Finite.of_isLocalization v.valuationSubring w.valuationSubring v.valuationSubring⁰

end Valuation
