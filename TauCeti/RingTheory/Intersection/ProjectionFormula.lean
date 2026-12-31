/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Length.Endomorphism
public import TauCeti.RingTheory.OrderOfVanishing.Basic
import Mathlib.Data.ENat.BigOperators
import TauCeti.RingTheory.QuasiFinite.Basic

/-!
# The local projection formula for finite maps of curves

Let `A` be a local Noetherian domain of dimension at most one and `B` a domain finite
over `A`, with injective structure map. For `a ≠ 0` in `A`, the pullback of the Cartier
equation `a` satisfies

`∑ m, [κ(m) : κ(A)] * ord_{Bₘ}(a) = rank_A B * ord_A(a)`.

The sum is over the maximal ideals of `B`. Only the finitely many containing the image
of `a` contribute. The residue degree is expressed as `length_A (B ⧸ m)`, which
`MaximalSpectrum.length_quotient_eq_length_residueField` rewrites as `[κ(Bₘ) : κ(A)]`, and
`rank_A B` is also the degree of the extension of fraction fields, by
`IsFractionRing.finrank_eq`. Neither ring needs to be normal and `B` need not be flat
over `A`: this includes finite birational maps onto singular curves.

This is the local multiplicity comparison used to compare the degree of a pulled-back
Cartier divisor with the degree of the original divisor. On the semilocal inverse image
of a point of the target curve, its left-hand side is the sum of the multiplicities at
the points above it, weighted by their residue degrees.

The proof computes the length of `B/aB` in two ways. The torsion-free algebra formula
`TauCeti.length_quotient_span_singleton_algebraMap_eq_finrank_mul_ord` computes it using the
generic rank;
`TauCeti.length_quotient_span_singleton_eq_finsum_ord` decomposes it into local orders.
The localizations may be chosen arbitrarily, so the result applies to scheme stalks
without requiring them to be the concrete `Localization.AtPrime` types.

## References

* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Section 7.3, degrees under finite
  morphisms of curves, and Section 9.2, the projection formula on arithmetic surfaces.
* W. Fulton, *Intersection Theory*, Appendix A.2–A.3, lengths of cokernels and their
  decomposition into local contributions.
-/

public section

noncomputable section

namespace TauCeti

variable {A B : Type*} [CommRing A] [IsNoetherianRing A]
  [Ring.KrullDimLE 1 A] [IsLocalRing A] [CommRing B] [IsDomain B]
  [Algebra A B] [Module.Finite A B] [FaithfulSMul A B]
  (S : MaximalSpectrum B → Type*) [∀ m, CommRing (S m)]
  [∀ m, Algebra B (S m)] [∀ m, IsLocalization.AtPrime (S m) m.asIdeal]

/-- The local projection formula for a nonzero Cartier equation under a finite injective
map of domains of dimension at most one. The multiplicity at each point above the closed point
is weighted by its residue degree, expressed as the length of `B ⧸ m` over `A`.
The natural-number right-hand side also asserts finiteness of the sum. -/
theorem finsum_ord_algebraMap_mul_length_quotient_eq_finrank_mul_ord {a : A} (ha : a ≠ 0) :
    (∑ᶠ m : MaximalSpectrum B,
      Ring.ord (S m) (algebraMap B (S m) (algebraMap A B a)) *
        Module.length A (B ⧸ m.asIdeal)) =
      ((Module.finrank A B * (Ring.ord A a).toNat : ℕ) : ℕ∞) := by
  have : IsDomain A := .of_faithfulSMul A B
  rw [Nat.cast_mul, ENat.natCast_toNat (Ring.ord_ne_top (mem_nonZeroDivisors_of_ne_zero ha))]
  have hab : algebraMap A B a ≠ 0 := (FaithfulSMul.algebraMap_eq_zero_iff A B).not.mpr ha
  have hlen := length_quotient_span_singleton_algebraMap_eq_finrank_mul_ord (B := B) ha
  rw [length_quotient_span_singleton_eq_finsum_ord hab] at hlen
  refine (finsum_congr fun m ↦ ?_).trans hlen
  rw [Ring.ord_algebraMap_isLocalization m.asIdeal.primeCompl (Localization.AtPrime m.asIdeal),
    m.length_residueField_localization_eq]

/-- The order of zero in a field is one. -/
private theorem ord_zero_of_isField {R : Type*} [CommRing R] (h : IsField R) :
    Ring.ord R 0 = 1 := by
  let := h.toField
  rw [Ring.ord_zero, Module.length_eq_one]

/-- The order of zero in a domain which is not a field is infinite. -/
private theorem ord_zero_of_not_isField {R : Type*} [CommRing R] [IsDomain R] (h : ¬IsField R) :
    Ring.ord R 0 = ⊤ := by
  by_contra h'
  rw [Ring.ord_zero, ← ne_eq, Module.length_ne_top_iff,
    isFiniteLength_iff_isNoetherian_isArtinian] at h'
  have : IsArtinianRing R := h'.2
  exact h (IsArtinianRing.isField_of_isDomain R)

/-- The local projection formula as an equality of natural numbers. For `a ≠ 0` all summands of the
extended-natural formula are finite, so conversion to natural numbers preserves the sum. The
formula also holds for `a = 0`, where infinite orders count as zero. -/
theorem finsum_toNat_ord_algebraMap_mul_length_quotient_eq_finrank_mul_ord (a : A) :
    (∑ᶠ m : MaximalSpectrum B,
      (Ring.ord (S m) (algebraMap B (S m) (algebraMap A B a))).toNat *
        (Module.length A (B ⧸ m.asIdeal)).toNat) =
      Module.finrank A B * (Ring.ord A a).toNat := by
  rcases eq_or_ne a 0 with rfl | ha
  · -- If `A` is a field then so is `B`, and both sides are its degree; otherwise the orders of zero
    -- are infinite and both sides are zero.
    rw [map_zero]
    simp only [map_zero]
    have : IsDomain A := .of_faithfulSMul A B
    by_cases hA : IsField A
    · have hB : IsField B := isField_of_isIntegral_of_isField' hA
      have hS (m : MaximalSpectrum B) : IsField (S m) :=
        (IsLocalization.atUnits B m.asIdeal.primeCompl (S := S m) fun x hx ↦
          isUnit_iff_exists_inv.mpr <| hB.mul_inv_cancel fun h ↦
            hx (h ▸ m.asIdeal.zero_mem)).symm.toMulEquiv.isField hB
      let := hA.toField
      let := hB.toField
      rw [finsum_eq_single _ ⟨⊥, Ideal.bot_isMaximal⟩ fun m hm ↦
          absurd (MaximalSpectrum.ext (Ideal.eq_bot_of_prime m.asIdeal)) hm,
        ord_zero_of_isField (hS _), ord_zero_of_isField hA,
        ((Submodule.quotEquivOfEqBot (⊥ : Ideal B) rfl).restrictScalars A).length_eq,
        Module.length_eq_finrank]
      simp
    · have hB : ¬IsField B := fun h ↦
        hA (isField_of_isIntegral_of_isField (FaithfulSMul.algebraMap_injective A B) h)
      have (m : MaximalSpectrum B) : IsDomain (S m) :=
        IsLocalization.isDomain_of_atPrime (S m) m.asIdeal
      have hS (m : MaximalSpectrum B) : ¬IsField (S m) :=
        IsLocalization.AtPrime.not_isField B
          (Ring.ne_bot_of_isMaximal_of_not_isField m.isMaximal hB) (S m)
      simp [ord_zero_of_not_isField hA, ord_zero_of_not_isField (hS _)]
  have : Finite (MaximalSpectrum B) := finite_maximalSpectrum_of_isIntegral_of_quasiFinite A
  have := Fintype.ofFinite (MaximalSpectrum B)
  have h := finsum_ord_algebraMap_mul_length_quotient_eq_finrank_mul_ord S ha
  rw [finsum_eq_sum_of_fintype] at h ⊢
  have hfin := ENat.sum_ne_top.mp (h ▸ ENat.natCast_ne_top _)
  simpa only [ENat.toNat_mul, ENat.toNat_natCast] using
    (ENat.toNat_sum hfin).symm.trans (congrArg ENat.toNat h)

end TauCeti
