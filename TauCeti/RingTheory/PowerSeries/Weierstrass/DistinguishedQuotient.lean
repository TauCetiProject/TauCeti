/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import TauCeti.RingTheory.Polynomial.Distinguished
import TauCeti.RingTheory.PowerSeries.Weierstrass.Charpoly

/-!
# The quotient by a distinguished polynomial

Let `A` be a ring complete for an ideal `I` and `g ∈ A[u]` a polynomial distinguished at `I`.
By Weierstrass division, `A⟦u⟧ ⧸ (g) ≃ A[u] ⧸ (g)` is a free `A`-module
(`PowerSeries.IsWeierstrassFactorizationAt.free_quotient`). Hence every nonzerodivisor of `A`
stays a nonzerodivisor on `A⟦u⟧ ⧸ (g)`. The same holds for a weakly Eisenstein polynomial at `I`
whose leading coefficient is a unit, since scaling it by the inverse of that unit makes it
distinguished without changing the ideal it generates. This is the transversality of prisms whose
ring is a power series ring, such as the Breuil–Kisin prism `(W(k)⟦u⟧, (E))` and the `q`-de Rham
prism `(ℤ_p⟦q - 1⟧, ([p]_q))` (Bhatt and Scholze, Example 2.20 and Example 3.3).

The map `A[u] ⧸ (g) → A⟦u⟧ ⧸ (g)` is injective as soon as `A` is Hausdorff for `I`: a distinguished
polynomial divides a polynomial as a power series only if it does so as a polynomial.

## Main results

* `Polynomial.IsDistinguishedAt.coe_dvd_coe_iff`: a distinguished polynomial over a ring Hausdorff
  for the ideal divides a polynomial as a power series if and only if it does so as a polynomial.
* `Polynomial.IsDistinguishedAt.isLeftRegular_algebraMap_quotient_span_coe`: nonzerodivisors of
  `A` stay nonzerodivisors on `A⟦u⟧ ⧸ (g)` for a distinguished polynomial `g`.
* `Polynomial.IsWeaklyEisensteinAt.isLeftRegular_algebraMap_quotient_span_coe`: the same for a
  weakly Eisenstein polynomial whose leading coefficient is a unit.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Example 2.20 and Example 3.3.
-/

public section

open scoped PowerSeries

namespace Polynomial.IsDistinguishedAt

variable {A : Type*} [CommRing A] {I : Ideal A} {g : Polynomial A}

/-- A polynomial distinguished at `I`, over a ring that is Hausdorff for `I`, divides a polynomial
as a power series if and only if it divides it as a polynomial: by the uniqueness of Weierstrass
division, the remainder of the division of polynomials vanishes. -/
theorem coe_dvd_coe_iff (H : g.IsDistinguishedAt I) [IsHausdorff I A] {f : Polynomial A} :
    (g : A⟦X⟧) ∣ f ↔ g ∣ f := by
  refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun ⟨q, hq⟩ ↦ ⟨q, by rw [hq, coe_mul]⟩⟩
  rcases eq_or_ne I ⊤ with rfl | hI
  · have := ‹IsHausdorff ⊤ A›.subsingleton
    exact ⟨0, Subsingleton.elim _ _⟩
  have := Ideal.Quotient.nontrivial_iff.mpr hI
  have := (Ideal.Quotient.mk I).domain_nontrivial
  rw [← modByMonic_eq_zero_iff_dvd H.monic]
  refine (H.isWeierstrassDivisorAt'.eq_zero_of_mul_eq (q := q - (f /ₘ g : Polynomial A)) ?_ ?_).2
  · rw [H.map_coe_eq_X_pow, PowerSeries.order_X_pow, ENat.toNat_natCast,
      ← degree_eq_natDegree H.monic.ne_zero]
    exact degree_modByMonic_lt f H.monic
  · rw [mul_sub, ← hq, ← coe_mul, ← coe_sub, modByMonic_eq_sub_mul_div]

/-- **Nonzerodivisors of `A` stay nonzerodivisors on `A⟦u⟧ ⧸ (g)`** for a polynomial `g`
distinguished at an ideal `I` for which `A` is complete: by Weierstrass division the quotient is
`A[u] ⧸ (g)`, a free `A`-module. -/
theorem isLeftRegular_algebraMap_quotient_span_coe [IsAdicComplete I A]
    (hg : g.IsDistinguishedAt I) {a : A} (ha : IsRegular a) :
    IsLeftRegular (algebraMap A (A⟦X⟧ ⧸ Ideal.span {(g : A⟦X⟧)}) a) := by
  have := hg.isWeierstrassFactorizationAt.free_quotient
  exact (isSMulRegular_algebraMap_iff (A⟦X⟧ ⧸ Ideal.span {(g : A⟦X⟧)})).mpr
    (Module.IsTorsionFree.isSMulRegular ha)

end Polynomial.IsDistinguishedAt

namespace Polynomial.IsWeaklyEisensteinAt

variable {A : Type*} [CommRing A] {I : Ideal A} [IsAdicComplete I A] {f : Polynomial A}

/-- **Nonzerodivisors of `A` stay nonzerodivisors on `A⟦u⟧ ⧸ (f)`** for a polynomial `f` weakly
Eisenstein at an ideal `I` for which `A` is complete, whose leading coefficient is a unit: scaled
by the inverse of that unit, `f` is distinguished at `I` and generates the same ideal. -/
theorem isLeftRegular_algebraMap_quotient_span_coe (hf : f.IsWeaklyEisensteinAt I)
    (hu : IsUnit f.leadingCoeff) {a : A} (ha : IsRegular a) :
    IsLeftRegular (algebraMap A (A⟦X⟧ ⧸ Ideal.span {(f : A⟦X⟧)}) a) := by
  obtain ⟨u, hu⟩ := hu
  have hF := hf.isDistinguishedAt_C_mul (u := ↑u⁻¹) (by simp [← hu])
  have hspan : Ideal.span {((C (↑u⁻¹ : A) * f : Polynomial A) : A⟦X⟧)} =
      Ideal.span {(f : A⟦X⟧)} := by
    rw [coe_mul, coe_C, Ideal.span_singleton_mul_left_unit]
    exact (Units.isUnit _).map PowerSeries.C
  rw [← hspan]
  exact hF.isLeftRegular_algebraMap_quotient_span_coe ha

end Polynomial.IsWeaklyEisensteinAt
