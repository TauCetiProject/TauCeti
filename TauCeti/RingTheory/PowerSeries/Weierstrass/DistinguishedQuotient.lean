/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IsAdjoinRoot
public import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.RingTheory.Polynomial.Distinguished
import TauCeti.RingTheory.PowerSeries.Weierstrass.AevalRoot
import TauCeti.RingTheory.PowerSeries.Weierstrass.AlgHom.Basic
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

If an `A`-algebra `S` is given by adjoining a root `s` of a weakly Eisenstein polynomial `f` with
unit leading coefficient (`IsAdjoinRoot S f`), then `A⟦u⟧ ⧸ (f) ≃ A[u] ⧸ (f) ≃ S` by `u ↦ s`.
For Eisenstein polynomials over a complete discrete valuation ring `A`, this presents the totally
ramified extensions of `A` as quotients of `A⟦u⟧`.

## Main definitions

* `Polynomial.IsWeaklyEisensteinAt.algEquivQuotient`: the isomorphism
  `A[u] ⧸ (f) ≃ A⟦u⟧ ⧸ (f)` for a weakly Eisenstein polynomial `f` with unit leading coefficient.
* `Polynomial.IsWeaklyEisensteinAt.quotientSpanCoeAlgEquiv`: the isomorphism `A⟦u⟧ ⧸ (f) ≃ S`,
  `u ↦ s`, for an `A`-algebra `S` given by adjoining a root `s` of `f`.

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
  rw [← Ideal.span_singleton_mul_left_unit (hu.unit⁻¹.isUnit.map PowerSeries.C) (f : A⟦X⟧),
    ← coe_C, ← coe_mul]
  exact (hf.isDistinguishedAt_C_mul hu.val_inv_mul).isLeftRegular_algebraMap_quotient_span_coe ha

/-- **`A[u] ⧸ (f) ≃ A⟦u⟧ ⧸ (f)`** for a polynomial `f` weakly Eisenstein at an ideal `I` for which
`A` is complete, whose leading coefficient is a unit. For monic `f` this is Mathlib's
`Polynomial.IsDistinguishedAt.algEquivQuotient`. -/
noncomputable def algEquivQuotient (hf : f.IsWeaklyEisensteinAt I) (hu : IsUnit f.leadingCoeff) :
    (A[X] ⧸ Ideal.span {f}) ≃ₐ[A] A⟦X⟧ ⧸ Ideal.span {(f : A⟦X⟧)} :=
  (Ideal.quotientEquivAlgOfEq A (Ideal.span_singleton_mul_left_unit
    (hu.unit⁻¹.isUnit.map C) f).symm).trans <|
    (hf.isDistinguishedAt_C_mul hu.val_inv_mul).algEquivQuotient.trans <|
      Ideal.quotientEquivAlgOfEq A (by
        rw [coe_mul, coe_C, Ideal.span_singleton_mul_left_unit (hu.unit⁻¹.isUnit.map _)])

/-- The isomorphism `A[u] ⧸ (f) ≃ A⟦u⟧ ⧸ (f)` sends the class of a polynomial to the class of the
same polynomial, viewed as a power series. -/
@[simp]
theorem algEquivQuotient_mk (hf : f.IsWeaklyEisensteinAt I) (hu : IsUnit f.leadingCoeff)
    (r : A[X]) : hf.algEquivQuotient hu (Ideal.Quotient.mk _ r) =
      Ideal.Quotient.mk _ (r : A⟦X⟧) := by
  rw [algEquivQuotient, AlgEquiv.trans_apply, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
    IsDistinguishedAt.algEquivQuotient_mk, Ideal.quotientEquivAlgOfEq_mk]

/-- The inverse isomorphism `A⟦u⟧ ⧸ (f) ≃ A[u] ⧸ (f)` sends the class of a polynomial, viewed as a
power series, to its class. -/
@[simp]
theorem algEquivQuotient_symm_mk_coe (hf : f.IsWeaklyEisensteinAt I) (hu : IsUnit f.leadingCoeff)
    (r : A[X]) : (hf.algEquivQuotient hu).symm (Ideal.Quotient.mk _ (r : A⟦X⟧)) =
      Ideal.Quotient.mk _ r := by
  rw [AlgEquiv.symm_apply_eq, algEquivQuotient_mk]

section IsAdjoinRoot

variable {S : Type*} [CommRing S] [Algebra A S] (hf : f.IsWeaklyEisensteinAt I)
  (hu : IsUnit f.leadingCoeff) (h : IsAdjoinRoot S f)

/-- **`A⟦u⟧ ⧸ (f) ≃ S` by `u ↦ s`.** Let `f` be a polynomial weakly Eisenstein at an ideal `I` for
which `A` is complete, whose leading coefficient is a unit, and let the `A`-algebra `S` be given by
adjoining a root `s` of `f`. Then `A⟦u⟧ ⧸ (f)` is isomorphic to `S`, the class of `u` going to `s`.
If `f` is irreducible and `A` a GCD domain, then every faithful `A`-algebra generated by a root of
`f` is of this form, by `Irreducible.isAdjoinRoot`. -/
noncomputable def quotientSpanCoeAlgEquiv : (A⟦X⟧ ⧸ Ideal.span {(f : A⟦X⟧)}) ≃ₐ[A] S :=
  (hf.algEquivQuotient hu).symm.trans <|
    (quotientSpanAlgEquivAdjoinRoot f).trans h.adjoinRootAlgEquiv

/-- The isomorphism `A⟦u⟧ ⧸ (f) ≃ S` sends the class of a polynomial to its image in `S`, which is
its value at the root `h.root` by `IsAdjoinRoot.aeval_root_eq_map`. -/
@[simp]
theorem quotientSpanCoeAlgEquiv_mk_coe (r : A[X]) :
    hf.quotientSpanCoeAlgEquiv hu h (Ideal.Quotient.mk _ (r : A⟦X⟧)) = h.map r := by
  rw [quotientSpanCoeAlgEquiv, AlgEquiv.trans_apply, algEquivQuotient_symm_mk_coe,
    AlgEquiv.trans_apply, quotientSpanAlgEquivAdjoinRoot_mk, h.adjoinRootAlgEquiv_apply_mk]

/-- The isomorphism `A⟦u⟧ ⧸ (f) ≃ S` sends the class of `u` to the adjoined root. -/
@[simp]
theorem quotientSpanCoeAlgEquiv_mk_X :
    hf.quotientSpanCoeAlgEquiv hu h (Ideal.Quotient.mk _ PowerSeries.X) = h.root := by
  simpa using hf.quotientSpanCoeAlgEquiv_mk_coe hu h X

/-- The inverse isomorphism `S ≃ A⟦u⟧ ⧸ (f)` sends the adjoined root to the class of `u`. -/
@[simp]
theorem quotientSpanCoeAlgEquiv_symm_root :
    (hf.quotientSpanCoeAlgEquiv hu h).symm h.root = Ideal.Quotient.mk _ PowerSeries.X := by
  rw [AlgEquiv.symm_apply_eq, quotientSpanCoeAlgEquiv_mk_X]

/-- The isomorphism `A⟦u⟧ ⧸ (f) ≃ S` is evaluation of power series at the adjoined root: it is
induced by every `A`-algebra map `φ : A⟦u⟧ → S` that sends `u` to that root. -/
theorem quotientSpanCoeAlgEquiv_mk {φ : A⟦X⟧ →ₐ[A] S} (hφ : φ PowerSeries.X = h.root) (r : A⟦X⟧) :
    hf.quotientSpanCoeAlgEquiv hu h (Ideal.Quotient.mk _ r) = φ r := by
  have H := (hf.isDistinguishedAt_C_mul hu.val_inv_mul).algHom_ext (φ := φ)
    (ψ := ((hf.quotientSpanCoeAlgEquiv hu h : _ →ₐ[A] S)).comp
      (Ideal.Quotient.mkₐ A (Ideal.span {(f : A⟦X⟧)})))
    (by simp [PowerSeries.algHom_coe_eq_aeval, hφ]) (by simp [hφ])
  exact (DFunLike.congr_fun H r).symm

end IsAdjoinRoot

end Polynomial.IsWeaklyEisensteinAt
