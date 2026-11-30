/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation

/-!
# Evaluating power series at a root of a distinguished polynomial

Let `A` be a commutative ring, complete for an ideal `I`, and `g ∈ A[X]` a polynomial
distinguished at `I`. Weierstrass division identifies `A⟦X⟧ ⧸ (g)` with `A[X] ⧸ (g)`
(`Polynomial.IsDistinguishedAt.algEquivQuotient`). Consequently a root `s` of `g` in any
commutative `A`-algebra `B` determines an `A`-algebra homomorphism
`Polynomial.IsDistinguishedAt.aevalRoot : A⟦X⟧ →ₐ[A] B` sending `X` to `s`: a power series is
evaluated through its Weierstrass remainder modulo `g`. No topology on `B` is involved.

This is how power series over the integers `O` of a local field are evaluated at the torsion
points of a Lubin–Tate formal group: such a point is a root of an iterate of a Lubin–Tate
polynomial, which is distinguished at the maximal ideal of `O`.

## Main definitions

* `Polynomial.IsDistinguishedAt.aevalRoot`: evaluation of power series at a root of `g`.

## Main results

* `Polynomial.IsDistinguishedAt.aevalRoot_coe`: on polynomials it is `Polynomial.aeval s`.
* `Polynomial.IsDistinguishedAt.eq_aevalRoot`: it is the only `A`-algebra homomorphism
  `A⟦X⟧ →ₐ[A] B` sending `X` to a root of `g`.
* `Polynomial.IsDistinguishedAt.aevalRoot_subst`: evaluating `φ(ψ)` at `s` is evaluating `φ` at
  the value of `ψ` at `s`, when that value is again a root of `g`.
* `Polynomial.IsDistinguishedAt.exists_aevalRoot_eq_aeval`: every value is a polynomial in `s`.
-/

public section

noncomputable section

open PowerSeries

namespace Polynomial.IsDistinguishedAt

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] {g : A[X]} {I : Ideal A}
  (H : g.IsDistinguishedAt I) [IsAdicComplete I A] {s : B} (hs : aeval s g = 0)

/-- Polynomial evaluation at a root of `g`, on `A[X] ⧸ (g)`. -/
private def liftRoot : A[X] ⧸ Ideal.span {g} →ₐ[A] B :=
  Ideal.Quotient.liftₐ (Ideal.span {g}) (aeval s) fun p hp ↦ by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hp
    simp [hs]

private theorem liftRoot_mk (p : A[X]) : liftRoot hs (Ideal.Quotient.mk _ p) = aeval s p :=
  (rfl)

omit [IsAdicComplete I A] in
private theorem algEquivQuotient_mk [IsAdicComplete I A] (p : A[X]) :
    H.algEquivQuotient (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (p : A⟦X⟧) := by
  rw [IsDistinguishedAt.algEquivQuotient_apply]
  rfl

/-- Evaluation of power series at a root `s` of a distinguished polynomial `g`, through the
identification of `A⟦X⟧ ⧸ (g)` with `A[X] ⧸ (g)` given by Weierstrass division. -/
def aevalRoot : A⟦X⟧ →ₐ[A] B :=
  ((liftRoot hs).comp H.algEquivQuotient.symm.toAlgHom).comp (Ideal.Quotient.mkₐ A _)

private theorem aevalRoot_apply (φ : A⟦X⟧) :
    H.aevalRoot hs φ = liftRoot hs (H.algEquivQuotient.symm (Ideal.Quotient.mk _ φ)) := (rfl)

/-- On a polynomial, evaluation at a root of `g` is the polynomial evaluation. -/
@[simp]
theorem aevalRoot_coe (p : A[X]) : H.aevalRoot hs (p : A⟦X⟧) = aeval s p := by
  have h : H.algEquivQuotient.symm (Ideal.Quotient.mk _ (p : A⟦X⟧)) = Ideal.Quotient.mk _ p := by
    rw [AlgEquiv.symm_apply_eq, algEquivQuotient_mk]
  rw [aevalRoot_apply, h, liftRoot_mk]

@[simp]
theorem aevalRoot_X : H.aevalRoot hs PowerSeries.X = s := by
  simpa using H.aevalRoot_coe hs Polynomial.X

/-- Evaluation at a root of `g` kills every multiple of `g`. -/
theorem aevalRoot_eq_zero_of_mem {φ : A⟦X⟧} (hφ : φ ∈ Ideal.span {(g : A⟦X⟧)}) :
    H.aevalRoot hs φ = 0 := by
  rw [aevalRoot_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hφ, map_zero, map_zero]

/-- A power series without constant term evaluates to a multiple of `s`. -/
theorem dvd_aevalRoot {φ : A⟦X⟧} (hφ : PowerSeries.constantCoeff φ = 0) : s ∣ H.aevalRoot hs φ := by
  obtain ⟨ψ, rfl⟩ := PowerSeries.X_dvd_iff.mpr hφ
  rw [map_mul, aevalRoot_X]
  exact dvd_mul_right s _

/-- At the root `0`, a power series without constant term evaluates to `0`. -/
theorem aevalRoot_eq_zero (h0 : s = 0) {φ : A⟦X⟧} (hφ : PowerSeries.constantCoeff φ = 0) :
    H.aevalRoot hs φ = 0 := by
  subst h0
  exact zero_dvd_iff.mp (H.dvd_aevalRoot hs hφ)

/-- Every value of the evaluation at `s` is a polynomial in `s`. -/
theorem exists_aevalRoot_eq_aeval (φ : A⟦X⟧) : ∃ p : A[X], H.aevalRoot hs φ = aeval s p := by
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (H.algEquivQuotient.symm (Ideal.Quotient.mk _ φ))
  exact ⟨p, by rw [aevalRoot_apply, ← hp, liftRoot_mk]⟩

/-- An `A`-algebra homomorphism `A⟦X⟧ →ₐ[A] B` sending `X` to a root of `g` is the evaluation at
that root. -/
theorem eq_aevalRoot {φ : A⟦X⟧ →ₐ[A] B} (hφX : φ PowerSeries.X = s) : φ = H.aevalRoot hs := by
  subst hφX
  have hcoe (p : A[X]) : φ p = aeval (φ PowerSeries.X) p :=
    DFunLike.congr_fun (Polynomial.algHom_ext (f := φ.comp (coeToPowerSeries.algHom A))
      (g := aeval (φ PowerSeries.X)) (by simp)) p
  ext1 ψ
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (H.algEquivQuotient.symm (Ideal.Quotient.mk _ ψ))
  have hψ : Ideal.Quotient.mk _ ψ = Ideal.Quotient.mk (Ideal.span {(g : A⟦X⟧)}) (p : A⟦X⟧) := by
    rw [← H.algEquivQuotient_mk, hp, AlgEquiv.apply_symm_apply]
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hψ)
  rw [sub_eq_iff_eq_add'.mp hc, map_add, map_add, map_mul, map_mul, hcoe, hcoe, hs,
    H.aevalRoot_coe, H.aevalRoot_coe, hs, zero_mul, zero_mul]

/-- Polynomial evaluation at a value of `aevalRoot` is the value of the substituted series. -/
theorem aeval_aevalRoot (p : A[X]) {ψ : A⟦X⟧} (hψ : HasSubst ψ) :
    aeval (H.aevalRoot hs ψ) p = H.aevalRoot hs ((p : A⟦X⟧).subst ψ) := by
  rw [subst_coe hψ, Polynomial.aeval_algHom_apply]

/-- Evaluating `φ(ψ)` at `s` is evaluating `φ` at the value `ψ(s)`, provided it is again a root
of `g`. -/
theorem aevalRoot_subst {ψ : A⟦X⟧} (hψ : HasSubst ψ) (hs' : aeval (H.aevalRoot hs ψ) g = 0)
    (φ : A⟦X⟧) : H.aevalRoot hs (φ.subst ψ) = H.aevalRoot hs' φ := by
  have h := H.eq_aevalRoot hs' (φ := (H.aevalRoot hs).comp (substAlgHom hψ))
    (by rw [AlgHom.comp_apply, substAlgHom_X])
  simpa [coe_substAlgHom] using DFunLike.congr_fun h φ

end Polynomial.IsDistinguishedAt
