/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Quotient
public import Mathlib.RingTheory.PowerSeries.Expand
public import TauCeti.NumberTheory.Padics.CyclotomicPowerSeries
public import TauCeti.RingTheory.DeltaRing.Basic
import TauCeti.RingTheory.PowerSeries.Dvd

/-!
# Frobenius lifts on power series rings

Let `σ` be a Frobenius lift on a commutative ring `A`, that is `σ a ≡ a ^ p` modulo `p`. Then the
ring endomorphism of `A⟦X⟧` that applies `σ` to the coefficients and substitutes `X ^ p` for `X`,

```text
∑ aₙ Xⁿ ↦ ∑ σ(aₙ) X ^ (p n),
```

is again a Frobenius lift (`TauCeti.DeltaRing.IsFrobeniusLift.powerSeries`). For `A = W(k)` with
`k` perfect of characteristic `p` and `σ` the Witt-vector Frobenius, this is the Frobenius of the
Breuil–Kisin ring `𝔖 = W(k)⟦u⟧`, with `φ(u) = u ^ p`.

Modulo `p` the claim is the identity `(∑ bₙ Xⁿ) ^ p = ∑ bₙ ^ p X ^ (p n)` in characteristic `p`
(Mathlib's `PowerSeries.map_frobenius_expand`).

This Frobenius lift is not surjective: `X` is not in its image
(`PowerSeries.X_notMem_range_map_comp_expand`), so the Breuil–Kisin prism is not perfect.

For a `ℤ_[p]`-algebra `O`, substituting `(1 + X) ^ p - 1` instead of `X ^ p` gives the cyclotomic
Frobenius `TauCeti.cyclotomicFrobenius p σ`, which is a Frobenius lift for the same reason
(`TauCeti.DeltaRing.IsFrobeniusLift.cyclotomicFrobenius`): modulo `p`, `(1 + X) ^ p - 1` is
`X ^ p`. Both results come from `TauCeti.DeltaRing.isFrobeniusLift_of_map_mk_eq_pow`: an
endomorphism of `A⟦X⟧` is a Frobenius lift once it reduces to the `p`-th power map in
`(A ⧸ p)⟦X⟧`.
-/

public section

open scoped PowerSeries

namespace TauCeti.DeltaRing

variable {p : ℕ} {A : Type*} [CommRing A]

/-- An endomorphism `φ` of `A⟦X⟧` is a Frobenius lift if it reduces to the `p`-th power map in
`(A ⧸ p)⟦X⟧`. -/
theorem isFrobeniusLift_of_map_mk_eq_pow {φ : A⟦X⟧ →+* A⟦X⟧}
    (h : ∀ f, PowerSeries.map (Ideal.Quotient.mk (Ideal.span {(p : A)})) (φ f) =
      PowerSeries.map (Ideal.Quotient.mk (Ideal.span {(p : A)})) f ^ p) :
    IsFrobeniusLift p φ :=
  (isFrobeniusLift_iff φ).mpr fun f ↦ by
    rw [← map_natCast PowerSeries.C, PowerSeries.C_dvd_iff_map_mk_eq_zero, map_sub, map_pow, h,
      sub_self]

variable [hp : Fact p.Prime]

/-- If `σ` is a Frobenius lift on `A`, then `∑ aₙ Xⁿ ↦ ∑ σ(aₙ) X ^ (p n)` is a Frobenius lift on
`A⟦X⟧`. -/
theorem IsFrobeniusLift.powerSeries {σ : A →+* A} (hσ : IsFrobeniusLift p σ) :
    IsFrobeniusLift p
      ((PowerSeries.map σ).comp (PowerSeries.expand p hp.out.ne_zero : A⟦X⟧ →ₐ[A] A⟦X⟧)) := by
  by_cases hu : IsUnit (p : A)
  · exact ⟨fun f ↦ (map_natCast (PowerSeries.C (R := A)) p ▸ hu.map PowerSeries.C).dvd⟩
  have := CharP.quotient A p hu
  set q := Ideal.Quotient.mk (Ideal.span {(p : A)})
  have hq : q.comp σ = (_root_.frobenius _ p).comp q :=
    RingHom.ext fun a ↦ by simpa [q, frobenius_def] using hσ.mk_eq a
  -- Modulo `p`, `φ f` is `(f mod p) ^ p` by Mathlib's `PowerSeries.map_frobenius_expand`.
  have hp₀ : p ≠ 0 := hp.out.ne_zero
  refine isFrobeniusLift_of_map_mk_eq_pow fun f ↦ ?_
  calc
    PowerSeries.map q ((PowerSeries.map σ).comp (PowerSeries.expand p hp₀ : A⟦X⟧ →ₐ[A] A⟦X⟧) f) =
        PowerSeries.map (_root_.frobenius _ p)
          (PowerSeries.map q (PowerSeries.expand p hp₀ f)) := by
      rw [← RingHom.comp_apply (PowerSeries.map (_root_.frobenius _ p)), ← PowerSeries.map_comp,
        ← hq, PowerSeries.map_comp]
      simp
    _ = PowerSeries.map q f ^ p := by
      rw [PowerSeries.map_expand, PowerSeries.map_frobenius_expand]

/-- If `σ` is a Frobenius lift on a `ℤ_[p]`-algebra `O`, then the cyclotomic Frobenius
`f ↦ f^σ((1 + X) ^ p - 1)` is a Frobenius lift on `O⟦X⟧`. -/
theorem IsFrobeniusLift.cyclotomicFrobenius {O : Type*} [CommRing O] [Algebra ℤ_[p] O]
    {σ : O →ₐ[ℤ_[p]] O} (hσ : IsFrobeniusLift p (σ : O →+* O)) :
    IsFrobeniusLift p (TauCeti.cyclotomicFrobenius p σ) := by
  by_cases hu : IsUnit (p : O)
  · exact ⟨fun f ↦ (map_natCast (PowerSeries.C (R := O)) p ▸ hu.map PowerSeries.C).dvd⟩
  have := CharP.quotient O p hu
  exact isFrobeniusLift_of_map_mk_eq_pow
    (map_cyclotomicFrobenius σ _ fun a ↦ by simpa [frobenius_def] using hσ.mk_eq a)

end TauCeti.DeltaRing
