/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Valuation.ValuationRing

import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.RingTheory.Perfect.Basic

/-!
# Valuation rings via saturation of subalgebras with total divisibility

Given a subalgebra `B` of an integral domain `A`, its saturation
`B.saturation (B.toSubmonoid ⊓ nonZeroDivisors A) inf_le_left` consists of all `y : A` with
`v * y ∈ B` for some nonzero `v ∈ B`. We prove that divisibility in `A` reflects into this
saturation, that the saturation is a `ValuationRing` when divisibility in `A` is total on `B`,
and that in a perfect ambient ring `A` the saturation preserves `PerfectRing` when every element
of `B` has a `p`-th root in `B`. Combining these with primality of the kernel of a homomorphism
into a nontrivial reduced ring with total image divisibility shows that `k.comp ψ : A →ₐ[S] B`
factors through a perfect valuation domain `V`.

## Main results

* `TauCeti.ValuationRing.isPrime_ker_of_dvd_total`: the kernel of a homomorphism into a nontrivial
  reduced ring whose image has total divisibility is prime.
* `TauCeti.ValuationRing.dvd_of_coe_dvd_saturation`: divisibility in a domain `A` descends to the
  saturation of `B` by its nonzerodivisors in `A`.
* `TauCeti.ValuationRing.valuationRing_saturation`,
  `TauCeti.ValuationRing.valuationRing_saturation_range`: total divisibility on `B` (or `f.range`)
  makes its saturation by nonzerodivisors in `A` a valuation ring.
* `TauCeti.ValuationRing.perfectRing_saturation`,
  `TauCeti.ValuationRing.perfectRing_saturation_range`: saturation by nonzerodivisors in a perfect
  ring `A` (`p ≠ 0`) preserves `PerfectRing`.
* `TauCeti.ValuationRing.exists_perfect_valuationRing_factor`: factorization of `k.comp ψ` through
  a perfect valuation domain `V`.

## Provenance

Adapted and generalized from `isPrime_ker_of_dvd_total`, `perfectRing_saturation_range`,
`dvd_of_coe_dvd_saturation_range`, `valuationRing_saturation_range`, and
`exists_perfect_valuationRing_factor` in `grh-lean` (https://github.com/lsernau/grh-lean, commit
`cf8d57980d503952316f62ee86a46790e7d60e8c`, `src/Lib/PadicComparison/Descent/AlmostDescent.lean`;
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace TauCeti.ValuationRing

/-- If `f : R →+* B` maps into a nontrivial reduced ring and for any two elements of `R` one of
their images under `f` divides the other, then `RingHom.ker f` is a prime ideal. -/
theorem isPrime_ker_of_dvd_total {R B : Type*} [CommRing R] [CommRing B]
    [IsReduced B] [Nontrivial B] (f : R →+* B)
    (h_total : ∀ x y : R, f x ∣ f y ∨ f y ∣ f x) : (RingHom.ker f).IsPrime := by
  refine ⟨fun h_top ↦ ?_, fun {x y} hxy ↦ ?_⟩
  · have h1 : (1 : R) ∈ RingHom.ker f := by rw [h_top]; exact Submodule.mem_top
    simp [RingHom.mem_ker] at h1
  · have eq_zero_of_dvd {a b : B} (h_dvd : a ∣ b) (h_mul : a * b = 0) : b = 0 := by
      have h_sq : a * b ∣ b * b := mul_dvd_mul_right h_dvd b
      rw [h_mul, zero_dvd_iff] at h_sq
      exact IsReduced.eq_zero b ⟨2, by rwa [pow_two]⟩
    have h_mul : f x * f y = 0 := (map_mul f x y).symm.trans hxy
    exact (h_total x y).elim
      (fun h ↦ .inr (eq_zero_of_dvd h h_mul))
      (fun h ↦ .inl (eq_zero_of_dvd h ((mul_comm _ _).trans h_mul)))

section Subalgebra

variable {S A : Type*} [CommRing S] [CommRing A] [Algebra S A]

/-- Let `B` be a subalgebra of an integral domain `A`, and let `y`, `z` lie in the saturation of
`B` by its nonzerodivisors in `A`. If `(y : A) ∣ (z : A)`, then `y ∣ z` in the saturation. -/
theorem dvd_of_coe_dvd_saturation [IsDomain A] (B : Subalgebra S A)
    {y z : B.saturation (B.toSubmonoid ⊓ nonZeroDivisors A) inf_le_left}
    (h_yz : (y : A) ∣ (z : A)) : y ∣ z := by
  let V := B.saturation (B.toSubmonoid ⊓ nonZeroDivisors A) inf_le_left
  obtain ⟨w, hw⟩ := h_yz
  obtain rfl | hy := eq_or_ne y 0
  · refine ⟨0, Subtype.ext ?_⟩
    simp only [ZeroMemClass.coe_zero, zero_mul] at hw ⊢
    exact hw
  obtain ⟨v, ⟨hv_mem, hv_nzd⟩, hvy⟩ := y.property
  have h_mem : (v : A) * y * w ∈ V := by
    rw [mul_assoc, ← hw]
    exact mul_mem (B.le_saturation hv_mem) z.property
  have hw_mem : w ∈ V := B.mem_saturation_of_mul_mem_left h_mem
    ⟨hvy, mul_mem hv_nzd (mem_nonZeroDivisors_of_ne_zero (Subtype.coe_ne_coe.mpr hy))⟩
  exact ⟨⟨w, hw_mem⟩, Subtype.ext hw⟩

/-- Let `B` be a subalgebra of an integral domain `A` such that for any two elements of `B`, one
divides the other in `A`. Then the saturation of `B` by its nonzerodivisors in `A` is a valuation
ring. -/
theorem valuationRing_saturation [IsDomain A] (B : Subalgebra S A)
    (h_total : ∀ x ∈ B, ∀ y ∈ B, x ∣ y ∨ y ∣ x) :
    ValuationRing (B.saturation (B.toSubmonoid ⊓ nonZeroDivisors A) inf_le_left) := by
  have h_dvd_of_mul {y z v v' : A} (h_nzd : v' * v ∈ nonZeroDivisors A)
      (h : v' * (v * y) ∣ v * (v' * z)) : y ∣ z := by
    rwa [← mul_assoc, ← mul_assoc, mul_comm v v', dvd_cancel_left_mem_nonZeroDivisors h_nzd] at h
  refine ValuationRing.iff_dvd_total.mpr
    ⟨fun ⟨y, v, ⟨hv, hv_nzd⟩, hy⟩ ⟨z, v', ⟨hv', hv'_nzd⟩, hz⟩ ↦ ?_⟩
  exact (h_total _ (mul_mem hv' hy) _ (mul_mem hv hz)).imp
    (fun h ↦ dvd_of_coe_dvd_saturation B (h_dvd_of_mul (mul_mem hv'_nzd hv_nzd) h))
    (fun h ↦ dvd_of_coe_dvd_saturation B (h_dvd_of_mul (mul_mem hv_nzd hv'_nzd) h))

/-- Let `B` be a subalgebra of a perfect ring `A` for `p ≠ 0` such that every element of `B` is
the `p`-th power of an element of `B`. Then the saturation of `B` by its nonzerodivisors in `A`
is again a perfect ring. -/
theorem perfectRing_saturation {p : ℕ} [NeZero p] [hA : PerfectRing A p] (B : Subalgebra S A)
    (hB : ∀ x ∈ B, ∃ r ∈ B, r ^ p = x) :
    PerfectRing (B.saturation (B.toSubmonoid ⊓ nonZeroDivisors A) inf_le_left) p := by
  refine ⟨fun x y hxy ↦ Subtype.ext (hA.bijective_frobenius.injective
      (by simpa only [SubmonoidClass.coe_pow] using congrArg Subtype.val hxy)), fun ⟨y, hy⟩ ↦ ?_⟩
  obtain ⟨y, rfl⟩ := hA.bijective_frobenius.surjective y
  obtain ⟨v, ⟨hv_mem, hv_nzd⟩, hvy⟩ := hy
  obtain ⟨r, hr_mem, hr_pow⟩ := hB _ (mul_mem (pow_mem hv_mem (p - 1)) hvy)
  have h_pow : r ^ p = (v * y) ^ p := by
    rw [hr_pow, ← mul_assoc, pow_sub_one_mul (NeZero.ne p), mul_pow]
  have h_eq : r = v * y := hA.bijective_frobenius.injective h_pow
  exact ⟨⟨y, v, ⟨hv_mem, hv_nzd⟩, h_eq ▸ hr_mem⟩, Subtype.ext rfl⟩

end Subalgebra

section AlgHom

variable {S R A : Type*} [CommRing S] [CommRing R] [CommRing A] [Algebra S R] [Algebra S A]

/-- If `f : R →ₐ[S] A` maps into an integral domain `A` so that for any two elements of `R` one of
their images divides the other in `A`, then the saturation of `f.range` by its nonzerodivisors in
`A` is a valuation ring. -/
theorem valuationRing_saturation_range [IsDomain A] (f : R →ₐ[S] A)
    (h_total : ∀ x y : R, f x ∣ f y ∨ f y ∣ f x) :
    ValuationRing (f.range.saturation (f.range.toSubmonoid ⊓ nonZeroDivisors A) inf_le_left) :=
  valuationRing_saturation f.range fun _ ⟨x, hx⟩ _ ⟨y, hy⟩ ↦ hx ▸ hy ▸ h_total x y

/-- For a homomorphism `f : R →ₐ[S] A` of perfect `S`-algebras with `p ≠ 0`, the saturation of
`f.range` by its nonzerodivisors in `A` is again a perfect ring. -/
theorem perfectRing_saturation_range {p : ℕ} [NeZero p] [hR : PerfectRing R p] [PerfectRing A p]
    (f : R →ₐ[S] A) :
    PerfectRing (f.range.saturation (f.range.toSubmonoid ⊓ nonZeroDivisors A) inf_le_left) p :=
  perfectRing_saturation f.range fun _ ⟨x, hx⟩ ↦ by
    obtain ⟨r, rfl⟩ := hR.bijective_frobenius.surjective x
    exact ⟨f r, ⟨r, rfl⟩, by rw [← map_pow]; exact hx⟩

/-- Let `ψ : A →ₐ[S] D` and `k : D →ₐ[S] B` be `S`-algebra homomorphisms where `A` and `D` are
perfect with `ExpChar D p`, `B` is reduced and nontrivial, and divisibility is total on the images
of both `ψ` and `k`. Then `k.comp ψ` factors through a perfect `S`-algebra `V` that is a valuation
domain. -/
theorem exists_perfect_valuationRing_factor {D : Type u} {B : Type*} [CommRing D] [CommRing B]
    [Algebra S D] [Algebra S B] {p : ℕ} [ExpChar D p] [PerfectRing A p] [PerfectRing D p]
    [IsReduced B] [Nontrivial B] (ψ : A →ₐ[S] D) (k : D →ₐ[S] B)
    (hψ_total : ∀ x y : A, ψ x ∣ ψ y ∨ ψ y ∣ ψ x)
    (hk_total : ∀ x y : D, k x ∣ k y ∨ k y ∣ k x) :
    ∃ (V : Type u) (_ : CommRing V) (_ : Algebra S V) (_ : IsDomain V)
      (_ : ValuationRing V) (_ : PerfectRing V p)
      (α : A →ₐ[S] V) (β : V →ₐ[S] B),
      β.comp α = k.comp ψ := by
  have h_prime : (RingHom.ker k.toRingHom).IsPrime :=
    isPrime_ker_of_dvd_total k.toRingHom hk_total
  have : PerfectRing (D ⧸ RingHom.ker k.toRingHom) p := h_prime.isRadical.perfectRing_quotient p
  let f : A →ₐ[S] D ⧸ RingHom.ker k.toRingHom :=
    (Ideal.Quotient.mkₐ S (RingHom.ker k.toRingHom)).comp ψ
  let V : Subalgebra S (D ⧸ RingHom.ker k.toRingHom) :=
    f.range.saturation (f.range.toSubmonoid ⊓ nonZeroDivisors _) inf_le_left
  have : NeZero p := ⟨expChar_ne_zero D p⟩
  have hV_perf : PerfectRing V p := perfectRing_saturation_range f
  have hV_val : ValuationRing V := valuationRing_saturation_range f fun x y ↦
    (hψ_total x y).imp (map_dvd (Ideal.Quotient.mkₐ S (RingHom.ker k.toRingHom)))
      (map_dvd (Ideal.Quotient.mkₐ S (RingHom.ker k.toRingHom)))
  let α : A →ₐ[S] V := f.codRestrict V fun x ↦ f.range.le_saturation ⟨x, rfl⟩
  let β : V →ₐ[S] B := (Ideal.Quotient.liftₐ (RingHom.ker k.toRingHom) k fun _ hx ↦ hx).comp V.val
  exact ⟨↥V, inferInstance, inferInstance, inferInstance, hV_val, hV_perf, α, β, rfl⟩

end AlgHom

end TauCeti.ValuationRing
