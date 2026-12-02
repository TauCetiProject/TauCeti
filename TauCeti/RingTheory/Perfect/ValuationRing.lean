/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Valuation.ValuationRing
import TauCeti.RingTheory.Perfect.Basic

/-!
# Perfect valuation rings via subalgebra saturation

Constructs perfect valuation domains by saturating subalgebras whose elements have totally ordered
divisibility in an ambient integral domain, and factors composites of homomorphisms of perfect
algebras through a perfect valuation domain.

## Main results

* `RingHom.ker_isPrime_of_dvd_total`: the kernel of a ring homomorphism into a reduced nontrivial
  commutative semiring whose image has totally ordered divisibility is prime.
* `AlgHom.perfectRing_range`: the range of an algebra homomorphism between perfect rings is
  perfect.
* `Subalgebra.perfectRing_saturation`: the saturation of a perfect subalgebra of a perfect ring
  by any submonoid contained in it is perfect.
* `Subalgebra.preValuationRing_saturation`, `Subalgebra.valuationRing_saturation`: the saturation
  of a subalgebra with totally ordered divisibility in an ambient cancellative semiring (or
  integral domain) by its nonzerodivisors is a pre-valuation (resp. valuation) ring.
* `AlgHom.exists_perfect_valuationRing_factor`: factors a composite `k.comp ψ` of homomorphisms
  of perfect algebras with totally ordered divisibility through a perfect valuation domain `V`
  with an injective second factor.

## References

* O. Gabber and S. Kelly, *Points in algebraic geometry*, J. Pure Appl. Algebra 219 (2015),
  no. 10, 4667–4680.
* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), no. 2, 329–423.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicComparison/Descent/AlmostDescent.lean` (`isPrime_ker_of_dvd_total`,
`perfectRing_saturation_range`, `valuationRing_saturation_range`,
`exists_perfect_valuationRing_factor`).
-/

public section

/-- The kernel of a ring homomorphism into a reduced nontrivial commutative semiring whose image
has totally ordered divisibility is a prime ideal. -/
theorem RingHom.ker_isPrime_of_dvd_total {R B : Type*} [CommSemiring R] [CommSemiring B]
    [IsReduced B] [Nontrivial B] (f : R →+* B)
    (hf : ∀ x y : R, f x ∣ f y ∨ f y ∣ f x) : (RingHom.ker f).IsPrime := by
  refine ⟨fun htop ↦ one_ne_zero (α := B) ?_, fun {x y} hxy ↦ ?_⟩
  · simpa [RingHom.mem_ker] using (Ideal.eq_top_iff_one _).mp htop
  · have hmul : f x * f y = 0 := (map_mul f x y).symm.trans hxy
    rcases hf y x with ⟨w, hw⟩ | ⟨w, hw⟩
    · refine .inl (IsReduced.eq_zero (f x) ⟨2, ?_⟩)
      rw [sq]
      nth_rw 2 [hw]
      rw [← mul_assoc, hmul, zero_mul]
    · refine .inr (IsReduced.eq_zero (f y) ⟨2, ?_⟩)
      rw [sq]
      nth_rw 1 [hw]
      rw [mul_right_comm, hmul, zero_mul]

/-- The range of an algebra homomorphism between perfect rings is perfect. -/
theorem AlgHom.perfectRing_range {S R A : Type*} [CommSemiring S] [CommSemiring R]
    [CommSemiring A] [Algebra S R] [Algebra S A] {p : ℕ}
    [PerfectRing R p] [PerfectRing A p] (f : R →ₐ[S] A) : PerfectRing f.range p where
  bijective_frobenius := by
    refine ⟨fun x y h ↦ Subtype.ext
      ((PerfectRing.bijective_frobenius (R := A) (p := p)).injective ?_), fun ⟨y, hy⟩ ↦ ?_⟩
    · simpa only [SubmonoidClass.coe_pow] using congrArg Subtype.val h
    · obtain ⟨r, rfl⟩ := hy
      obtain ⟨r', rfl⟩ := (PerfectRing.bijective_frobenius (R := R) (p := p)).surjective r
      exact ⟨⟨f r', r', rfl⟩, Subtype.ext (map_pow f r' p).symm⟩

/-- The saturation of a perfect subalgebra of a perfect ring by any submonoid contained in it is
again a perfect ring. -/
theorem Subalgebra.perfectRing_saturation {S A : Type*} [CommSemiring S] [CommSemiring A]
    [Algebra S A] {p : ℕ} [PerfectRing A p] (T : Subalgebra S A) [PerfectRing T p]
    (M : Submonoid A) (hM : M ≤ T.toSubmonoid) :
    PerfectRing (T.saturation M hM) p where
  bijective_frobenius := by
    refine ⟨fun x y h ↦ Subtype.ext
      ((PerfectRing.bijective_frobenius (R := A) (p := p)).injective ?_), fun ⟨z, hz⟩ ↦ ?_⟩
    · simpa only [SubmonoidClass.coe_pow] using congrArg Subtype.val h
    · obtain rfl | hp := eq_or_ne p 0
      · obtain ⟨y, hy⟩ := (PerfectRing.bijective_frobenius (R := A) (p := 0)).surjective z
        exact ⟨1, Subtype.ext (by simpa using hy)⟩
      · obtain ⟨y, rfl⟩ := (PerfectRing.bijective_frobenius (R := A) (p := p)).surjective z
        obtain ⟨m, hm, hmy⟩ := hz
        have hmem : m ^ (p - 1) * (m * y ^ p) ∈ T := mul_mem (pow_mem (hM hm) (p - 1)) hmy
        obtain ⟨⟨t, ht⟩, htp⟩ :=
          (PerfectRing.bijective_frobenius (R := T) (p := p)).surjective ⟨_, hmem⟩
        have ht' : t ^ p = m ^ (p - 1) * (m * y ^ p) := congrArg Subtype.val htp
        have hty : t = m * y := (PerfectRing.bijective_frobenius (R := A) (p := p)).injective <| by
          rw [ht', ← mul_assoc, pow_sub_one_mul hp, mul_pow]
        exact ⟨⟨y, m, hm, hty ▸ ht⟩, Subtype.ext rfl⟩

/-- The saturation of a subalgebra of a cancellative commutative semiring whose elements have
totally ordered divisibility in the ambient semiring by its nonzerodivisors is a pre-valuation
ring. -/
theorem Subalgebra.preValuationRing_saturation {S A : Type*} [CommSemiring S] [CommSemiring A]
    [IsCancelMulZero A] [Algebra S A] (T : Subalgebra S A)
    (hT : ∀ x ∈ T, ∀ y ∈ T, x ∣ y ∨ y ∣ x) :
    PreValuationRing (T.saturation (T.toSubmonoid ⊓ nonZeroDivisors A) inf_le_left) := by
  set V := T.saturation (T.toSubmonoid ⊓ nonZeroDivisors A) inf_le_left
  have hdvd {y z : V} (hyz : (y : A) ∣ (z : A)) : y ∣ z := by
    obtain ⟨w, hw⟩ := hyz
    obtain rfl | hy := eq_or_ne y 0
    · exact ⟨0, Subtype.ext (by simpa using hw)⟩
    · obtain ⟨v, ⟨hvT, hvnzd⟩, hvy⟩ := y.property
      have hmem : v * (y : A) * w ∈ V := by
        rw [mul_assoc, ← hw]
        exact mul_mem (T.le_saturation hvT) z.property
      have hwV : w ∈ V := T.mem_saturation_of_mul_mem_left hmem
        ⟨hvy, mul_mem hvnzd (mem_nonZeroDivisors_of_ne_zero (Subtype.coe_ne_coe.mpr hy))⟩
      exact ⟨⟨w, hwV⟩, Subtype.ext hw⟩
  have hcancel {u u' a b : A} (hnzd : u' * u ∈ nonZeroDivisors A)
      (h : u' * (u * a) ∣ u * (u' * b)) : a ∣ b := by
    obtain ⟨c, hc⟩ := h
    refine ⟨c, ?_⟩
    rw [← mul_assoc, ← mul_assoc, mul_comm u u', mul_assoc (u' * u) a c] at hc
    by_cases h0 : u' * u = 0
    · have hb : b = 0 := mem_nonZeroDivisors_iff_left.mp hnzd b (by rw [h0, zero_mul])
      have ha : a = 0 := mem_nonZeroDivisors_iff_left.mp hnzd a (by rw [h0, zero_mul])
      rw [hb, ha, zero_mul]
    · exact mul_left_cancel₀ h0 hc
  refine PreValuationRing.iff_dvd_total.mpr ⟨fun y z ↦ ?_⟩
  obtain ⟨v, ⟨hvT, hvnzd⟩, hvy⟩ := y.property
  obtain ⟨v', ⟨hv'T, hv'nzd⟩, hv'z⟩ := z.property
  rcases hT _ (mul_mem hv'T hvy) _ (mul_mem hvT hv'z) with h | h
  · exact .inl (hdvd (y := y) (z := z) (hcancel (mul_mem hv'nzd hvnzd) h))
  · exact .inr (hdvd (y := z) (z := y) (hcancel (mul_mem hvnzd hv'nzd) h))

/-- The saturation of a subalgebra of an integral domain whose elements have totally ordered
divisibility in the ambient domain by its nonzerodivisors is a valuation ring. -/
theorem Subalgebra.valuationRing_saturation {S A : Type*} [CommRing S] [CommRing A]
    [IsDomain A] [Algebra S A] (T : Subalgebra S A)
    (hT : ∀ x ∈ T, ∀ y ∈ T, x ∣ y ∨ y ∣ x) :
    ValuationRing (T.saturation (T.toSubmonoid ⊓ nonZeroDivisors A) inf_le_left) :=
  have := T.preValuationRing_saturation hT
  {}

/-- If `ψ : A →ₐ[S] D` and `k : D →ₐ[S] B` are `S`-algebra homomorphisms with `A` and `D` perfect
(of exponential characteristic `p` on `D`), `B` reduced and nontrivial, and totally ordered
divisibility on the images of `ψ` and `k`, then `k.comp ψ` factors through a perfect valuation
domain `V` via `S`-algebra homomorphisms `α : A →ₐ[S] V` and an injective `β : V →ₐ[S] B`. -/
theorem AlgHom.exists_perfect_valuationRing_factor.{u} {S : Type*} {A : Type*} {D : Type u}
    {B : Type*} [CommRing S] [CommSemiring A] [CommRing D] [CommSemiring B]
    [Algebra S A] [Algebra S D] [Algebra S B] (p : ℕ) [ExpChar D p]
    [PerfectRing A p] [PerfectRing D p] [IsReduced B] [Nontrivial B]
    (ψ : A →ₐ[S] D) (k : D →ₐ[S] B)
    (hψ : ∀ x y : A, ψ x ∣ ψ y ∨ ψ y ∣ ψ x)
    (hk : ∀ x y : D, k x ∣ k y ∨ k y ∣ k x) :
    ∃ (V : Type u) (_ : CommRing V) (_ : Algebra S V) (_ : IsDomain V)
      (_ : ValuationRing V) (_ : PerfectRing V p) (α : A →ₐ[S] V) (β : V →ₐ[S] B),
      β.comp α = k.comp ψ ∧ Function.Injective β := by
  have hprime := RingHom.ker_isPrime_of_dvd_total k.toRingHom hk
  have hperfQ := hprime.isRadical.perfectRing_quotient p
  let q := Ideal.Quotient.mkₐ S (RingHom.ker k.toRingHom)
  let f := q.comp ψ
  let V := f.range.saturation (f.range.toSubmonoid ⊓ nonZeroDivisors _) inf_le_left
  have := f.perfectRing_range (p := p)
  have hVperf : PerfectRing V p := f.range.perfectRing_saturation _ inf_le_left
  have hVval : ValuationRing V := f.range.valuationRing_saturation fun _ ⟨x, hx⟩ _ ⟨y, hy⟩ ↦ by
    rw [← hx, ← hy]
    exact (hψ x y).imp (map_dvd q) (map_dvd q)
  let α := f.codRestrict V fun x ↦ f.range.le_saturation ⟨x, rfl⟩
  let β := (Ideal.Quotient.liftₐ (RingHom.ker k.toRingHom) k fun _ hx ↦ hx).comp V.val
  refine ⟨V, inferInstance, inferInstance, inferInstance, hVval, hVperf, α, β, ?_,
    (RingHom.kerLift_injective k.toRingHom).comp Subtype.val_injective⟩
  ext x
  exact Ideal.Quotient.liftₐ_apply (RingHom.ker k.toRingHom) k (fun _ hx ↦ hx) (ψ x)
