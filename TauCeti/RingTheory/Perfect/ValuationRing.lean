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
import TauCeti.RingTheory.Valuation.ValuationRing.Basic

/-!
# Perfect valuation rings via subalgebra saturation

Constructs perfect valuation domains by saturating subalgebras whose elements have totally ordered
divisibility in an ambient integral domain, and factors composites of homomorphisms of perfect
algebras through a perfect valuation domain.

## Main results

* `AlgHom.perfectRing_range`: the range of an algebra homomorphism between perfect rings is
  perfect.
* `Subalgebra.perfectRing_saturation`: the saturation of a perfect subalgebra of a perfect ring
  by any submonoid contained in it is perfect.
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
`src/Lib/PadicComparison/Descent/AlmostDescent.lean` (`perfectRing_saturation_range`,
`exists_perfect_valuationRing_factor`).
-/

public section

private theorem injective_pow_of_submonoidClass {A T : Type*} [CommSemiring A]
    [SetLike T A] [SubmonoidClass T A] {p : ℕ} [PerfectRing A p] (t : T) :
    Function.Injective fun x : t ↦ x ^ p := fun _ _ h ↦
  Subtype.ext <| (PerfectRing.bijective_frobenius (R := A) (p := p)).injective <| by
    simpa only [SubmonoidClass.coe_pow] using congrArg Subtype.val h

/-- The range of an algebra homomorphism between perfect rings is perfect. -/
instance AlgHom.perfectRing_range {S R A : Type*} [CommSemiring S] [CommSemiring R]
    [CommSemiring A] [Algebra S R] [Algebra S A] {p : ℕ}
    [PerfectRing R p] [PerfectRing A p] (f : R →ₐ[S] A) : PerfectRing f.range p where
  bijective_frobenius := by
    refine ⟨injective_pow_of_submonoidClass f.range, fun ⟨y, hy⟩ ↦ ?_⟩
    obtain ⟨r, rfl⟩ := hy
    obtain ⟨r', rfl⟩ := (PerfectRing.bijective_frobenius (R := R) (p := p)).surjective r
    exact ⟨⟨f r', r', rfl⟩, Subtype.ext (map_pow f r' p).symm⟩

/-- The saturation of a perfect subalgebra of a perfect ring by any submonoid contained in it is
again a perfect ring. -/
instance Subalgebra.perfectRing_saturation {S A : Type*} [CommSemiring S] [CommSemiring A]
    [Algebra S A] {p : ℕ} [PerfectRing A p] (T : Subalgebra S A) [PerfectRing T p]
    (M : Submonoid A) (hM : M ≤ T.toSubmonoid) :
    PerfectRing (T.saturation M hM) p where
  bijective_frobenius := by
    refine ⟨injective_pow_of_submonoidClass (T.saturation M hM), fun ⟨z, hz⟩ ↦ ?_⟩
    obtain rfl | hp := eq_or_ne p 0
    · obtain ⟨y, hy⟩ := (PerfectRing.bijective_frobenius (R := A) (p := 0)).surjective z
      exact ⟨1, Subtype.ext (by simpa using hy)⟩
    · obtain ⟨y, rfl⟩ := (PerfectRing.bijective_frobenius (R := A) (p := p)).surjective z
      obtain ⟨m, hm, hmy⟩ := hz
      have hmem : m ^ (p - 1) * (m * y ^ p) ∈ T := mul_mem (pow_mem (hM hm) (p - 1)) hmy
      obtain ⟨⟨t, ht⟩, htp⟩ :=
        (PerfectRing.bijective_frobenius (R := T) (p := p)).surjective ⟨_, hmem⟩
      have ht' : t ^ p = m ^ (p - 1) * (m * y ^ p) := congrArg Subtype.val htp
      have hty : t = m * y := (PerfectRing.bijective_frobenius (R := A) (p := p)).injective <| by
        calc t ^ p = m ^ (p - 1) * m * y ^ p := by rw [ht']; ring
          _ = (m * y) ^ p := by rw [pow_sub_one_mul hp, mul_pow]
      exact ⟨⟨y, m, hm, hty ▸ ht⟩, Subtype.ext rfl⟩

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
  have hVval : ValuationRing V := f.range.valuationRing_saturation fun _ ⟨x, hx⟩ _ ⟨y, hy⟩ ↦ by
    rw [← hx, ← hy]
    exact (hψ x y).imp (map_dvd q) (map_dvd q)
  let α := f.codRestrict V fun x ↦ f.range.le_saturation ⟨x, rfl⟩
  let β := (Ideal.Quotient.liftₐ (RingHom.ker k.toRingHom) k fun _ hx ↦ hx).comp V.val
  refine ⟨V, inferInstance, inferInstance, inferInstance, hVval, inferInstance, α, β, ?_,
    (RingHom.kerLift_injective k.toRingHom).comp Subtype.val_injective⟩
  ext x
  simp only [AlgHom.comp_apply, α, β, f, q, AlgHom.coe_codRestrict, Subalgebra.coe_val,
    Ideal.Quotient.mkₐ_eq_mk]
  exact Ideal.Quotient.liftₐ_apply (RingHom.ker k.toRingHom) k (fun _ hx ↦ hx) (ψ x)
