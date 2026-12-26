/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsPerfectClosure
public import Mathlib.RingTheory.Valuation.ValuationRing
import TauCeti.RingTheory.Ideal.Maps
import TauCeti.RingTheory.Perfect.Basic
import TauCeti.RingTheory.Perfect.IsPRadical.Basic
import TauCeti.RingTheory.Valuation.ValuationRing.Basic

/-!
# Perfect valuation rings

The perfection of a valuation ring is a valuation ring. Composites of homomorphisms of perfect
algebras whose images have totally ordered divisibility factor through a perfect valuation domain,
constructed via subalgebra saturation.

## Main results

* `IsPRadical.preValuationRing`: divisibility is total in a perfect ring with a `p`-radical map from
  a ring in which divisibility is total.
* `IsPRadical.valuationRing`: so a perfect domain with a `p`-radical map from a valuation ring is a
  valuation ring.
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
`src/Lib/PadicComparison/Descent/AlmostDescent.lean` (`exists_perfect_valuationRing_factor`).
-/

public section

/-- If `i : K →+* L` is `p`-radical, divisibility in `K` is total and `L` is perfect, then
divisibility in `L` is total. -/
theorem IsPRadical.preValuationRing {K L : Type*} [CommRing K] [CommRing L] (i : K →+* L) (p : ℕ)
    [IsPRadical i p] [PreValuationRing K] [PerfectRing L p] : PreValuationRing L := by
  refine PreValuationRing.iff_dvd_total.2 ⟨fun a b ↦ ?_⟩
  obtain ⟨n, y, hy⟩ := pow_mem_of_finite i p ![a, b]
  have ha : i (y 0) = powMulEquiv L (p ^ n) a := hy 0
  have hb : i (y 1) = powMulEquiv L (p ^ n) b := hy 1
  -- Divisibility can be checked after the automorphism `x ↦ x ^ p ^ n`.
  rw [← map_dvd_iff (powMulEquiv L (p ^ n)) (a := a), ← ha, ← hb,
    ← map_dvd_iff (powMulEquiv L (p ^ n)) (a := b), ← ha, ← hb]
  exact (ValuationRing.dvd_total (y 0) (y 1)).imp (map_dvd i) (map_dvd i)

/-- If `i : K →+* L` is `p`-radical, divisibility in `K` is total and `L` is a perfect domain, then
`L` is a valuation ring. In particular the perfection of a valuation ring is a valuation ring. -/
theorem IsPRadical.valuationRing {K L : Type*} [CommRing K] [CommRing L] (i : K →+* L) (p : ℕ)
    [IsPRadical i p] [PreValuationRing K] [IsDomain L] [PerfectRing L p] : ValuationRing L where
  toPreValuationRing := IsPRadical.preValuationRing i p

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
  have hVval : ValuationRing V := f.range.valuationRing_saturation fun _ hx _ hy ↦ by
    obtain ⟨x, rfl⟩ := f.mem_range.mp hx
    obtain ⟨y, rfl⟩ := f.mem_range.mp hy
    simp only [f, AlgHom.comp_apply]
    exact (hψ x y).imp (map_dvd q) (map_dvd q)
  let α := f.codRestrict V fun x ↦ f.range.le_saturation (f.mem_range.mpr ⟨x, rfl⟩)
  let β := (Ideal.Quotient.liftₐ (RingHom.ker k.toRingHom) k fun _ hx ↦ hx).comp V.val
  refine ⟨V, inferInstance, inferInstance, inferInstance, hVval, inferInstance, α, β, ?_,
    (RingHom.kerLift_injective k.toRingHom).comp Subtype.val_injective⟩
  ext x
  simp only [AlgHom.comp_apply, α, β, f, q, AlgHom.coe_codRestrict, Subalgebra.coe_val,
    Ideal.Quotient.mkₐ_eq_mk]
  exact Ideal.Quotient.liftₐ_apply (RingHom.ker k.toRingHom) k (fun _ hx ↦ hx) (ψ x)
