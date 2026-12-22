/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Length.MinimalPrimes
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import TauCeti.Algebra.Module.Torsion.Snake
import TauCeti.RingTheory.Ideal.Height
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.Length.Localization
import TauCeti.RingTheory.LocalRing.Length
import TauCeti.RingTheory.OrderOfVanishing

/-!
# The intersection of two principal divisors

Let `R` be a Noetherian ring and `a`, `b` non-zero-divisors of `R` such that `R ⧸ aR` and `R ⧸ bR`
have dimension at most one. The divisor of `a` is the combination `Σ_p ℓ_{R_p}(R_p ⧸ aR_p) [p]` of
the minimal primes `p` of `aR`. If `b` lies in none of them, its intersection with the divisor of
`b` has degree `Σ_p ℓ_{R_p}(R_p ⧸ aR_p) · ord_{R/p}(b)`. This file proves that the degree is
symmetric in `a` and `b`.

Both orders are compared with the length of `R ⧸ (a, b)`, which exceeds the degree by the length of
the `b`-torsion of `R ⧸ aR` (`TauCeti.length_quotient_span_singleton_sup_span_singleton`). This
correction term is symmetric too, being the length of the first Koszul homology of `a` and `b`
(`TauCeti.length_torsionBy_quotient_span_singleton_comm`).

For the local ring of a scheme at a point of codimension two, this is the commutativity of the
intersection of two effective Cartier divisors without common components at that point.

## Main results

* `TauCeti.length_torsionBy_quotient_span_singleton_comm`: the `b`-torsion of `R ⧸ aR` and the
  `a`-torsion of `R ⧸ bR` have the same length.
* `TauCeti.length_quotient_span_singleton_sup_span_singleton`: the length of `R ⧸ (a, b)`.
* `TauCeti.finsum_length_mul_ord_comm`: the intersection of the divisors of `a` and `b` is
  commutative.

## References

* W. Fulton, *Intersection Theory*, Theorem 2.4, for the commutativity of the intersection of
  divisors.
* [Stacks, Section 42.3 (02QF)](https://stacks.math.columbia.edu/tag/02QF), Lemma 42.3.1, for the
  length of a quotient by an element as a sum over minimal primes.
-/

public section

open Submodule Ideal
open scoped nonZeroDivisors Pointwise

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- For non-zero-divisors `a` and `b` of `R`, the `b`-torsion of `R ⧸ aR` and the `a`-torsion of
`R ⧸ bR` have the same length: both are the homology of the Koszul complex of `a` and `b` in
degree one. -/
theorem length_torsionBy_quotient_span_singleton_comm {a b : R} (ha : a ∈ R⁰) (hb : b ∈ R⁰) :
    Module.length R (torsionBy R (R ⧸ span {a}) b) =
      Module.length R (torsionBy R (R ⧸ span {b}) a) := by
  let f : R →ₗ[R] R := LinearMap.mulLeft R a
  have hf : Function.Injective f := fun x y h ↦ (mul_cancel_left_mem_nonZeroDivisors ha).1 h
  have hfg : Function.Exact f (span {a} : Ideal R).mkQ := by
    rw [LinearMap.exact_iff, ker_mkQ]
    ext x
    simp [f, mem_span_singleton', mul_comm]
  have hg := (span {a} : Ideal R).mkQ_surjective
  have hinj := injective_torsionByδ (r := b) hfg hf hg
    fun x y h ↦ (mul_cancel_left_mem_nonZeroDivisors hb).1 h
  have hex := exact_torsionByδ_quotSMulTop_map (r := b) hfg hf hg
  -- the connecting map identifies the `b`-torsion of `R ⧸ aR` with the `a`-torsion of `R ⧸ bR`
  have hker : LinearMap.ker (QuotSMulTop.map b f) = torsionBy R (QuotSMulTop b R) a := by
    ext x
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [LinearMap.mem_ker, QuotSMulTop.map_apply_mk, mem_torsionBy_iff,
      ← Submodule.Quotient.mk_smul, smul_eq_mul, LinearMap.mulLeft_apply]
  have hspan : (b • ⊤ : Ideal R) = span {b} := by simp [← Submodule.ideal_span_singleton_smul]
  rw [(LinearEquiv.ofInjective _ hinj).length_eq, ← LinearMap.exact_iff.1 hex, hker]
  exact congrArg (fun J : Ideal R ↦ Module.length R (torsionBy R (R ⧸ J) a)) hspan

/-- The torsion of `R ⧸ I` has the same length over `R` and over `R ⧸ I`. -/
private lemma length_torsionBy_quotient_self (I : Ideal R) (b : R) :
    Module.length (R ⧸ I) (torsionBy (R ⧸ I) (R ⧸ I) (Ideal.Quotient.mk I b)) =
      Module.length R (torsionBy R (R ⧸ I) b) := by
  rw [← Module.length_eq_of_surjective (S := R) (R := R ⧸ I) Ideal.Quotient.mk_surjective]
  exact LinearEquiv.length_eq
    { toFun x := ⟨x, x.property⟩, invFun x := ⟨x, x.property⟩
      map_add' _ _ := rfl
      map_smul' r x := Subtype.ext (algebraMap_smul (R ⧸ I) r (x : R ⧸ I)) }

/-- **The length of `R ⧸ (a, b)`.** Let `R` be a Noetherian ring and `a`, `b` elements such that
`R ⧸ aR` has dimension at most one and `b` lies in no minimal prime of `aR`. Then
`ℓ_R(R ⧸ (a, b)) = ℓ_R((R ⧸ aR)[b]) + Σ_q ℓ_{R_q}(R_q ⧸ aR_q) · ord_{R/q}(b)`, the sum running
over the minimal primes `q` of `aR`. -/
theorem length_quotient_span_singleton_sup_span_singleton [IsNoetherianRing R] {a b : R}
    [Ring.KrullDimLE 1 (R ⧸ span {a})] (hab : ∀ q ∈ (span {a}).minimalPrimes, b ∉ q) :
    Module.length R (R ⧸ span {a} ⊔ span {b}) =
      Module.length R (torsionBy R (R ⧸ span {a}) b) +
        ∑ᶠ (q : PrimeSpectrum R) (_ : q.asIdeal ∈ (span {a}).minimalPrimes),
          Module.length (Localization.AtPrime q.asIdeal) (Localization.AtPrime q.asIdeal ⧸
            (span {a}).map (algebraMap R (Localization.AtPrime q.asIdeal))) *
          Ring.ord (R ⧸ q.asIdeal) (Ideal.Quotient.mk q.asIdeal b) := by
  let π := Ideal.Quotient.mk (span {a})
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hmin (q : Ideal (R ⧸ span {a})) :
      q ∈ minimalPrimes (R ⧸ span {a}) ↔ q.comap π ∈ (span {a}).minimalPrimes := by
    rw [Ideal.minimalPrimes_eq_comap]
    exact (Ideal.comap_injective_of_surjective π hπ).mem_set_image.symm
  have h := length_quotSMulTop_eq_length_torsionBy_add_finsum (a := π b)
    (fun q hq hbq ↦ hab _ ((hmin q).1 hq) hbq) (R ⧸ span {a})
  have hl : Module.length (R ⧸ span {a}) (QuotSMulTop (π b) (R ⧸ span {a})) =
      Module.length R (R ⧸ span {a} ⊔ span {b}) := by
    have hspan : (π b • ⊤ : Ideal (R ⧸ span {a})) = (span {b}).map π := by
      simp [← Submodule.ideal_span_singleton_smul, Ideal.map_span]
    rw [(Submodule.quotEquivOfEq _ _ hspan).length_eq,
      ← Module.length_eq_of_surjective (S := R) (R := R ⧸ span {a}) hπ]
    exact (DoubleQuot.quotQuotEquivQuotSupₐ R (span {a}) (span {b})).toLinearEquiv.length_eq
  rw [← hl, h, ← length_torsionBy_quotient_self]
  congr 1
  -- reindex the sum along the primes of `R ⧸ aR`
  refine finsum_mem_eq_of_bijOn (M := ℕ∞) (s := {q | q.asIdeal ∈ minimalPrimes (R ⧸ span {a})})
    (t := {q | q.asIdeal ∈ (span {a}).minimalPrimes}) (PrimeSpectrum.comap π)
    ⟨fun q hq ↦ (hmin _).1 hq, fun q _ q' _ h ↦ PrimeSpectrum.ext <|
      Ideal.comap_injective_of_surjective π hπ (congrArg PrimeSpectrum.asIdeal h), fun q hq ↦ ?_⟩
    fun q _ ↦ ?_
  · obtain ⟨q', hq', h⟩ := Ideal.minimalPrimes_eq_comap (I := span {a}) ▸ hq
    exact ⟨⟨q', hq'.1.1⟩, hq', PrimeSpectrum.ext h⟩
  · congr 1
    · exact (Ideal.length_localizedModule_self _).trans
        (Ideal.length_localization_quotient _ q.asIdeal)
    · let σ : R ⧸ q.asIdeal.comap π ≃+* (R ⧸ span {a}) ⧸ q.asIdeal :=
        RingEquiv.ofBijective (Ideal.quotientMap q.asIdeal π le_rfl)
          ⟨Ideal.quotientMap_injective, Ideal.quotientMap_surjective hπ⟩
      exact TauCeti.Ring.ord_ringEquiv σ (Ideal.Quotient.mk _ b)

/-- **Commutativity of the intersection of two principal divisors without common components.** Let
`R` be a Noetherian ring and `a`, `b` non-zero-divisors such that `R ⧸ aR` and `R ⧸ bR` have
dimension at most one and `b` lies in no minimal prime of `aR`. Then
`Σ_p ℓ_{R_p}(R_p ⧸ aR_p) · ord_{R/p}(b) = Σ_q ℓ_{R_q}(R_q ⧸ bR_q) · ord_{R/q}(a)`,
where `p` runs over the minimal primes of `aR` and `q` over those of `bR`. -/
theorem finsum_length_mul_ord_comm [IsNoetherianRing R] {a b : R} (ha : a ∈ R⁰) (hb : b ∈ R⁰)
    [Ring.KrullDimLE 1 (R ⧸ span {a})] [Ring.KrullDimLE 1 (R ⧸ span {b})]
    (hab : ∀ p ∈ (span {a}).minimalPrimes, b ∉ p) :
    ∑ᶠ (p : PrimeSpectrum R) (_ : p.asIdeal ∈ (span {a}).minimalPrimes),
        Module.length (Localization.AtPrime p.asIdeal) (Localization.AtPrime p.asIdeal ⧸
          (span {a}).map (algebraMap R (Localization.AtPrime p.asIdeal))) *
        Ring.ord (R ⧸ p.asIdeal) (Ideal.Quotient.mk p.asIdeal b) =
      ∑ᶠ (q : PrimeSpectrum R) (_ : q.asIdeal ∈ (span {b}).minimalPrimes),
        Module.length (Localization.AtPrime q.asIdeal) (Localization.AtPrime q.asIdeal ⧸
          (span {b}).map (algebraMap R (Localization.AtPrime q.asIdeal))) *
        Ring.ord (R ⧸ q.asIdeal) (Ideal.Quotient.mk q.asIdeal a) := by
  have hreg {c : R} (hc : c ∈ R⁰) : ∀ q ∈ minimalPrimes R, c ∉ q := fun q hq hcq ↦
    notMem_nonZeroDivisors_of_mem_mem_minimalPrimes hcq hq hc
  -- a minimal prime `q` of `bR` containing `a` has height one, so it is a minimal prime of `aR`
  have hba : ∀ q ∈ (span {b}).minimalPrimes, a ∉ q := fun q hq haq ↦ by
    have := hq.isPrime
    exact hab q (mem_minimalPrimes_span_singleton_of_height_eq_one (hreg ha) haq
      (height_eq_one_of_mem_minimalPrimes_span_singleton (hreg hb) hq))
      (hq.le (Ideal.mem_span_singleton_self b))
  have h := length_quotient_span_singleton_sup_span_singleton hab
  rw [sup_comm, length_quotient_span_singleton_sup_span_singleton hba,
    ← length_torsionBy_quotient_span_singleton_comm ha hb] at h
  have hfin : Module.length R (torsionBy R (R ⧸ span {a}) b) ≠ ⊤ := by
    rw [← length_torsionBy_quotient_self, Module.length_ne_top_iff]
    refine isFiniteLength_torsionBy_of_notMem_minimalPrimes fun q hq hbq ↦
      hab (q.comap (Ideal.Quotient.mk (span {a}))) ?_ hbq
    exact Ideal.minimalPrimes_eq_comap (I := span {a}) ▸ Set.mem_image_of_mem _ hq
  exact ENat.add_right_injective_of_ne_top hfin h.symm

end TauCeti
