/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Height
public import TauCeti.RingTheory.Length.MinimalPrimes
import Mathlib.Data.ENat.BigOperators
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import TauCeti.Algebra.Module.Torsion.Snake
import TauCeti.RingTheory.Ideal.Height
import TauCeti.RingTheory.Ideal.MinimalPrime.Localization
import TauCeti.RingTheory.Intersection.Basic
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.Length.Localization
import TauCeti.RingTheory.OrderOfVanishing.Basic
import TauCeti.RingTheory.QuotSMulTop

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
* `TauCeti.finsum_toNat_ord_localization_mul_toNat_ord_quotient_comm`: in a ring of dimension at
  most two, the same as an identity of natural numbers between sums over the primes of height one.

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
  rw [(LinearEquiv.ofInjective _ hinj).length_eq, ← LinearMap.exact_iff.1 hex, hker]
  exact (QuotSMulTop.equivQuotSpanSingleton b).length_torsionBy_eq a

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
    rw [← Ideal.span_insert, ← ord_eq_length_quotient_span_pair, Ring.ord]
    exact (QuotSMulTop.equivQuotSpanSingleton (π b)).length_eq
  rw [← hl, h, ← length_torsionBy_algebraMap_of_surjective (S := R ⧸ span {a}) hπ,
    Ideal.Quotient.algebraMap_eq]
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
  -- a minimal prime `q` of `bR` containing `a` has height one, so it is a minimal prime of `aR`
  have hba : ∀ q ∈ (span {b}).minimalPrimes, a ∉ q := fun q hq haq ↦ by
    have := hq.isPrime
    exact hab q (mem_minimalPrimes_span_singleton_of_height_eq_one
      (forall_mem_minimalPrimes_notMem_of_mem_nonZeroDivisors ha) haq
      (height_eq_one_of_mem_minimalPrimes_span_singleton
        (forall_mem_minimalPrimes_notMem_of_mem_nonZeroDivisors hb) hq))
      (hq.le (Ideal.mem_span_singleton_self b))
  have h := length_quotient_span_singleton_sup_span_singleton hab
  rw [sup_comm, length_quotient_span_singleton_sup_span_singleton hba,
    ← length_torsionBy_quotient_span_singleton_comm ha hb] at h
  have hfin : Module.length R (torsionBy R (R ⧸ span {a}) b) ≠ ⊤ := by
    rw [← length_torsionBy_algebraMap_of_surjective (S := R ⧸ span {a})
      Ideal.Quotient.mk_surjective, Module.length_ne_top_iff]
    refine isFiniteLength_torsionBy_of_notMem_minimalPrimes fun q hq hbq ↦
      hab (q.comap (Ideal.Quotient.mk (span {a}))) ?_ hbq
    exact Ideal.minimalPrimes_eq_comap (I := span {a}) ▸ Set.mem_image_of_mem _ hq
  exact ENat.add_right_injective_of_ne_top hfin h.symm

/-- In a ring of dimension at most two, the intersection number of the divisors of `a` and `b` is
finite, and it may be computed in `ℕ` as a sum over all primes of height one: those that do not
contain `a` contribute zero. -/
private lemma toNat_finsum_length_mul_ord [IsNoetherianRing R] [Ring.KrullDimLE 2 R] {a b : R}
    (ha : a ∈ R⁰) (hab : ∀ q : Ideal R, q.IsPrime → q.height = 1 → a ∈ q → b ∉ q) :
    (∑ᶠ (p : PrimeSpectrum R) (_ : p.asIdeal ∈ (span {a}).minimalPrimes),
        Module.length (Localization.AtPrime p.asIdeal) (Localization.AtPrime p.asIdeal ⧸
          (span {a}).map (algebraMap R (Localization.AtPrime p.asIdeal))) *
        Ring.ord (R ⧸ p.asIdeal) (Ideal.Quotient.mk p.asIdeal b)).toNat =
      ∑ᶠ (q : PrimeSpectrum R) (_ : q.asIdeal.height = 1),
        (Ring.ord (Localization.AtPrime q.asIdeal) (algebraMap R _ a)).toNat *
          (Ring.ord (R ⧸ q.asIdeal) (Ideal.Quotient.mk q.asIdeal b)).toNat := by
  have hmin := forall_mem_minimalPrimes_notMem_of_mem_nonZeroDivisors ha
  have hfin := finite_setOf_height_eq_one_and_mem hmin
  have hset : {p : PrimeSpectrum R | p.asIdeal ∈ (span {a}).minimalPrimes} =
      {q | q.asIdeal.height = 1 ∧ a ∈ q.asIdeal} := Set.ext fun q ↦
    ⟨fun h ↦ ⟨height_eq_one_of_mem_minimalPrimes_span_singleton hmin h,
      h.le (Ideal.mem_span_singleton_self a)⟩,
      fun h ↦ mem_minimalPrimes_span_singleton_of_height_eq_one hmin h.2 h.1⟩
  have hord (p : PrimeSpectrum R) : Module.length (Localization.AtPrime p.asIdeal)
      (Localization.AtPrime p.asIdeal ⧸
        (span {a}).map (algebraMap R (Localization.AtPrime p.asIdeal))) =
      Ring.ord (Localization.AtPrime p.asIdeal) (algebraMap R _ a) := by
    rw [Ideal.map_span, Set.image_singleton, Ring.ord]
  simp_rw [hord]
  refine (congrArg ENat.toNat ((finsum_mem_congr hset fun _ _ ↦ rfl).trans
    (finsum_mem_eq_finite_toFinset_sum _ hfin))).trans ?_
  rw [ENat.toNat_sum]
  · simp_rw [ENat.toNat_mul]
    rw [← finsum_mem_eq_finite_toFinset_sum _ hfin]
    refine finsum_congr fun q ↦ ?_
    by_cases haq : a ∈ q.asIdeal
    · simp [haq]
    · simp [haq, Ring.ord_of_isUnit
        (IsLocalization.map_units (M := q.asIdeal.primeCompl) (Localization.AtPrime q.asIdeal)
          ⟨a, haq⟩)]
  intro q hq
  obtain ⟨h1, haq⟩ := hfin.mem_toFinset.mp hq
  have : Ring.KrullDimLE 1 (Localization.AtPrime q.asIdeal) := by
    rw [Ring.krullDimLE_iff, IsLocalization.AtPrime.ringKrullDim_eq_height q.asIdeal, h1]
    norm_cast
  have : Ring.KrullDimLE 1 (R ⧸ q.asIdeal) := krullDimLE_quotient_of_one_le_height h1.ge
  refine WithTop.mul_ne_top (Ring.ord_ne_top ?_) (Ring.ord_ne_top ?_)
  · exact IsLocalization.map_nonZeroDivisors_le q.asIdeal.primeCompl _
      (Submonoid.mem_map_of_mem _ ha)
  · exact mem_nonZeroDivisors_of_ne_zero
      (Ideal.Quotient.eq_zero_iff_mem.not.mpr (hab _ q.isPrime h1 haq))

/-- **Commutativity of the intersection of two principal divisors, over the primes of height one.**
Let `R` be a Noetherian ring of dimension at most two, and `a` and `b` non-zero-divisors of `R` that
no prime of height one contains simultaneously. Then
`Σ_q ord_{R_q}(a) · ord_{R/q}(b) = Σ_q ord_{R_q}(b) · ord_{R/q}(a)`,
the sums running over the primes `q` of height one. This is `TauCeti.finsum_length_mul_ord_comm` in
`ℕ`: all orders at the primes that contribute are finite. -/
theorem finsum_toNat_ord_localization_mul_toNat_ord_quotient_comm [IsNoetherianRing R]
    [Ring.KrullDimLE 2 R] {a b : R} (ha : a ∈ R⁰) (hb : b ∈ R⁰)
    (hab : ∀ q : Ideal R, q.IsPrime → q.height = 1 → a ∈ q → b ∉ q) :
    ∑ᶠ (q : PrimeSpectrum R) (_ : q.asIdeal.height = 1),
        (Ring.ord (Localization.AtPrime q.asIdeal) (algebraMap R _ a)).toNat *
          (Ring.ord (R ⧸ q.asIdeal) (Ideal.Quotient.mk q.asIdeal b)).toNat =
      ∑ᶠ (q : PrimeSpectrum R) (_ : q.asIdeal.height = 1),
        (Ring.ord (Localization.AtPrime q.asIdeal) (algebraMap R _ b)).toNat *
          (Ring.ord (R ⧸ q.asIdeal) (Ideal.Quotient.mk q.asIdeal a)).toNat := by
  have hdim {c : R} (hc : c ∈ R⁰) : Ring.KrullDimLE 1 (R ⧸ span {c}) :=
    krullDimLE_quotient_of_one_le_height (one_le_height_span_singleton_of_mem_nonZeroDivisors hc)
  have := hdim ha
  have := hdim hb
  rw [← toNat_finsum_length_mul_ord ha hab,
    ← toNat_finsum_length_mul_ord hb fun q hq h1 hbq haq ↦ hab q hq h1 haq hbq,
    finsum_length_mul_ord_comm ha hb fun p hp ↦ hab p hp.isPrime
      (height_eq_one_of_mem_minimalPrimes_span_singleton
        (forall_mem_minimalPrimes_notMem_of_mem_nonZeroDivisors ha) hp)
      (hp.le (Ideal.mem_span_singleton_self a))]

end TauCeti
