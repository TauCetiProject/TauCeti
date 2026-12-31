/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Factors
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.Algebra.Polynomial.Monic
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
import TauCeti.RingTheory.Polynomial.Monic.Normalization
import TauCeti.RingTheory.UniqueFactorizationDomain.NormalizedFactors

/-!
# Degrees of polynomial factors modulo a prime

For an integral polynomial `f` and a prime `p`, `Polynomial.factorDegrees f p` is the multiset of
degrees of the monic irreducible factors of the reduction of `f` modulo `p`. Multiplicities are
retained: a repeated irreducible factor contributes its degree repeatedly.

This file gives the generic polynomial API for the carrier: membership, products, total degree,
and its relationship with irreducibility. Worked examples for `X ^ 5 - X - 1` are in
`TauCeti/FieldTheory/GaloisGroups/FactorDegrees.lean`.

## Main declarations

* `Polynomial.factorDegrees`: the multiset of factor degrees of `f` modulo `p`.
* `Polynomial.factorDegrees_def`: a convenient defining equation for the carrier.
* `Polynomial.mem_factorDegrees_iff`: a number occurs as a factor degree exactly when it is the
  degree of a normalized irreducible factor of the reduction.
* `Polynomial.factorDegrees_mul`: the factor degrees of a product with nonzero reductions are the
  sum of the factor degrees.
* `Polynomial.factorDegrees_eq_map_natDegree_of_map_eq_prod`: compute the factor degrees from any
  factorization of the reduction into irreducibles.
* `Polynomial.factorDegrees_integralNormalization`: at a prime not dividing the leading
  coefficient, a polynomial and its integral normalization have the same factor degrees.
* `Polynomial.sum_factorDegrees_eq_natDegree_map`, `Polynomial.Monic.sum_factorDegrees`: the
  factor degrees sum to the degree after reduction, which is `f.natDegree`
  if `p` avoids the leading coefficient.
* `Polynomial.card_factorDegrees_eq_one_iff`: the reduction is irreducible exactly when `f` has a
  single factor degree, counted with multiplicity.
* `Polynomial.factorDegrees_eq_singleton_iff`: the factor degrees are `{n}` exactly when the
  reduction is irreducible of degree `n`.
* `Polynomial.squarefree_map_of_nodup_factorDegrees`: pairwise distinct factor degrees force the
  reduction to be squarefree.
* `Polynomial.nodup_normalizedFactors_map_of_not_dvd_discr`: at a prime dividing neither the
  leading coefficient nor the discriminant, every irreducible factor of the reduction occurs once,
  so the factor degrees are the degrees of the distinct factors.
* `Polynomial.count_one_factorDegrees_eq_card_roots`, `Polynomial.count_one_factorDegrees_le`: at
  such a prime the number of linear factors is the number of distinct roots of the reduction in
  `ZMod p`, hence at most `p`.

Away from such primes nothing of this kind holds: a factor of the reduction can repeat, and when
`p` divides the leading coefficient the degree drops. Worked instances of both are in
`TauCeti/FieldTheory/GaloisGroups/FactorDegrees.lean`.

## References

* D. A. Marcus, *Number Fields*, 2nd edition, Springer 2018, Chapter 4.
* J. Neukirch, *Algebraic Number Theory*, Springer 1999, Chapter I, §8.
-/

public section
noncomputable section

open UniqueFactorizationMonoid

namespace Polynomial

/-- The multiset of degrees of the monic irreducible factors of the reduction of an integral
polynomial modulo a prime. Repeated factors occur with their multiplicities. -/
noncomputable def factorDegrees (f : ℤ[X]) (p : ℕ) [Fact p.Prime] :
    Multiset ℕ :=
  Multiset.map Polynomial.natDegree
    (normalizedFactors (f.map (Int.castRingHom (ZMod p))))

/-- A convenient defining equation for `Polynomial.factorDegrees`. -/
theorem factorDegrees_def (f : ℤ[X]) (p : ℕ) [Fact p.Prime] :
    f.factorDegrees p = Multiset.map Polynomial.natDegree
      (normalizedFactors (f.map (Int.castRingHom (ZMod p)))) :=
  (rfl)

/-- A natural number occurs in `f.factorDegrees p` exactly when it is the degree of a normalized
irreducible factor of the reduction of `f` modulo `p`. -/
@[simp]
theorem mem_factorDegrees_iff {f : ℤ[X]} {p d : ℕ} [Fact p.Prime] :
    d ∈ f.factorDegrees p ↔ ∃ q ∈ normalizedFactors (f.map (Int.castRingHom (ZMod p))),
      q.natDegree = d := by
  simp [factorDegrees_def]

/-- Every degree occurring in `f.factorDegrees p` is positive. -/
@[grind →]
theorem pos_of_mem_factorDegrees {f : ℤ[X]} {p d : ℕ} [Fact p.Prime]
    (hd : d ∈ f.factorDegrees p) : 0 < d := by
  obtain ⟨q, hq, rfl⟩ := mem_factorDegrees_iff.mp hd
  exact (irreducible_of_normalized_factor q hq).natDegree_pos

/-- The number of factor degrees is the number of normalized irreducible factors, counted with
multiplicity. -/
@[simp]
theorem card_factorDegrees (f : ℤ[X]) (p : ℕ) [Fact p.Prime] :
    (f.factorDegrees p).card =
      (normalizedFactors (f.map (Int.castRingHom (ZMod p)))).card := by
  simp [factorDegrees_def]

/-- The zero polynomial has no factor degrees. -/
@[simp]
theorem factorDegrees_zero (p : ℕ) [Fact p.Prime] :
    (0 : ℤ[X]).factorDegrees p = 0 := by
  simp [factorDegrees_def]

/-- The constant polynomial one has no factor degrees. -/
@[simp]
theorem factorDegrees_one (p : ℕ) [Fact p.Prime] :
    (1 : ℤ[X]).factorDegrees p = 0 := by
  simp [factorDegrees_def]

/-- Factor degrees turn a product whose reductions are nonzero into multiset addition. -/
theorem factorDegrees_mul (f g : ℤ[X]) (p : ℕ) [Fact p.Prime]
    (hf : f.map (Int.castRingHom (ZMod p)) ≠ 0)
    (hg : g.map (Int.castRingHom (ZMod p)) ≠ 0) :
    (f * g).factorDegrees p = f.factorDegrees p + g.factorDegrees p := by
  simp [factorDegrees_def, normalizedFactors_mul hf hg]

/-- The factor degrees are read off from any factorization of the reduction into irreducibles,
without normalizing the factors first. -/
theorem factorDegrees_eq_map_natDegree_of_map_eq_prod {f : ℤ[X]} {p : ℕ}
    [Fact p.Prime] {s : Multiset (ZMod p)[X]} (hs : ∀ q ∈ s, Irreducible q)
    (hfs : f.map (Int.castRingHom (ZMod p)) = s.prod) :
    f.factorDegrees p = s.map Polynomial.natDegree := by
  rw [factorDegrees_def, hfs, normalizedFactors_prod_eq s hs, Multiset.map_map]
  exact Multiset.map_congr rfl fun q _ ↦ Polynomial.natDegree_normalize

/-- At a prime not dividing the leading coefficient, a polynomial and its integral normalization
have the same factor degrees. -/
theorem factorDegrees_integralNormalization (f : ℤ[X]) (p : ℕ) [Fact p.Prime]
    (hlc : ¬ (p : ℤ) ∣ f.leadingCoeff) :
    f.integralNormalization.factorDegrees p = f.factorDegrees p := by
  have hc : Int.castRingHom (ZMod p) f.leadingCoeff ≠ 0 := by
    simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using hlc
  rw [factorDegrees_def, factorDegrees_def, ← integralNormalization_map _ f hc]
  set g := f.map (Int.castRingHom (ZMod p))
  have hg : g.leadingCoeff ≠ 0 := by rwa [leadingCoeff_map_of_leadingCoeff_ne_zero _ hc]
  rw [normalizedFactors_integralNormalization g hg, Multiset.map_map]
  exact Multiset.map_congr rfl fun q _ ↦ by simp

/-- The sum of the factor degrees is the degree of the polynomial after reduction. -/
@[simp]
theorem sum_factorDegrees_eq_natDegree_map (f : ℤ[X]) (p : ℕ) [Fact p.Prime] :
    (f.factorDegrees p).sum = (f.map (Int.castRingHom (ZMod p))).natDegree := by
  rw [factorDegrees_def]
  exact Polynomial.sum_natDegree_normalizedFactors _

/-- The factor degrees sum to the original degree when the leading coefficient survives. -/
theorem sum_factorDegrees_eq_natDegree {f : ℤ[X]} {p : ℕ} [Fact p.Prime]
    (hlc : ¬ (p : ℤ) ∣ f.leadingCoeff) : (f.factorDegrees p).sum = f.natDegree := by
  rw [sum_factorDegrees_eq_natDegree_map]
  exact natDegree_map_eq_iff.mpr (.inl (by simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using hlc))

/-- For a nonconstant polynomial, a full degree sum ensures the leading coefficient survives. -/
theorem not_dvd_leadingCoeff_of_sum_factorDegrees_eq_natDegree {f : ℤ[X]} {p : ℕ}
    [Fact p.Prime] (hf : f.natDegree ≠ 0) (h : (f.factorDegrees p).sum = f.natDegree) :
    ¬ (p : ℤ) ∣ f.leadingCoeff := by
  rw [sum_factorDegrees_eq_natDegree_map] at h
  simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using (natDegree_map_eq_iff.mp h).resolve_right hf

/-- For a monic polynomial, the degrees of all irreducible factors of its reduction modulo a
prime, counted with multiplicity, sum to the degree of the original polynomial. -/
theorem Monic.sum_factorDegrees {f : ℤ[X]} (hf : f.Monic) (p : ℕ)
    [Fact p.Prime] : (f.factorDegrees p).sum = f.natDegree :=
  sum_factorDegrees_eq_natDegree (hf.not_natCast_dvd_leadingCoeff p)

/-- If the reduction of `f` modulo `p` is irreducible, its only factor degree is its degree. -/
theorem factorDegrees_eq_singleton_of_irreducible (f : ℤ[X]) (p : ℕ)
    [Fact p.Prime] (h : Irreducible (f.map (Int.castRingHom (ZMod p)))) :
    f.factorDegrees p = {(f.map (Int.castRingHom (ZMod p))).natDegree} := by
  rw [factorDegrees_def]
  exact Polynomial.map_natDegree_normalizedFactors_eq_singleton_iff.mpr h

/-- There is exactly one factor degree, counted with multiplicity, if and only if the reduction
is irreducible. -/
theorem card_factorDegrees_eq_one_iff {f : ℤ[X]} {p : ℕ} [Fact p.Prime] :
    (f.factorDegrees p).card = 1 ↔ Irreducible (f.map (Int.castRingHom (ZMod p))) := by
  rw [card_factorDegrees, card_normalizedFactors_eq_one_iff]

/-- The factor degrees of `f` modulo `p` are the singleton `{n}` exactly when the reduction is
irreducible of degree `n`. -/
@[simp]
theorem factorDegrees_eq_singleton_iff {f : ℤ[X]} {p n : ℕ}
    [Fact p.Prime] :
    f.factorDegrees p = {n} ↔
      Irreducible (f.map (Int.castRingHom (ZMod p))) ∧
        (f.map (Int.castRingHom (ZMod p))).natDegree = n := by
  constructor
  · intro h
    refine ⟨card_factorDegrees_eq_one_iff.mp ?_, ?_⟩
    · simp [h]
    · simpa using congrArg Multiset.sum h
  · rintro ⟨hirr, hdeg⟩
    rw [factorDegrees_eq_singleton_of_irreducible f p hirr, hdeg]

/-- When the leading coefficient survives, irreducibility of the reduction is equivalent
to having the original degree as the sole factor degree. -/
theorem factorDegrees_eq_singleton_natDegree_iff {f : ℤ[X]} {p : ℕ} [Fact p.Prime]
    (hlc : ¬ (p : ℤ) ∣ f.leadingCoeff) :
    f.factorDegrees p = {f.natDegree} ↔ Irreducible (f.map (Int.castRingHom (ZMod p))) := by
  rw [factorDegrees_eq_singleton_iff, ← sum_factorDegrees_eq_natDegree_map,
    sum_factorDegrees_eq_natDegree hlc, and_iff_left rfl]

/-- For a monic integral polynomial, having its own degree as sole factor degree is equivalent to
its reduction being irreducible. -/
theorem Monic.factorDegrees_eq_singleton_iff_irreducible {f : ℤ[X]}
    (hf : f.Monic) (p : ℕ) [Fact p.Prime] :
    f.factorDegrees p = {f.natDegree} ↔ Irreducible (f.map (Int.castRingHom (ZMod p))) :=
  factorDegrees_eq_singleton_natDegree_iff (hf.not_natCast_dvd_leadingCoeff p)

/-- Irreducibility modulo a prime preserving the degree implies irreducibility over the
rationals. The content becomes a unit over both fields. -/
theorem irreducible_map_rat_of_irreducible_map_zmod {f : ℤ[X]} (p : ℕ) [Fact p.Prime]
    (hlc : ¬ (p : ℤ) ∣ f.leadingCoeff) (hirr : Irreducible (f.map (Int.castRingHom (ZMod p)))) :
    Irreducible (f.map (Int.castRingHom ℚ)) := by
  have hlead : Int.castRingHom (ZMod p) f.leadingCoeff ≠ 0 := by
    simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using hlc
  rw [f.eq_C_content_mul_primPart, leadingCoeff_mul, leadingCoeff_C, map_mul,
    mul_ne_zero_iff] at hlead
  have hc : f.content ≠ 0 := fun h0 => hlead.1 (by rw [h0, map_zero])
  rw [f.eq_C_content_mul_primPart, Polynomial.map_mul, map_C,
    irreducible_isUnit_mul (hlead.1.isUnit.map C)] at hirr
  rw [f.eq_C_content_mul_primPart, Polynomial.map_mul, map_C,
    irreducible_isUnit_mul ((show Int.castRingHom ℚ f.content ≠ 0 by simpa).isUnit.map C)]
  exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast f.isPrimitive_primPart).mp
    (f.isPrimitive_primPart.irreducible_of_irreducible_map_of_leadingCoeff_ne_zero hlead.2 hirr)

/-- A nonzero reduction whose irreducible factors have pairwise distinct degrees is squarefree:
no irreducible factor can then occur twice. -/
theorem squarefree_map_of_nodup_factorDegrees {f : ℤ[X]} {p : ℕ}
    [Fact p.Prime] (hf : f.map (Int.castRingHom (ZMod p)) ≠ 0)
    (h : (f.factorDegrees p).Nodup) : Squarefree (f.map (Int.castRingHom (ZMod p))) := by
  rw [factorDegrees_def] at h
  exact (squarefree_iff_nodup_normalizedFactors hf).mpr (h.of_map _)

/-! ### Multiplicity one at primes not dividing the discriminant -/

/-- **Multiplicity one.** If the prime `p` divides neither the leading coefficient nor the
discriminant of `f`, then each normalized irreducible factor of the reduction of `f` modulo `p`
occurs exactly once: the factor degrees are the degrees of the distinct irreducible factors of
the reduction. -/
theorem nodup_normalizedFactors_map_of_not_dvd_discr {f : ℤ[X]} {p : ℕ}
    [Fact p.Prime] (hlc : ¬ (p : ℤ) ∣ f.leadingCoeff) (hd : ¬ (p : ℤ) ∣ f.discr) :
    (normalizedFactors (f.map (Int.castRingHom (ZMod p)))).Nodup := by
  have hsep := (f.separable_map_zmod_iff_not_dvd_discr p hlc).mpr hd
  exact (squarefree_iff_nodup_normalizedFactors hsep.ne_zero).mp hsep.squarefree

/-- If the prime `p` divides neither the leading coefficient nor the discriminant of `f`, the
number of factor degrees equal to `1` is the number of distinct roots of the reduction of `f` in
`ZMod p`. -/
theorem count_one_factorDegrees_eq_card_roots {f : ℤ[X]} {p : ℕ}
    [Fact p.Prime] (hlc : ¬ (p : ℤ) ∣ f.leadingCoeff) (hd : ¬ (p : ℤ) ∣ f.discr) :
    (f.factorDegrees p).count 1 = (f.map (Int.castRingHom (ZMod p))).roots.toFinset.card := by
  have hsep := (f.separable_map_zmod_iff_not_dvd_discr p hlc).mpr hd
  rw [factorDegrees_def, count_one_map_natDegree_normalizedFactors hsep.squarefree]

/-- If the prime `p` divides neither the leading coefficient nor the discriminant of `f`, then at
most `p` factor degrees equal `1`: the reduction is squarefree, so its linear factors are distinct
and each has its own root in `ZMod p`. For instance, no monic integral cubic with odd discriminant
has three linear factors modulo `2`. -/
theorem count_one_factorDegrees_le {f : ℤ[X]} {p : ℕ} [Fact p.Prime]
    (hlc : ¬ (p : ℤ) ∣ f.leadingCoeff) (hd : ¬ (p : ℤ) ∣ f.discr) :
    (f.factorDegrees p).count 1 ≤ p := by
  rw [count_one_factorDegrees_eq_card_roots hlc hd]
  exact (Finset.card_le_univ _).trans (ZMod.card p).le

end Polynomial
