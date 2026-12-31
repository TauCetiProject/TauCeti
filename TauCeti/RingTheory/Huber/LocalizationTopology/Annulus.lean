/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.LocalizationTopology.Basic

/-!
# The presentation of an annulus as a rational subset

Let `f, g` be elements of a commutative semiring `A` and `a, b, a', b'` natural numbers. The locus
`|f ^ b| ≤ |g ^ a|`, `|g ^ a'| ≤ |f ^ b'|` where neither `f` nor `g` vanishes is an annulus. If `a`
and `b'` are positive, it is the rational subset given over a common denominator by the conditions
`|t| ≤ |s₀| ≠ 0` for `t ∈ T`, where

```text
T = {f ^ (b + b'), g ^ (a + a')},      s₀ = g ^ a f ^ b'.
```

For `a / b` and `a' / b'` in lowest terms, this is
`TauCeti.ValuationSpectrum.rationalSubset_annulusNumerators`.

This file contains the facts on `T` and `s₀` which hold for all `f` and `g`, and for all exponents
unless a hypothesis says otherwise. The windows of the
Fargues–Fontaine curve are the case `f = [ϖ]` and `g = p`, or `g = π` in the ramified case, in rings
of Witt vectors; the subintervals of an interval ring are the case of its elements `[ϖ]` and `π`.

## Main definitions

* `TauCeti.Huber.annulusNumerators`, `TauCeti.Huber.annulusDenominator`: the numerators `T` and the
  denominator `s₀`.

## Main results

* `TauCeti.Huber.pow_mul_divBy_annulusDenominator_left`,
  `TauCeti.Huber.pow_mul_divBy_annulusDenominator_right`: the two fractions `t / s₀` are
  `f ^ b / g ^ a` and `g ^ a' / f ^ b'`; `TauCeti.Huber.divBy_annulusDenominator_left_eq` and
  `TauCeti.Huber.divBy_annulusDenominator_right_eq`: these equations determine them.
* `TauCeti.Huber.PairOfDefinition.isOpen_span_annulusNumerators`: if `(g, f)` is an open ideal of a
  Huber ring, then the numerators span an open ideal;
  `TauCeti.Huber.PairOfDefinition.span_annulusNumerators_mem_nhds_zero` is the same for
  neighbourhoods of zero.
* `TauCeti.Huber.PairOfDefinition.hasDenominatorPower_annulusNumerators`: if `(g, f)` is a
  neighbourhood of zero, then the presentation satisfies the standing hypothesis of the localisation
  topology.
-/

public section

namespace TauCeti.Huber

open TauCeti.Localization Topology

section Semiring

variable {A : Type*} [CommSemiring A]

/-- **The numerators `{f ^ (b + b'), g ^ (a + a')}`** of the annulus `|f ^ b| ≤ |g ^ a|`,
`|g ^ a'| ≤ |f ^ b'|`. Over `annulusDenominator f g a b' = g ^ a f ^ b'` they give the fractions
`f ^ b / g ^ a` and `g ^ a' / f ^ b'`. -/
noncomputable def annulusNumerators (f g : A) (a b a' b' : ℕ) : Finset A :=
  open scoped Classical in {f ^ (b + b'), g ^ (a + a')}

/-- **The denominator `g ^ a f ^ b'`** of the annulus `|f ^ b| ≤ |g ^ a|`, `|g ^ a'| ≤ |f ^ b'|`. -/
def annulusDenominator (f g : A) (a b' : ℕ) : A :=
  g ^ a * f ^ b'

variable {f g : A} {a b a' b' : ℕ}

/-- The numerators of an annulus are `f ^ (b + b')` and `g ^ (a + a')`. -/
@[simp]
theorem mem_annulusNumerators_iff {t : A} :
    t ∈ annulusNumerators f g a b a' b' ↔ t = f ^ (b + b') ∨ t = g ^ (a + a') := by
  simp [annulusNumerators]

/-- The denominator of an annulus is `g ^ a f ^ b'`. -/
theorem annulusDenominator_def : annulusDenominator f g a b' = g ^ a * f ^ b' :=
  (rfl)

section Fractions

variable (S : Type*) [CommSemiring S] [Algebra A S]

variable (f g a) in
/-- Inverting the denominator `g ^ a f ^ b'` inverts `f`, if `b' ≠ 0`. -/
theorem isUnit_algebraMap_left_of_away_annulusDenominator
    [IsLocalization.Away (annulusDenominator f g a b') S] (hb' : b' ≠ 0) :
    IsUnit (algebraMap A S f) :=
  IsLocalization.Away.isUnit_of_dvd (annulusDenominator f g a b')
    ((dvd_pow_self _ hb').mul_left _)

variable (f g b') in
/-- Inverting the denominator `g ^ a f ^ b'` inverts `g`, if `a ≠ 0`. -/
theorem isUnit_algebraMap_right_of_away_annulusDenominator
    [IsLocalization.Away (annulusDenominator f g a b') S] (ha : a ≠ 0) :
    IsUnit (algebraMap A S g) :=
  IsLocalization.Away.isUnit_of_dvd (annulusDenominator f g a b')
    ((dvd_pow_self _ ha).mul_right _)

variable [IsLocalization.Away (annulusDenominator f g a b') S]

/-- The first fraction of the presentation is `f ^ b / g ^ a`. -/
@[simp]
theorem pow_mul_divBy_annulusDenominator_left :
    algebraMap A S g ^ a * (divBy (f ^ (b + b')) (annulusDenominator f g a b') : S) =
      algebraMap A S f ^ b := by
  have h : g ^ a * f ^ (b + b') = annulusDenominator f g a b' * f ^ b := by
    rw [annulusDenominator_def]; ring
  rw [← map_pow, ← divBy_mul, h, divBy_mul_cancel_left, map_pow]

/-- The second fraction of the presentation is `g ^ a' / f ^ b'`. -/
@[simp]
theorem pow_mul_divBy_annulusDenominator_right :
    algebraMap A S f ^ b' * (divBy (g ^ (a + a')) (annulusDenominator f g a b') : S) =
      algebraMap A S g ^ a' := by
  have h : f ^ b' * g ^ (a + a') = annulusDenominator f g a b' * g ^ a' := by
    rw [annulusDenominator_def]; ring
  rw [← map_pow, ← divBy_mul, h, divBy_mul_cancel_left, map_pow]

variable {S} {x : S}

/-- The first fraction of the presentation is determined by the equation `g ^ a x = f ^ b`. -/
theorem divBy_annulusDenominator_left_eq (h : algebraMap A S g ^ a * x = algebraMap A S f ^ b) :
    divBy (f ^ (b + b')) (annulusDenominator f g a b') = x := by
  have hg : IsUnit (algebraMap A S g ^ a) := by
    rw [← map_pow]
    exact IsLocalization.Away.isUnit_of_dvd (annulusDenominator f g a b') (dvd_mul_right _ _)
  exact hg.mul_left_cancel ((pow_mul_divBy_annulusDenominator_left S).trans h.symm)

/-- The second fraction of the presentation is determined by the equation `f ^ b' x = g ^ a'`. -/
theorem divBy_annulusDenominator_right_eq
    (h : algebraMap A S f ^ b' * x = algebraMap A S g ^ a') :
    divBy (g ^ (a + a')) (annulusDenominator f g a b') = x := by
  have hf : IsUnit (algebraMap A S f ^ b') := by
    rw [← map_pow]
    exact IsLocalization.Away.isUnit_of_dvd (annulusDenominator f g a b') (dvd_mul_left _ _)
  exact hf.mul_left_cancel ((pow_mul_divBy_annulusDenominator_right S).trans h.symm)

end Fractions

end Semiring

variable {A : Type*} [CommRing A] [TopologicalSpace A] {f g : A} {a b a' b' : ℕ}

/-- If the ideal `(g, f)` of a Huber ring is a neighbourhood of zero, then so is the ideal spanned
by the numerators of an annulus, which are powers of `f` and `g`. No continuity of addition is
needed. -/
theorem PairOfDefinition.span_annulusNumerators_mem_nhds_zero (P : PairOfDefinition A)
    (h : (Ideal.span {g, f} : Set A) ∈ 𝓝 0) :
    (Ideal.span (annulusNumerators f g a b a' b' : Set A) : Set A) ∈ 𝓝 0 :=
  (P.mem_nhds_zero_iff_le_radical _).2 <| ((P.mem_nhds_zero_iff_le_radical _).1 h).trans <|
    Ideal.radical_le_radical_iff.2 <| Ideal.span_le.2 <| Set.pair_subset
      ⟨a + a', Ideal.subset_span (mem_annulusNumerators_iff.2 (.inr rfl))⟩
      ⟨b + b', Ideal.subset_span (mem_annulusNumerators_iff.2 (.inl rfl))⟩

/-- **The numerators of an annulus span an open ideal** of a Huber ring in which the ideal `(g, f)`
is open. -/
theorem PairOfDefinition.isOpen_span_annulusNumerators [SeparatelyContinuousAdd A]
    (P : PairOfDefinition A) (h : IsOpen (Ideal.span {g, f} : Set A)) :
    IsOpen (Ideal.span (annulusNumerators f g a b a' b' : Set A) : Set A) :=
  (Ideal.span (annulusNumerators f g a b a' b' : Set A)).toAddSubgroup.isOpen_of_mem_nhds
    (P.span_annulusNumerators_mem_nhds_zero (h.mem_nhds (zero_mem _)))

/-- **The presentation of an annulus satisfies the standing hypothesis of the localisation
topology**, for every pair of definition of a Huber ring in which the ideal `(g, f)` is a
neighbourhood of zero. -/
theorem PairOfDefinition.hasDenominatorPower_annulusNumerators [SeparatelyContinuousMul A]
    (P : PairOfDefinition A) (h : (Ideal.span {g, f} : Set A) ∈ 𝓝 0)
    (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away (annulusDenominator f g a b') S] :
    P.HasDenominatorPower (annulusNumerators f g a b a' b') (annulusDenominator f g a b') S :=
  P.hasDenominatorPower_of_span_mem_nhds_zero _ _ _ (P.span_annulusNumerators_mem_nhds_zero h)

end TauCeti.Huber
