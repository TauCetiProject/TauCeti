/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MarkedIdeal.NormalizedOrder
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Basic.ENNReal.Inv
import TauCeti.Algebra.BigOperators.Associated
import TauCeti.Data.ENat.ENNReal
import TauCeti.RingTheory.Ideal.Order.Multiplicity

/-!
# Residual presentations

Let `(h i)` be a finite family in a commutative ring `R` with common mark `d`, together with
finitely many boundary equations `x H`. Its normalized order `μ`, exceptional orders `μ_H` and
residual order `ν = μ - ∑_H μ_H` are those of `TauCeti.normalizedOrder`,
`TauCeti.exceptionalOrder` and `TauCeti.residualOrder`. Bierstone and Milman factor out of the
family the *exceptional monomial* `M = ∏_H x H ^ e_H` (`TauCeti.exceptionalMonomial`), where
the exceptional exponent `e_H` (`TauCeti.exceptionalExponent`) equals `d * μ_H` when `x H` has
finite multiplicity in some member of the family, writing `h i = M * g i`, and replace the
family by its *residual presentation*: the pairs `(g i, d * ν)` together with the guard
`(M, d * (1 - ν))`, where `ν` is the residual order at the distinguished point `a`.

When `ν` is finite, `n = d * ν` is a natural number, and the residual presentation is the
weighted family on `Option ι` given by `TauCeti.residualPresentation M g` with marks
`TauCeti.residualMarks d n`: the pairs `(g i, n)` and `(M, d - n)`, with truncated subtraction.
Pairs of mark zero impose no condition, so this one family covers the cases of the construction:
for `ν ≥ 1` the guard is discarded, for `ν = 0` only the pair `(M, d)` remains, and for
`0 < ν < 1` both kinds of pair occur.

The results hold at primes whose local ring has an associated graded ring without zero divisors,
for instance primes with regular localization, provided every boundary equation lying in such a
prime has order one there, as the equation of a smooth hypersurface through the point does.

## Main results

* `TauCeti.exceptionalMonomial_dvd`: if the boundary equations are left-regular prime elements,
  none dividing another, the exceptional monomial divides every member of the family.
* `TauCeti.orderAt_span_singleton_exceptionalMonomial`: the order of `M` at `p` is the sum of
  the exceptional exponents `e_H` along the boundary equations lying in `p`, where `e_H` equals
  `d * μ_H` when `x H` has finite multiplicity in some member of the family.
* `TauCeti.residualOrder_eq_normalizedOrder`: if `h i = M * g i`, the residual order of `h` is the
  normalized order of `g`, at every such prime.
* `TauCeti.one_le_normalizedOrder_residualPresentation_iff`: a prime `p` lies in the cosupport
  of the residual presentation exactly when `ν(a) ≤ ν(p)` and the boundary equations lying in `p`
  carry exceptional exponents summing to at least `d - n`.
* `TauCeti.normalizedOrder_residualPresentation_eq_one`: at a point `a` of the cosupport of
  `(h, d)` with `0 < ν(a) < ∞`, the residual presentation has normalized order `1`.

## References

* E. Bierstone and P. D. Milman, *Canonical desingularization in characteristic zero by blowing
  up the maximum strata of a local invariant*, Invent. Math. 128 (1997), Construction 4.23
  (p. 247) and Proposition 4.24.
-/

public section

open scoped ENNReal NNReal

open Ideal

namespace TauCeti

variable {R ι κ : Type*}

/-! ### The exceptional monomial -/

section ExceptionalMonomial

variable [CommRing R] [Fintype κ] {h : ι → R} {x : κ → R} {p : PrimeSpectrum R}

/-- The exceptional monomial `∏_H x H ^ e_H` of the family `h` with boundary equations `x`, where
`e_H` is the exceptional exponent of `h` along `x H`. For a common nonzero mark `d`,
`e_H = d * μ_H` whenever `x H` has finite multiplicity in some member of the family
(`TauCeti.natCast_exceptionalExponent_eq_mul_exceptionalOrder`). -/
noncomputable def exceptionalMonomial (h : ι → R) (x : κ → R) : R :=
  ∏ H, x H ^ exceptionalExponent h (x H)

/-- The defining formula of the exceptional monomial. -/
theorem exceptionalMonomial_def (h : ι → R) (x : κ → R) :
    exceptionalMonomial h x = ∏ H, x H ^ exceptionalExponent h (x H) := (rfl)

/-- If the boundary equations are left-regular prime elements, none dividing another, the
exceptional monomial divides every member of the family. -/
theorem exceptionalMonomial_dvd (hprime : ∀ H, Prime (x H)) (hreg : ∀ H, IsLeftRegular (x H))
    (hndvd : Pairwise fun H K ↦ ¬ x H ∣ x K) (i : ι) : exceptionalMonomial h x ∣ h i :=
  Finset.prod_pow_dvd_of_pairwise_not_dvd (fun H _ ↦ hprime H) (fun H _ ↦ hreg H)
    (hndvd.set_pairwise _) fun _ _ ↦ pow_exceptionalExponent_dvd i

/-- At a prime whose local ring has an associated graded ring without zero divisors, if each
boundary equation lying in `p` has order one there, the order of the exceptional monomial at `p`
is the sum of the exceptional exponents along the boundary equations lying in `p`. -/
theorem orderAt_span_singleton_exceptionalMonomial [DecidablePred fun H ↦ x H ∈ p.asIdeal]
    [NoZeroDivisors (IsLocalRing.maximalIdeal (Localization.AtPrime p.asIdeal)).AssociatedGraded]
    (hx : ∀ H, x H ∈ p.asIdeal → (span {x H}).orderAt p = 1) :
    (span {exceptionalMonomial h x}).orderAt p =
      ∑ H with x H ∈ p.asIdeal, (exceptionalExponent h (x H) : ℕ∞) := by
  rw [exceptionalMonomial_def]
  exact orderAt_span_singleton_prod_pow _ _ _ fun H _ ↦ hx H

end ExceptionalMonomial

/-! ### The residual order as a normalized order -/

section ResidualOrder

variable [CommRing R] [Fintype κ] {h g : ι → R} {x : κ → R} {p : PrimeSpectrum R}

/-- If `h i = M * g i` for the exceptional monomial `M`, the normalized order of `h` is that of `g`
plus `ord_p (M) / d`. -/
private theorem normalizedOrder_eq_orderAt_exceptionalMonomial_div_add
    [NoZeroDivisors (IsLocalRing.maximalIdeal (Localization.AtPrime p.asIdeal)).AssociatedGraded]
    (hg : ∀ i, h i = exceptionalMonomial h x * g i) (d : ℚ≥0) :
    normalizedOrder h (fun _ ↦ d) p =
      ((span {exceptionalMonomial h x}).orderAt p : ℝ≥0∞) / (d : ℝ≥0) +
        normalizedOrder g (fun _ ↦ d) p := by
  rw [← normalizedOrder_smul]
  exact congrArg (normalizedOrder · _ p) (funext hg)

/-- At a prime whose local ring has an associated graded ring without zero divisors, for instance
a prime with regular localization, at which each boundary equation lying in `p` has order one: if
`h i = M * g i` for the exceptional monomial `M`, the residual order `ν(p)` of the family `h` with
common mark `d` is the normalized order of the family `g` with the same mark. -/
theorem residualOrder_eq_normalizedOrder
    [NoZeroDivisors (IsLocalRing.maximalIdeal (Localization.AtPrime p.asIdeal)).AssociatedGraded]
    (hx : ∀ H, x H ∈ p.asIdeal → (span {x H}).orderAt p = 1)
    (hg : ∀ i, h i = exceptionalMonomial h x * g i) (d : ℚ≥0) :
    residualOrder h (fun _ ↦ d) x p = normalizedOrder g (fun _ ↦ d) p := by
  classical
  rcases eq_or_ne d 0 with rfl | hd
  · have htop (f : ι → R) : normalizedOrder f (fun _ ↦ (0 : ℚ≥0)) p = ⊤ :=
      normalizedOrder_eq_top_iff.2 fun _ hi ↦ (hi rfl).elim
    rw [residualOrder_of_eq_top (htop h), htop g]
  have hsplit := normalizedOrder_eq_orderAt_exceptionalMonomial_div_add (p := p) hg d
  rw [orderAt_span_singleton_exceptionalMonomial hx] at hsplit
  have hMfin : ((∑ H with x H ∈ p.asIdeal, (exceptionalExponent h (x H) : ℕ∞) : ℕ∞) : ℝ≥0∞) /
      (d : ℝ≥0) ≠ ⊤ :=
    ENNReal.div_ne_top (by simp) (by simpa)
  by_cases hμ : normalizedOrder h (fun _ ↦ d) p = ⊤
  · rw [residualOrder_of_eq_top hμ]
    rw [hsplit, ENNReal.add_eq_top] at hμ
    exact (hμ.resolve_left hMfin).symm
  · -- Some member has finite order at `p`, so every boundary equation in `p` has finite
    -- multiplicity in it, and the exceptional orders are the exceptional exponents over `d`.
    obtain ⟨i, hi⟩ : ∃ i, (span {h i}).orderAt p ≠ ⊤ := by
      by_contra! H
      exact hμ (normalizedOrder_eq_top_iff.2 fun i _ ↦ H i)
    have hsum : ∑ H with x H ∈ p.asIdeal, exceptionalOrder h (fun _ ↦ d) (x H) =
        ((∑ H with x H ∈ p.asIdeal, (exceptionalExponent h (x H) : ℕ∞) : ℕ∞) : ℝ≥0∞) /
          (d : ℝ≥0) := by
      rw [ENat.toENNReal_sum, ENNReal.sum_div]
      refine Finset.sum_congr rfl fun H hH ↦ ?_
      have hfin : emultiplicity (x H) (h i) ≠ ⊤ := ne_top_of_le_ne_top hi
        (emultiplicity_le_orderAt_span_singleton (Finset.mem_filter.1 hH).2 _)
      rw [ENNReal.eq_div_iff (by simpa) (by simp), ENat.toENNReal_coe,
        natCast_exceptionalExponent_eq_mul_exceptionalOrder hd hfin]
    rw [residualOrder_of_ne_top hμ, hsplit, hsum, ENNReal.add_sub_cancel_left hMfin]

/-- Under the hypotheses of `TauCeti.residualOrder_eq_normalizedOrder`, for a nonzero integral
common mark `d`, `d` times the residual order of `h` at `p` is the order at `p` of the ideal
generated by `g`. -/
theorem natCast_mul_residualOrder_eq_orderAt_span_range
    [NoZeroDivisors (IsLocalRing.maximalIdeal (Localization.AtPrime p.asIdeal)).AssociatedGraded]
    (hx : ∀ H, x H ∈ p.asIdeal → (span {x H}).orderAt p = 1)
    (hg : ∀ i, h i = exceptionalMonomial h x * g i) {d : ℕ} (hd : d ≠ 0) :
    (d : ℝ≥0∞) * residualOrder h (fun _ ↦ (d : ℚ≥0)) x p = (span (Set.range g)).orderAt p := by
  rw [residualOrder_eq_normalizedOrder hx hg, normalizedOrder_const (by simpa using hd)]
  simpa using ENNReal.mul_div_cancel (a := (d : ℝ≥0∞)) (by simpa using hd) (by simp)

/-- Under the hypotheses of `TauCeti.residualOrder_eq_normalizedOrder`, the normalized order of
the family `h` with common mark `d` is the sum of the exceptional exponents along the boundary
equations lying in `p`, divided by `d`, plus the residual order. -/
theorem normalizedOrder_eq_sum_exceptionalExponent_div_add_residualOrder
    [DecidablePred fun H ↦ x H ∈ p.asIdeal]
    [NoZeroDivisors (IsLocalRing.maximalIdeal (Localization.AtPrime p.asIdeal)).AssociatedGraded]
    (hx : ∀ H, x H ∈ p.asIdeal → (span {x H}).orderAt p = 1)
    (hg : ∀ i, h i = exceptionalMonomial h x * g i) (d : ℚ≥0) :
    normalizedOrder h (fun _ ↦ d) p =
      (∑ H with x H ∈ p.asIdeal, exceptionalExponent h (x H) : ℝ≥0∞) / (d : ℝ≥0) +
        residualOrder h (fun _ ↦ d) x p := by
  rw [normalizedOrder_eq_orderAt_exceptionalMonomial_div_add hg d,
    residualOrder_eq_normalizedOrder hx hg d, orderAt_span_singleton_exceptionalMonomial hx]
  simp

end ResidualOrder

/-! ### The residual presentation -/

section ResidualPresentation

/-- The members of the residual presentation: the guard `M` at `none` and the residual family
`g` at `some i`. -/
def residualPresentation (M : R) (g : ι → R) : Option ι → R :=
  fun o ↦ o.elim M g

/-- The marks of the residual presentation with common mark `d` and `n = d * ν`: the guard
carries the mark `d - n`, truncated at zero, and every member of the residual family the mark
`n`. -/
def residualMarks (d n : ℕ) : Option ι → ℚ≥0 :=
  fun o ↦ o.elim ((d - n : ℕ) : ℚ≥0) fun _ ↦ (n : ℚ≥0)

variable {M : R} {g : ι → R} {d n : ℕ}

@[simp]
theorem residualPresentation_none : residualPresentation M g none = M := (rfl)

@[simp]
theorem residualPresentation_some (i : ι) : residualPresentation M g (some i) = g i := (rfl)

@[simp]
theorem residualMarks_none : residualMarks (ι := ι) d n none = ((d - n : ℕ) : ℚ≥0) := (rfl)

@[simp]
theorem residualMarks_some (i : ι) : residualMarks d n (some i) = (n : ℚ≥0) := (rfl)

variable [CommRing R]

/-- A prime lies in the cosupport of the residual presentation exactly when every member of the
residual family has order at least `n` there, and the guard `M` has order at least `d - n`. Pairs
of mark zero impose no condition. -/
theorem one_le_normalizedOrder_residualPresentation_iff_orderAt {p : PrimeSpectrum R} :
    1 ≤ normalizedOrder (residualPresentation M g) (residualMarks d n) p ↔
      (n : ℕ∞) ≤ (span (Set.range g)).orderAt p ∧
        ((d - n : ℕ) : ℕ∞) ≤ (span {M}).orderAt p := by
  rw [one_le_normalizedOrder_iff, Option.forall, orderAt_span_range, le_iInf_iff, and_comm]
  refine and_congr ?_ ?_ <;> simp only [residualPresentation_none, residualPresentation_some,
    residualMarks_none, residualMarks_some, NNRat.cast_natCast, ENNReal.coe_natCast,
    ENat.natCast_le_toENNReal]
  · exact forall_congr' fun i ↦ ⟨fun h ↦ (eq_or_ne n 0).elim (fun hn ↦ by simp [hn]) fun hn ↦
      h (by simpa using hn), fun h _ ↦ h⟩
  · exact ⟨fun h ↦ (eq_or_ne (d - n) 0).elim (fun hn ↦ by simp [hn]) fun hn ↦
      h (by exact_mod_cast hn), fun h _ ↦ h⟩

variable [Fintype κ] {h : ι → R} {x : κ → R} {a p : PrimeSpectrum R}

/-- At a prime `p` whose local ring has an associated graded ring without zero divisors, at which
each boundary equation lying in `p` has order one, let `h i = M * g i` for the exceptional
monomial `M` and let `n = d * ν(a)` for the residual order `ν(a)` of the family `h` with common
mark `d` at a point `a`. Then `p` lies in the cosupport of the residual presentation exactly when
`ν(a) ≤ ν(p)` and the exceptional exponents along the boundary equations lying in `p` sum to at
least `d - n`. -/
theorem one_le_normalizedOrder_residualPresentation_iff [DecidablePred fun H ↦ x H ∈ p.asIdeal]
    [NoZeroDivisors (IsLocalRing.maximalIdeal (Localization.AtPrime p.asIdeal)).AssociatedGraded]
    (hx : ∀ H, x H ∈ p.asIdeal → (span {x H}).orderAt p = 1)
    (hg : ∀ i, h i = exceptionalMonomial h x * g i)
    (hn : (n : ℝ≥0∞) = d * residualOrder h (fun _ ↦ (d : ℚ≥0)) x a) :
    1 ≤ normalizedOrder (residualPresentation (exceptionalMonomial h x) g) (residualMarks d n) p ↔
      residualOrder h (fun _ ↦ (d : ℚ≥0)) x a ≤ residualOrder h (fun _ ↦ (d : ℚ≥0)) x p ∧
        d - n ≤ ∑ H with x H ∈ p.asIdeal, exceptionalExponent h (x H) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · -- With mark zero every pair is discarded, and `n = 0`.
    obtain rfl : n = 0 := by simpa using hn
    have htop (q : PrimeSpectrum R) : residualOrder h (fun _ ↦ (0 : ℚ≥0)) x q = ⊤ :=
      residualOrder_of_eq_top <| normalizedOrder_eq_top_iff.2 fun _ hi ↦ (hi rfl).elim
    simp [one_le_normalizedOrder_iff, Option.forall, htop]
  rw [one_le_normalizedOrder_residualPresentation_iff_orderAt,
    orderAt_span_singleton_exceptionalMonomial hx]
  refine and_congr ?_ (by norm_cast)
  rw [← ENat.toENNReal_le, ENat.toENNReal_coe, hn,
    ← natCast_mul_residualOrder_eq_orderAt_span_range hx hg hd.ne',
    ENNReal.mul_le_mul_iff_right (by simpa using hd.ne') (by simp)]

/-- At a point `a` of the cosupport of the family `h` with common mark `d`, under the hypotheses
of `TauCeti.one_le_normalizedOrder_residualPresentation_iff` at `a`, if the residual order `ν(a)`
is positive and finite, with `n = d * ν(a)`, the residual presentation has normalized order `1`
at `a`. -/
theorem normalizedOrder_residualPresentation_eq_one
    [NoZeroDivisors (IsLocalRing.maximalIdeal (Localization.AtPrime a.asIdeal)).AssociatedGraded]
    (hx : ∀ H, x H ∈ a.asIdeal → (span {x H}).orderAt a = 1)
    (hg : ∀ i, h i = exceptionalMonomial h x * g i)
    (hn : (n : ℝ≥0∞) = d * residualOrder h (fun _ ↦ (d : ℚ≥0)) x a) (hn0 : n ≠ 0)
    (ha : 1 ≤ normalizedOrder h (fun _ ↦ (d : ℚ≥0)) a) :
    normalizedOrder (residualPresentation (exceptionalMonomial h x) g) (residualMarks d n) a =
      1 := by
  classical
  -- The mark `d` is positive, since `n = d * ν(a)` is.
  have hd : d ≠ 0 := fun hd ↦ hn0 (by simpa [hd] using hn)
  have hd0 : (d : ℝ≥0∞) ≠ 0 := by simpa using hd
  -- `n` is the order of the residual family at `a`.
  have hgn : (span (Set.range g)).orderAt a = n := by
    exact_mod_cast (hn.trans (natCast_mul_residualOrder_eq_orderAt_span_range hx hg hd)).symm
  refine le_antisymm ?_ ((one_le_normalizedOrder_residualPresentation_iff hx hg hn).2
    ⟨le_rfl, ?_⟩)
  · -- Every member `g i` of mark `n` bounds the normalized order `c` by `c * n ≤ ord_a (g i)`.
    have hc : normalizedOrder (residualPresentation (exceptionalMonomial h x) g)
        (residualMarks d n) a * n ≤ ((span (Set.range g)).orderAt a : ℝ≥0∞) := by
      rw [orderAt_span_range, ENat.toENNReal_iInf]
      exact le_iInf fun i ↦ by
        simpa using (le_normalizedOrder_iff (h := residualPresentation (exceptionalMonomial h x) g)
          (μ := residualMarks d n) (p := a)).1 le_rfl (some i) (by simpa using hn0)
    rwa [hgn, ENat.toENNReal_coe, ← ENNReal.le_div_iff_mul_le (by simpa using hn0) (by simp),
      ENNReal.div_self (by simpa using hn0) (by simp)] at hc
  · -- Since `1 ≤ μ(a) = (∑ e_H) / d + ν(a)` and `d * ν(a) = n`, the exponents sum to `d - n`.
    rw [normalizedOrder_eq_sum_exceptionalExponent_div_add_residualOrder hx hg] at ha
    have hle := mul_le_mul_right ha (d : ℝ≥0∞)
    rw [mul_one, mul_add, ← hn] at hle
    have : d ≤ ∑ H with x H ∈ a.asIdeal, exceptionalExponent h (x H) + n := by
      simpa [ENNReal.mul_div_cancel hd0, ← Nat.cast_sum, ← Nat.cast_add] using hle
    omega

end ResidualPresentation

end TauCeti
