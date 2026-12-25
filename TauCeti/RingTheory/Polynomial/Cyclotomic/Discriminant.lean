/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Adjacency
import TauCeti.Analysis.Complex.ConjugatePairs
import TauCeti.Analysis.RCLike.Polynomial
import TauCeti.NumberTheory.NumberField.Index.Discriminant
import TauCeti.RingTheory.Polynomial.Cyclotomic.Resultant
import TauCeti.RingTheory.RootsOfUnity.Complex.Im

/-!
# Discriminants of cyclotomic polynomials and the sign of their resultants

For the integer cyclotomic polynomials `Φₙ = Polynomial.cyclotomic n ℤ` this file computes the
discriminant, shows that resultants with `Φₙ` are nonnegative for `n ≥ 3`, and with it determines
the sign of the resultant of two cyclotomic polynomials. The conventions are
Mathlib's: for monic `f` with roots `α₁, …, αₙ`, `Polynomial.discr f = ∏_{i<j} (αᵢ - αⱼ)²` and
`Polynomial.resultant f g = ∏ᵢ g(αᵢ)`.

## Main results

* `Polynomial.discr_cyclotomic_eq_numberField_discr`: for every `n`, the discriminant of `Φₙ` is
  the absolute discriminant of the `n`-th cyclotomic field.
* `Polynomial.discr_cyclotomic`: for every `n`,
  `Disc(Φₙ) = (-1)^{φ(n)/2} (n^{φ(n)} / ∏_{p ∣ n} p^{φ(n)/(p-1)})`, an exact quotient.
* `Polynomial.discr_cyclotomic_mul_prod_primeFactors`: for every `n`,
  `Disc(Φₙ) · ∏_{p ∣ n} p^{φ(n)/(p-1)} = (-1)^{φ(n)/2} n^{φ(n)}`.
* `Polynomial.intCast_resultant_cyclotomic`: in a domain containing a primitive `n`-th root of
  unity, `Res(Φₙ, g)` is the product of the values of `g` at the primitive `n`-th roots of unity,
  for every `n`.
* `Polynomial.resultant_cyclotomic_nonneg`: `Res(Φₙ, g) ≥ 0` for `n ≥ 3` and `g ∈ ℤ[X]`.
* `Polynomial.resultant_cyclotomic`: for every pair of orders other than `(2, 1)`,
  `Res(Φₘ, Φₙ) = cycloAdjIndex m n ^ φ(gcd(m, n))`, with sign `+`;
  `Polynomial.resultant_cyclotomic_two_one` gives the exception `Res(Φ₂, Φ₁) = -2`.

The discriminant is reduced to Mathlib's discriminant of the cyclotomic field,
`IsCyclotomicExtension.Rat.discr`: the ring of integers of `ℚ(ζₙ)` is `ℤ[ζₙ]`
(`IsCyclotomicExtension.Rat.adjoin_singleton_eq_top`), so the index formula
`TauCeti.NumberField.IntegralPrimitiveElement.discr_minpoly_eq_index_sq_mul_discr` with index `1`
identifies the field discriminant with the discriminant of the minimal polynomial `Φₙ` of `ζₙ`.
For the resultant, the primitive `n`-th roots of unity, `n ≥ 3`, are not real and come in
complex-conjugate pairs, so `Res(Φₙ, g)` is a product of squared absolute values
(`Complex.prod_eq_ofReal_prod_normSq`). The absolute value of the resultant of two cyclotomic
polynomials is `TauCeti.natAbs_resultant_cyclotomic`; its sign comes from this nonnegativity,
applied to whichever order is at least `3`, using that `Res(f, g) = (-1)^{deg f · deg g} Res(g, f)`
and that `φ(n)` is even for `n ≥ 3`.

## References

* V. V. Prasolov, *Polynomials*, Springer, 2004, §3.3.5, p. 94 (discriminant), and §3.3.6, p. 95
  (resultants).
* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. Res. Inst. Math. Sci. **40**
  (2004), Lemma 4.1, p. 1134 (the absolute value of the resultant of two cyclotomic polynomials).

The proofs are adapted from B. Braams, `lean-POLY` (<https://github.com/bjbraams/lean-POLY>),
file `POLY/Cyclotomic/Discriminant.lean`.
-/

public section

open NumberField

open scoped nonZeroDivisors

namespace Polynomial

/-! ### The discriminant -/

/-- **Polynomial and field discriminant**: the discriminant of `Φₙ` over `ℤ` is the absolute
discriminant of the `n`-th cyclotomic field `K`. For `n = 0`, `Φ₀ = 1` and `K` is `ℚ`. -/
theorem discr_cyclotomic_eq_numberField_discr (n : ℕ) (K : Type*) [Field K]
    [NumberField K] [IsCyclotomicExtension {n} ℚ K] :
    (cyclotomic n ℤ).discr = NumberField.discr K := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hs := IsCyclotomicExtension.isCyclotomicExtension_zero_iff.mp
      ‹IsCyclotomicExtension {0} ℚ K›
    rw [← discr_eq_discr_of_algEquiv ℚ (AlgEquiv.ofBijective (Algebra.ofId ℚ K)
      ⟨(algebraMap ℚ K).injective, hs⟩), Rat.numberField_discr, cyclotomic_zero, ← C_1, discr_C]
  have : NeZero n := ⟨hn⟩
  have hζ := IsCyclotomicExtension.zeta_spec n ℚ K
  -- `ℤ[ζₙ]` is the ring of integers, so `ζₙ` is an integral primitive element of index `1`.
  have h := (TauCeti.NumberField.IntegralPrimitiveElement.ofAdjoinEqTop
    (IsCyclotomicExtension.Rat.adjoin_singleton_eq_top hζ)).discr_minpoly_eq_index_sq_mul_discr
  rw [TauCeti.NumberField.IntegralPrimitiveElement.index_ofAdjoinEqTop,
    TauCeti.NumberField.IntegralPrimitiveElement.coe_ofAdjoinEqTop, hζ.minpoly_toInteger] at h
  simpa using h

/-- **Discriminant of `Φₙ`** (Prasolov, §3.3.5): for every `n`,
`Disc(Φₙ) = (-1)^{φ(n)/2} (n^{φ(n)} / ∏_{p ∣ n} p^{φ(n)/(p-1)})`, the quotient being exact in `ℕ`.
For `n = 0`, `Φ₀ = 1` and both sides are `1`. -/
theorem discr_cyclotomic (n : ℕ) :
    (cyclotomic n ℤ).discr = (-1) ^ (n.totient / 2) *
      ((n ^ n.totient / ∏ p ∈ n.primeFactors, p ^ (n.totient / (p - 1)) : ℕ) : ℤ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [cyclotomic_zero, ← C_1, discr_C]
    simp
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero ((n : ℕ) : ℚ) := ⟨by exact_mod_cast hn.ne'⟩
  -- `CyclotomicField n ℚ` carries two `ℚ`-algebra structures: its own, for which Mathlib proves
  -- `CyclotomicField.isCyclotomicExtension`, and `DivisionRing.toRatAlgebra`, which
  -- `NumberField.discr` uses. Any two `ℚ`-algebra structures agree (`Subsingleton (Algebra ℚ _)`).
  have : @IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) _ _ DivisionRing.toRatAlgebra := by
    convert CyclotomicField.isCyclotomicExtension n ℚ
    exact Subsingleton.elim _ _
  rw [discr_cyclotomic_eq_numberField_discr n (CyclotomicField n ℚ),
    IsCyclotomicExtension.Rat.discr n]
  push_cast
  ring

/-- **Discriminant of `Φₙ`, cleared form** (Prasolov, §3.3.5): for every `n`,
`Disc(Φₙ) · ∏_{p ∣ n} p^{φ(n)/(p-1)} = (-1)^{φ(n)/2} n^{φ(n)}`. -/
theorem discr_cyclotomic_mul_prod_primeFactors (n : ℕ) :
    (cyclotomic n ℤ).discr * ∏ p ∈ n.primeFactors, (p : ℤ) ^ (n.totient / (p - 1)) =
      (-1) ^ (n.totient / 2) * (n : ℤ) ^ n.totient := by
  have hd : ∏ p ∈ n.primeFactors, p ^ (n.totient / (p - 1)) ∣ n ^ n.totient := by
    calc ∏ p ∈ n.primeFactors, p ^ (n.totient / (p - 1))
        ∣ ∏ p ∈ n.primeFactors, p ^ n.totient :=
          Finset.prod_dvd_prod_of_dvd _ _ fun p _ ↦ pow_dvd_pow p (Nat.div_le_self _ _)
      _ = (∏ p ∈ n.primeFactors, p) ^ n.totient := Finset.prod_pow _ _ _
      _ ∣ n ^ n.totient := pow_dvd_pow_of_dvd (Nat.prod_primeFactors_dvd n) _
  rw [discr_cyclotomic, mul_assoc]
  congr 1
  exact_mod_cast Nat.div_mul_cancel hd

/-! ### The sign of resultants -/

/-- In a domain `K` containing a primitive `n`-th root of unity `ζ`, `Res(Φₙ, g)` is the product
of the values of `g` at the primitive `n`-th roots of unity. For `n = 0` both sides are `1`. -/
theorem intCast_resultant_cyclotomic {K : Type*} [CommRing K] [IsDomain K] {ζ : K} {n : ℕ}
    (hζ : IsPrimitiveRoot ζ n) (g : ℤ[X]) :
    ((resultant (cyclotomic n ℤ) g : ℤ) : K) = ∏ μ ∈ primitiveRoots n K, aeval μ g := by
  have hdeg : (cyclotomic n ℤ).natDegree = (cyclotomic n K).natDegree := by
    rw [natDegree_cyclotomic, natDegree_cyclotomic]
  have hsplit : (cyclotomic n K).Splits := by
    rw [cyclotomic_eq_prod_X_sub_primitiveRoots hζ]
    exact Splits.prod fun μ _ ↦ Splits.X_sub_C μ
  -- Map the resultant to `K`, where `Φₙ` stays monic and splits with the primitive roots as roots.
  have hres : ((resultant (cyclotomic n ℤ) g : ℤ) : K) =
      resultant (cyclotomic n K) (g.map (algebraMap ℤ K)) (cyclotomic n K).natDegree
        g.natDegree := by
    rw [← eq_intCast (algebraMap ℤ K), ← resultant_map_map, map_cyclotomic, hdeg]
  have hroots : (cyclotomic n K).roots = (primitiveRoots n K).val := by
    rw [cyclotomic_eq_prod_X_sub_primitiveRoots hζ, roots_prod_X_sub_C]
  rw [hres, resultant_eq_prod_eval _ _ _ natDegree_map_le hsplit, hroots]
  simp [(cyclotomic.monic n K).leadingCoeff, aeval_def, eval₂_eq_eval_map]

/-- **Sign of resultants with `Φₙ`** (Prasolov, §3.3.6, for `g = Φₘ`): for `n ≥ 3` and every
`g ∈ ℤ[X]`, `Res(Φₙ, g) ≥ 0`. The primitive `n`-th roots of unity are not real and come in pairs
of complex conjugates, so the product of the values of `g` at them is a product of squared
absolute values. -/
theorem resultant_cyclotomic_nonneg {n : ℕ} (hn : 2 < n) (g : ℤ[X]) :
    0 ≤ resultant (cyclotomic n ℤ) g := by
  have h := intCast_resultant_cyclotomic (Complex.isPrimitiveRoot_exp n (by omega)) g
  rw [Complex.prod_eq_ofReal_prod_normSq (fun z hz ↦ ?_) (fun z hz ↦ ?_)
    (fun z _ ↦ aeval_conj_int g z)] at h
  · have h' : ((resultant (cyclotomic n ℤ) g : ℤ) : ℝ) =
        ∏ z ∈ primitiveRoots n ℂ with 0 < z.im, Complex.normSq (aeval z g) :=
      Complex.ofReal_injective (by rw [Complex.ofReal_intCast]; exact h)
    exact_mod_cast h' ▸ Finset.prod_nonneg fun z _ ↦ Complex.normSq_nonneg (aeval z g)
  · rw [mem_primitiveRoots (by omega)] at hz ⊢
    exact hz.map_of_injective (starRingEnd ℂ).injective
  · exact ((mem_primitiveRoots (by omega)).1 hz).im_ne_zero hn

/-- The resultant of `Φ₁ = X - 1` and `g` is the value `g(1)`. -/
theorem resultant_cyclotomic_one_left {R : Type*} [CommRing R] (g : R[X]) :
    resultant (cyclotomic 1 R) g = g.eval 1 := by
  have h := resultant_X_sub_C_left g g.natDegree 1 le_rfl
  rw [map_one, ← cyclotomic_one] at h
  nontriviality R
  rwa [natDegree_cyclotomic, Nat.totient_one]

/-- The one pair of orders with a negative resultant: `Res(Φ₂, Φ₁) = Φ₁(-1) = -2`, while
`Res(Φ₁, Φ₂) = Φ₂(1) = 2`. -/
theorem resultant_cyclotomic_two_one : resultant (cyclotomic 2 ℤ) (cyclotomic 1 ℤ) = -2 := by
  rw [resultant_comm, resultant_cyclotomic_one_left, natDegree_cyclotomic, natDegree_cyclotomic]
  norm_num

/-- **Resultants of two cyclotomic polynomials, with sign** (Prasolov, §3.3.6; Habiro, Lemma 4.1,
for the absolute value): for every pair of orders `(m, n) ≠ (2, 1)`,
`Res(Φₘ, Φₙ) = cycloAdjIndex m n ^ φ(gcd(m, n))` over `ℤ`. So for `n ≥ 1` and `m = n p^a`, with `p`
prime and `a > 0`, both `Res(Φₘ, Φₙ)` and `Res(Φₙ, Φₘ)` equal `p^{φ(n)}`, except that
`Res(Φ₂, Φ₁) = -2` (`Polynomial.resultant_cyclotomic_two_one`). For distinct orders neither of
which is the other times a positive power of a prime the resultant is `1`, and for equal positive
orders it is `0`. -/
theorem resultant_cyclotomic {m n : ℕ} (h : m ≠ 2 ∨ n ≠ 1) :
    resultant (cyclotomic m ℤ) (cyclotomic n ℤ) =
      (TauCeti.cycloAdjIndex m n : ℤ) ^ (m.gcd n).totient := by
  -- By `TauCeti.natAbs_resultant_cyclotomic` it suffices to show that the resultant is
  -- nonnegative. This holds when one order is at least `3`, by `resultant_cyclotomic_nonneg`,
  -- and is checked directly for the orders `0`, `1` and `2`.
  have hnonneg : 0 ≤ resultant (cyclotomic m ℤ) (cyclotomic n ℤ) := by
    rcases lt_or_ge 2 m with hm | hm
    · exact resultant_cyclotomic_nonneg hm _
    rcases lt_or_ge 2 n with hn | hn
    · -- `Φₙ` has even degree `φ(n)`, so swapping the arguments does not change the sign.
      have he : Even (cyclotomic n ℤ).natDegree := by
        rw [natDegree_cyclotomic]
        exact Nat.totient_even hn
      rw [resultant_comm, (he.mul_left _).neg_one_pow, one_mul]
      exact resultant_cyclotomic_nonneg hn _
    obtain rfl | hm0 := eq_or_ne m 0
    · simp
    obtain rfl | hn0 := eq_or_ne n 0
    · simp
    obtain rfl | hmn := eq_or_ne m n
    · refine (resultant_self_eq_zero _ ?_).ge
      rw [natDegree_cyclotomic]
      exact (Nat.totient_pos.2 (Nat.pos_of_ne_zero hm0)).ne'
    obtain ⟨rfl, rfl⟩ : m = 1 ∧ n = 2 := by omega
    rw [resultant_cyclotomic_one_left]
    norm_num
  rw [← Int.natAbs_of_nonneg hnonneg, TauCeti.natAbs_resultant_cyclotomic, Nat.cast_pow]

end Polynomial
