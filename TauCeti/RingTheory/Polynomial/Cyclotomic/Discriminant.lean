/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Discriminants of cyclotomic polynomials and the sign of their resultants

For the integer cyclotomic polynomials `Φₙ = Polynomial.cyclotomic n ℤ` this file computes the
discriminant and shows that resultants with `Φₙ` are nonnegative for `n ≥ 3`. The conventions are
Mathlib's: for monic `f` with roots `α₁, …, αₙ`, `Polynomial.discr f = ∏_{i<j} (αᵢ - αⱼ)²` and
`Polynomial.resultant f g = ∏ᵢ g(αᵢ)`.

## Main results

* `Polynomial.discr_cyclotomic_eq_numberField_discr`: for `n ≥ 1`, the discriminant of `Φₙ` is the
  absolute discriminant of the `n`-th cyclotomic field.
* `Polynomial.discr_cyclotomic`: for every `n`,
  `Disc(Φₙ) = (-1)^{φ(n)/2} (n^{φ(n)} / ∏_{p ∣ n} p^{φ(n)/(p-1)})`, an exact quotient.
* `Polynomial.discr_cyclotomic_mul_prod_primeFactors`: for every `n`,
  `Disc(Φₙ) · ∏_{p ∣ n} p^{φ(n)/(p-1)} = (-1)^{φ(n)/2} n^{φ(n)}`.
* `Polynomial.algebraMap_resultant_cyclotomic`: over an algebraically closed field of
  characteristic zero, `Res(Φₙ, g)` is the product of the values of `g` at the primitive `n`-th
  roots of unity, for `n ≥ 1`.
* `Polynomial.resultant_cyclotomic_nonneg`: `Res(Φₙ, g) ≥ 0` for `n ≥ 3` and `g ∈ ℤ[X]`.

The discriminant is reduced to Mathlib's discriminant of the cyclotomic field,
`IsCyclotomicExtension.Rat.discr`: the ring of integers of `ℚ(ζₙ)` has the integral power basis
`1, ζₙ, …` (`IsPrimitiveRoot.integralPowerBasis`), and `Algebra.discr_powerBasis_eq_minpoly_discr`
identifies the discriminant of a power basis with the discriminant of the minimal polynomial `Φₙ`
of its generator. For the resultant, the primitive `n`-th roots of unity, `n ≥ 3`, are not real
and come in complex-conjugate pairs, so `Res(Φₙ, g)` is a product of squared absolute values.

## References

* V. V. Prasolov, *Polynomials*, Springer, 2004, §3.3.5, p. 94 (discriminant), and §3.3.6, p. 95
  (resultants).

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
  let pB₁ := hζ.integralPowerBasis
  apply (algebraMap ℤ ℚ).injective_int
  rw [← NumberField.discr_eq_discr _ pB₁.basis, ← Algebra.discr_localizationLocalization ℤ ℤ⁰ K]
  have h1 : (algebraMap ℤ ℚ) (cyclotomic n ℤ).discr =
      Algebra.discr ℚ (IsPrimitiveRoot.powerBasis ℚ hζ).basis := by
    rw [Algebra.discr_powerBasis_eq_minpoly_discr, IsPrimitiveRoot.powerBasis_gen,
      ← hζ.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat (NeZero.pos _)),
      ← map_cyclotomic_int n ℚ, Polynomial.Monic.discr_map (cyclotomic.monic n ℤ)]
    rfl
  rw [h1]
  have : pB₁.dim = (IsPrimitiveRoot.powerBasis ℚ hζ).dim := by
    rw [← PowerBasis.finrank, ← PowerBasis.finrank]
    exact RingOfIntegers.rank _
  rw [← Algebra.discr_reindex _ _ (finCongr this)]
  congr 1
  ext i
  simp_rw [Function.comp_apply, Module.Basis.localizationLocalization_apply,
    PowerBasis.coe_basis, pB₁, IsPrimitiveRoot.integralPowerBasis_gen]
  rw [map_pow, IsPrimitiveRoot.powerBasis_gen]
  rfl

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
  have : @IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) _ _ DivisionRing.toRatAlgebra := by
    convert CyclotomicField.isCyclotomicExtension n ℚ
    exact Subsingleton.elim _ _
  rw [discr_cyclotomic_eq_numberField_discr n (CyclotomicField n ℚ),
    IsCyclotomicExtension.Rat.discr n]
  push_cast
  rfl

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

/-- Over an algebraically closed field `E` of characteristic zero, `Res(Φₙ, g)` is the product of
the values of `g` at the primitive `n`-th roots of unity. For `n = 0` both sides are `1`. -/
theorem algebraMap_resultant_cyclotomic {E : Type*} [Field E] [IsAlgClosed E] [CharZero E]
    (n : ℕ) (g : ℤ[X]) :
    ((resultant (cyclotomic n ℤ) g : ℤ) : E) = ∏ ζ ∈ primitiveRoots n E, aeval ζ g := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [primitiveRoots_zero]
  have : NeZero (n : E) := ⟨by exact_mod_cast hn.ne'⟩
  have hinj : Function.Injective (algebraMap ℤ E) := (algebraMap ℤ E).injective_int
  rw [← eq_intCast (algebraMap ℤ E), ← resultant_map_map,
    ← natDegree_map_eq_of_injective hinj (cyclotomic n ℤ),
    ← natDegree_map_eq_of_injective hinj g, map_cyclotomic,
    resultant_eq_prod_eval _ _ _ le_rfl (IsAlgClosed.splits _), (cyclotomic.monic n E).leadingCoeff,
    one_pow, one_mul, cyclotomic.roots_eq_primitiveRoots_val, Finset.prod_map_val]
  simp [aeval_def, eval₂_eq_eval_map]

open ComplexConjugate in
/-- **Sign of resultants with `Φₙ`** (Prasolov, §3.3.6, for `g = Φₘ`): for `n ≥ 3` and every
`g ∈ ℤ[X]`, `Res(Φₙ, g) ≥ 0`. The primitive `n`-th roots of unity are not real and come in pairs
of complex conjugates, so the product of the values of `g` at them is a product of squared
absolute values. -/
theorem resultant_cyclotomic_nonneg {n : ℕ} (hn : 2 < n) (g : ℤ[X]) :
    0 ≤ resultant (cyclotomic n ℤ) g := by
  have h := algebraMap_resultant_cyclotomic (E := ℂ) n g
  set P := primitiveRoots n ℂ
  have hc (ζ : ℂ) : aeval (conj ζ) g = conj (aeval ζ g) := by
    rw [aeval_def, aeval_def, hom_eval₂,
      RingHom.ext_int ((starRingEnd ℂ).comp (algebraMap ℤ ℂ)) (algebraMap ℤ ℂ)]
  have hmem (ζ : ℂ) (hζ : ζ ∈ P) : ζ.im ≠ 0 := fun him ↦ by
    rw [mem_primitiveRoots (by omega)] at hζ
    have h1 := hζ.norm'_eq_one (by omega)
    have h2 : ζ = (ζ.re : ℂ) := Complex.ext rfl (by simp [him])
    rw [h2, Complex.norm_real, Real.norm_eq_abs] at h1
    have h4 : ζ.re ^ 2 = 1 := by rw [← sq_abs, h1, one_pow]
    have h3 : ζ ^ 2 = 1 := by rw [h2, ← Complex.ofReal_pow, h4, Complex.ofReal_one]
    have := Nat.le_of_dvd two_pos (hζ.dvd_of_pow_eq_one 2 h3)
    omega
  have hP (ζ : ℂ) (hζ : ζ ∈ P) : conj ζ ∈ P := by
    rw [mem_primitiveRoots (by omega)] at hζ ⊢
    exact hζ.map_of_injective (starRingEnd ℂ).injective
  rw [← Finset.prod_filter_mul_prod_filter_not P (fun ζ ↦ 0 < ζ.im)] at h
  have h2 : ∏ ζ ∈ P.filter (fun ζ ↦ ¬ 0 < ζ.im), aeval ζ g =
      ∏ ζ ∈ P.filter (fun ζ ↦ 0 < ζ.im), conj (aeval ζ g) := by
    refine Finset.prod_nbij' (fun ζ ↦ conj ζ) (fun ζ ↦ conj ζ) ?_ ?_ ?_ ?_ ?_
    · intro ζ hζ
      simp only [Finset.mem_filter] at hζ ⊢
      refine ⟨hP ζ hζ.1, ?_⟩
      rw [Complex.conj_im]
      exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hζ.2) (hmem ζ hζ.1))
    · intro ζ hζ
      simp only [Finset.mem_filter] at hζ ⊢
      refine ⟨hP ζ hζ.1, ?_⟩
      rw [Complex.conj_im]
      linarith [hζ.2]
    · intro ζ _
      exact Complex.conj_conj ζ
    · intro ζ _
      exact Complex.conj_conj ζ
    · intro ζ _
      rw [hc, Complex.conj_conj]
  rw [h2, ← Finset.prod_mul_distrib] at h
  simp only [Complex.mul_conj] at h
  have h3 : (((resultant (cyclotomic n ℤ) g : ℤ) : ℝ) : ℂ) =
      ((∏ ζ ∈ P.filter (fun ζ ↦ 0 < ζ.im), Complex.normSq (aeval ζ g) : ℝ) : ℂ) := by
    push_cast
    exact h
  have h5 : (0 : ℝ) ≤ (resultant (cyclotomic n ℤ) g : ℤ) :=
    Complex.ofReal_injective h3 ▸ Finset.prod_nonneg fun ζ _ ↦ Complex.normSq_nonneg _
  exact_mod_cast h5

end Polynomial
