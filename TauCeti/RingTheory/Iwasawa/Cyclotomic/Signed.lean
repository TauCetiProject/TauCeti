/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Iwasawa.GrowthFormula
public import TauCeti.RingTheory.Iwasawa.LevelCoordinate

import TauCeti.RingTheory.Polynomial.Cyclotomic.Basic
import TauCeti.RingTheory.Polynomial.Cyclotomic.PrimePow

/-!
# Signed control elements of the Iwasawa algebra

Let `p` be a prime and `O` a commutative ring, and let `Λ = O⟦X⟧`, where `1 + X` plays the role of
a topological generator `γ` of `Γ ≅ ℤ_p`. Write `ξ_k = Φ_{p ^ k}(1 + X)` for the `k`-th cyclotomic
factor of `ω_n = (1 + X) ^ pⁿ - 1 = ξ_0 ξ_1 ⋯ ξ_n` (`ξ_0 = X = γ - 1`). The *signed control
elements* split `ω_n` according to the parity of `k`:

```text
ω_n⁺ = ∏_{1 ≤ k ≤ n, k even} ξ_k,    ω_n⁻ = X · ∏_{1 ≤ k ≤ n, k odd} ξ_k,
```

so that `ω_n⁺ ω_n⁻ = ω_n` (`TauCeti.Iwasawa.omegaPlus_mul_omegaMinus`). They are the plus and
minus elements of Agboola and Howard's anticyclotomic Iwasawa theory at a prime inert in an
imaginary quadratic field, where the factor `γ - 1` belongs to the minus element only. They are
used to compare a signed Selmer group of sign `s` at level `n` with the `ω_n^s`-torsion of its
limit over the tower.

Their zero sets are described by the conductor exponent of a finite character `χ` of `Γ`: `c(χ)`
is `0` for the trivial character and `r + 1` when `χ` has exact order `p ^ r` with `r ≥ 1`. If
`χ(γ) = ζ` is a primitive `p ^ r`-th root of unity with `r ≤ n` in a domain in which `p ≠ 0`, then
`χ(ω_n⁺) = ω_n⁺(ζ - 1)` vanishes exactly when `r` is even and positive, that is when `c(χ)` is
odd, and `χ(ω_n⁻)` vanishes exactly when `r = 0` or `r` is odd, that is when `c(χ)` is even
(`TauCeti.Iwasawa.aeval_omegaPlus_eq_zero_iff`, `TauCeti.Iwasawa.aeval_omegaMinus_eq_zero_iff`).
So `ω_n^s` vanishes exactly on the characters through level `n` whose conductor exponent has the
parity opposite to `s`. The same statement is given for a character of `ℤ/pⁿ` applied through the
level coordinate `O⟦X⟧ → O[ℤ/pⁿ]` (`TauCeti.Iwasawa.lift_levelCoordinate_omegaPlus_eq_zero_iff`,
`TauCeti.Iwasawa.lift_levelCoordinate_omegaMinus_eq_zero_iff`). Indexing by the parity of the
order `r` rather than of the conductor exponent would put the characters of order `p` on the
wrong side.

Over a `ℚ`-algebra the two elements are coprime (`TauCeti.Iwasawa.isCoprime_omegaPlus_omegaMinus`).
Integrally they need not be: for `n = 2` both lie in the ideal `(p, X)`, since every `ξ_k` is
congruent to a power of `X` modulo `p`. Both are monic and distinguished at every ideal containing
`p` (`TauCeti.Iwasawa.isDistinguishedAt_omegaPlus`, `TauCeti.Iwasawa.isDistinguishedAt_omegaMinus`),
which is the input to Weierstrass division (`Polynomial.IsDistinguishedAt.algEquivQuotient`)
identifying `Λ ⧸ (ω_n^s)` with `O[X] ⧸ (ω_n^s)`; their degrees add up to `pⁿ`.

## Main definitions

* `TauCeti.Iwasawa.omegaPlus p O n`: `ω_n⁺ = ∏_{1 ≤ k ≤ n, k even} Φ_{p ^ k}(1 + X)`.
* `TauCeti.Iwasawa.omegaMinus p O n`: `ω_n⁻ = X · ∏_{1 ≤ k ≤ n, k odd} Φ_{p ^ k}(1 + X)`.

## References

* A. Agboola and B. Howard, *Anticyclotomic Iwasawa theory of CM elliptic curves II*, Math. Res.
  Lett. 12 (2005), 611–621, §5, the definitions on p. 618 and (5.1).
* A. Burungale, S. Kobayashi and K. Ota, *Rubin's conjecture on local units in the anticyclotomic
  tower at inert primes*, Ann. of Math. 194 (2021), 943–966, §2 and §6.0.2.
-/

public section

open Polynomial

namespace TauCeti.Iwasawa

section Defs

variable (p : ℕ) (O : Type*) [CommRing O]

/-- The *plus control element* `ω_n⁺ = ∏_{1 ≤ k ≤ n, k even} Φ_{p ^ k}(1 + X)`, the product of the
cyclotomic factors of `(1 + X) ^ pⁿ - 1` of even positive index. Under `γ = 1 + X` it is
`∏_{1 ≤ k ≤ n, k even} Φ_{p ^ k}(γ)`. -/
noncomputable def omegaPlus (n : ℕ) : O[X] :=
  ∏ k ∈ Finset.Icc 1 n with Even k, (cyclotomic (p ^ k) O).comp (X + 1)

/-- The *minus control element* `ω_n⁻ = X · ∏_{1 ≤ k ≤ n, k odd} Φ_{p ^ k}(1 + X)`, the product of
the cyclotomic factors of `(1 + X) ^ pⁿ - 1` of index `0` or odd. Under `γ = 1 + X` it is
`(γ - 1) · ∏_{1 ≤ k ≤ n, k odd} Φ_{p ^ k}(γ)`. -/
noncomputable def omegaMinus (n : ℕ) : O[X] :=
  X * ∏ k ∈ Finset.Icc 1 n with Odd k, (cyclotomic (p ^ k) O).comp (X + 1)

theorem omegaPlus_def (n : ℕ) :
    omegaPlus p O n = ∏ k ∈ Finset.Icc 1 n with Even k, (cyclotomic (p ^ k) O).comp (X + 1) :=
  (rfl)

theorem omegaMinus_def (n : ℕ) :
    omegaMinus p O n = X * ∏ k ∈ Finset.Icc 1 n with Odd k, (cyclotomic (p ^ k) O).comp (X + 1) :=
  (rfl)

variable {p O}

/-- At level zero the plus product is empty: `ω_0⁺ = 1`. -/
@[simp]
theorem omegaPlus_zero : omegaPlus p O 0 = 1 := by
  simp [omegaPlus_def]

/-- At level zero `ω_0⁻ = X = γ - 1`. -/
@[simp]
theorem omegaMinus_zero : omegaMinus p O 0 = X := by
  simp [omegaMinus_def]

/-- Passing to an even level `n + 1` multiplies `ω_n⁺` by the new factor
`Φ_{p ^ (n + 1)}(1 + X)`. -/
theorem omegaPlus_succ_of_even {n : ℕ} (hn : Even (n + 1)) :
    omegaPlus p O (n + 1) = omegaPlus p O n * (cyclotomic (p ^ (n + 1)) O).comp (X + 1) := by
  rw [omegaPlus_def, omegaPlus_def, ← Finset.insert_Icc_right_eq_Icc_add_one (by omega),
    Finset.filter_insert]
  simp only [hn, ↓reduceIte]
  rw [Finset.prod_insert (by simp), mul_comm]

/-- Passing to an odd level leaves `ω_n⁺` unchanged. -/
theorem omegaPlus_succ_of_odd {n : ℕ} (hn : Odd (n + 1)) :
    omegaPlus p O (n + 1) = omegaPlus p O n := by
  rw [omegaPlus_def, omegaPlus_def, ← Finset.insert_Icc_right_eq_Icc_add_one (by omega),
    Finset.filter_insert]
  simp [Nat.not_even_iff_odd.2 hn]

/-- At level one there are no characters of odd conductor exponent: `ω_1⁺ = 1`. -/
@[simp]
theorem omegaPlus_one : omegaPlus p O 1 = 1 := by
  rw [omegaPlus_succ_of_odd odd_one, omegaPlus_zero]

/-- Passing to an odd level `n + 1` multiplies `ω_n⁻` by the new factor `Φ_{p ^ (n + 1)}(1 + X)`. -/
theorem omegaMinus_succ_of_odd {n : ℕ} (hn : Odd (n + 1)) :
    omegaMinus p O (n + 1) = omegaMinus p O n * (cyclotomic (p ^ (n + 1)) O).comp (X + 1) := by
  rw [omegaMinus_def, omegaMinus_def, ← Finset.insert_Icc_right_eq_Icc_add_one (by omega),
    Finset.filter_insert]
  simp only [hn, ↓reduceIte]
  rw [Finset.prod_insert (by simp)]
  ring

/-- Passing to an even level leaves `ω_n⁻` unchanged. -/
theorem omegaMinus_succ_of_even {n : ℕ} (hn : Even (n + 1)) :
    omegaMinus p O (n + 1) = omegaMinus p O n := by
  rw [omegaMinus_def, omegaMinus_def, ← Finset.insert_Icc_right_eq_Icc_add_one (by omega),
    Finset.filter_insert]
  simp [Nat.not_odd_iff_even.2 hn]

/-- `ω_n⁺` is monic. -/
theorem monic_omegaPlus (n : ℕ) : (omegaPlus p O n).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ monic_cyclotomic_comp_X_add_one _

/-- `ω_n⁻` is monic. -/
theorem monic_omegaMinus (n : ℕ) : (omegaMinus p O n).Monic :=
  monic_X.mul (monic_prod_of_monic _ _ fun _ _ ↦ monic_cyclotomic_comp_X_add_one _)

/-- The plus control elements divide each other as the level increases. -/
theorem omegaPlus_dvd_omegaPlus {m n : ℕ} (h : m ≤ n) : omegaPlus p O m ∣ omegaPlus p O n :=
  Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right h))

/-- The minus control elements divide each other as the level increases. -/
theorem omegaMinus_dvd_omegaMinus {m n : ℕ} (h : m ≤ n) : omegaMinus p O m ∣ omegaMinus p O n :=
  mul_dvd_mul_left _ <| Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right h))

/-- `ω_n⁺` is compatible with change of coefficients. -/
@[simp]
theorem map_omegaPlus {O' : Type*} [CommRing O'] (f : O →+* O') (n : ℕ) :
    (omegaPlus p O n).map f = omegaPlus p O' n := by
  simp [omegaPlus_def, Polynomial.map_prod, map_comp]

/-- `ω_n⁻` is compatible with change of coefficients. -/
@[simp]
theorem map_omegaMinus {O' : Type*} [CommRing O'] (f : O →+* O') (n : ℕ) :
    (omegaMinus p O n).map f = omegaMinus p O' n := by
  simp [omegaMinus_def, Polynomial.map_prod, map_comp]

variable [Fact p.Prime]

/-- **`ω_n⁺ ω_n⁻ = ω_n`**: the signed control elements factor `(1 + X) ^ pⁿ - 1 = γ ^ pⁿ - 1`. -/
theorem omegaPlus_mul_omegaMinus (n : ℕ) :
    omegaPlus p O n * omegaMinus p O n = (1 + X) ^ p ^ n - 1 := by
  rw [← Polynomial.prod_range_cyclotomic_prime_pow_comp_X_add_one, Finset.range_eq_Ico,
    Finset.prod_eq_prod_Ico_succ_bot (by omega), Finset.Ico_add_one_right_eq_Icc,
    ← Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 n) Even, omegaPlus_def,
    omegaMinus_def]
  simp only [Nat.not_even_iff_odd, pow_zero, cyclotomic_one, sub_comp, X_comp, one_comp,
    add_sub_cancel_right]
  ring

/-- The degrees of `ω_n⁺` and `ω_n⁻` add up to `pⁿ`. -/
theorem natDegree_omegaPlus_add_natDegree_omegaMinus [Nontrivial O] (n : ℕ) :
    (omegaPlus p O n).natDegree + (omegaMinus p O n).natDegree = p ^ n := by
  rw [← (monic_omegaPlus n).natDegree_mul (monic_omegaMinus n), omegaPlus_mul_omegaMinus,
    TauCeti.Polynomial.natDegree_one_add_X_pow_sub_one]

/-- `ω_n⁺` is distinguished at every ideal containing `p`. -/
theorem isDistinguishedAt_omegaPlus {I : Ideal O} (hI : (p : O) ∈ I) (n : ℕ) :
    (omegaPlus p O n).IsDistinguishedAt I :=
  isDistinguishedAt_prod fun k _ ↦ cyclotomic_prime_pow_comp_X_add_one_isDistinguishedAt p hI k

/-- `ω_n⁻` is distinguished at every ideal containing `p`. -/
theorem isDistinguishedAt_omegaMinus {I : Ideal O} (hI : (p : O) ∈ I) (n : ℕ) :
    (omegaMinus p O n).IsDistinguishedAt I := by
  rw [omegaMinus_def]
  simpa using (TauCeti.Polynomial.isDistinguishedAt_X_sub_C I.zero_mem).mul
    (isDistinguishedAt_prod fun k _ ↦ cyclotomic_prime_pow_comp_X_add_one_isDistinguishedAt p hI k)

end Defs

section Coprime

variable {p : ℕ} {O : Type*} [CommRing O] [Algebra ℚ O]

/-- Over a `ℚ`-algebra the signed control elements are coprime, since distinct cyclotomic
polynomials are. Integrally this fails: for `n = 2`, `ω_2⁺ = Φ_{p²}(1 + X)` and
`ω_2⁻ = X Φ_p(1 + X)` both lie in `(p, X)`. -/
theorem isCoprime_omegaPlus_omegaMinus (hp : p ≠ 1) (n : ℕ) :
    IsCoprime (omegaPlus p O n) (omegaMinus p O n) := by
  rcases eq_or_ne p 0 with rfl | hp₀
  · refine IsCoprime.prod_left fun k hk ↦ ?_
    have hk : k ≠ 0 := by grind
    simp [zero_pow hk, isCoprime_one_left]
  have hinj : Function.Injective (p ^ · : ℕ → ℕ) := Nat.pow_right_injective (by omega)
  have hX : ∀ k ∈ Finset.Icc 1 n, IsCoprime ((cyclotomic (p ^ k) O).comp (X + 1)) X := by
    intro k hk
    simpa using isCoprime_cyclotomic_comp_X_add_one (R := O)
      (m := p ^ k) (n := p ^ 0) (hinj.ne (by grind))
  refine IsCoprime.prod_left fun k hk ↦ ?_
  rw [Finset.mem_filter] at hk
  refine (hX k hk.1).mul_right (IsCoprime.prod_right fun j hj ↦ ?_)
  rw [Finset.mem_filter] at hj
  exact isCoprime_cyclotomic_comp_X_add_one (hinj.ne (by grind))

end Coprime

section Roots

variable {p : ℕ} {O L : Type*} [CommRing O] [CommRing L] [IsDomain L] [Algebra O L]
  [NeZero (p : L)] {ζ : L} {r : ℕ}

/-- If `ζ` is a primitive `p ^ r`-th root of unity in a domain where `p ≠ 0`, then `ζ - 1` is a
root of `Φ_{p ^ k}(1 + X)` exactly when `k = r`. -/
private theorem aeval_sub_one_cyclotomic_comp_eq_zero_iff (hp : p ≠ 1)
    (hζ : IsPrimitiveRoot ζ (p ^ r)) (k : ℕ) :
    aeval (ζ - 1) ((cyclotomic (p ^ k) O).comp (X + 1)) = 0 ↔ k = r := by
  have : NeZero ((p ^ k : ℕ) : L) := ⟨by simpa using pow_ne_zero k (NeZero.ne (p : L))⟩
  rw [aeval_comp, map_add, aeval_X, map_one, sub_add_cancel, aeval_def, eval₂_eq_eval_map,
    map_cyclotomic, ← IsRoot.def, isRoot_cyclotomic_iff]
  refine ⟨fun h ↦ Nat.pow_right_injective ?_ (h.unique hζ), fun h ↦ h ▸ hζ⟩
  have := NeZero.ne (p : L)
  have : p ≠ 0 := by rintro rfl; simp_all
  omega

/-- **Zero set of `ω_n⁺`.** Let `ζ` be a primitive `p ^ r`-th root of unity, `r ≤ n`, in a domain
in which `p ≠ 0`, the value at a generator `γ` of a character `χ` of exact order `p ^ r`. Then
`χ(ω_n⁺) = ω_n⁺(ζ - 1)` vanishes exactly when `r` is even and positive, that is, when the
conductor exponent `c(χ) = r + 1` is odd. -/
theorem aeval_omegaPlus_eq_zero_iff (hp : p ≠ 1) (hζ : IsPrimitiveRoot ζ (p ^ r)) {n : ℕ}
    (hr : r ≤ n) : aeval (ζ - 1) (omegaPlus p O n) = 0 ↔ r ≠ 0 ∧ Even r := by
  simp only [omegaPlus_def, map_prod, Finset.prod_eq_zero_iff, Finset.mem_filter,
    Finset.mem_Icc, aeval_sub_one_cyclotomic_comp_eq_zero_iff hp hζ]
  grind

/-- **Zero set of `ω_n⁻`.** Let `ζ` be a primitive `p ^ r`-th root of unity, `r ≤ n`, in a domain
in which `p ≠ 0`, the value at a generator `γ` of a character `χ` of exact order `p ^ r`. Then
`χ(ω_n⁻) = ω_n⁻(ζ - 1)` vanishes exactly when `r = 0` or `r` is odd, that is, when the conductor
exponent `c(χ)` (`0` for `r = 0`, `r + 1` otherwise) is even. -/
theorem aeval_omegaMinus_eq_zero_iff (hp : p ≠ 1) (hζ : IsPrimitiveRoot ζ (p ^ r)) {n : ℕ}
    (hr : r ≤ n) : aeval (ζ - 1) (omegaMinus p O n) = 0 ↔ r = 0 ∨ Odd r := by
  have h0 := aeval_sub_one_cyclotomic_comp_eq_zero_iff (O := O) hp hζ 0
  simp only [pow_zero, cyclotomic_one, sub_comp, X_comp, one_comp, add_sub_cancel_right,
    aeval_X] at h0
  simp only [omegaMinus_def, map_mul, aeval_X, mul_eq_zero, h0, map_prod,
    Finset.prod_eq_zero_iff, Finset.mem_filter, Finset.mem_Icc,
    aeval_sub_one_cyclotomic_comp_eq_zero_iff hp hζ]
  grind

end Roots

section Character

/-- A character of `ℤ/pⁿ` whose value at `1` is a primitive `p ^ r`-th root of unity has
`r ≤ n`. -/
private theorem le_of_isPrimitiveRoot_apply_ofAdd_one {p n r : ℕ} [Fact p.Prime] {L : Type*}
    [CommMonoid L] {χ : Multiplicative (ZMod (p ^ n)) →* L}
    (hχ : IsPrimitiveRoot (χ (Multiplicative.ofAdd 1)) (p ^ r)) : r ≤ n := by
  refine (Nat.pow_dvd_pow_iff_le_right (Fact.out : p.Prime).one_lt).1 (hχ.dvd_of_pow_eq_one _ ?_)
  rw [← map_pow, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_self, ofAdd_zero, map_one]

variable {p : ℕ} [Fact p.Prime] {O L : Type*} [CommRing O] [IsLocalRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O] (hp : (p : O) ∈ IsLocalRing.maximalIdeal O)
  [CommRing L] [IsDomain L] [Algebra O L] [NeZero (p : L)] {n r : ℕ}
  {χ : Multiplicative (ZMod (p ^ n)) →* L}

/-- **Characters killing `ω_n⁺`.** Let `χ` be a character of `Γ / Γ_n ≅ ℤ/pⁿ` with values in a
domain in which `p ≠ 0`, of exact order `p ^ r`, that is, with `χ(1)` a primitive `p ^ r`-th root
of unity. Applied to `O⟦X⟧` through the level coordinate, `χ` kills `ω_n⁺` exactly when `r` is
even and positive, that is, when its conductor exponent `r + 1` is odd. -/
theorem lift_levelCoordinate_omegaPlus_eq_zero_iff
    (hχ : IsPrimitiveRoot (χ (Multiplicative.ofAdd 1)) (p ^ r)) :
    MonoidAlgebra.lift O L _ χ (levelCoordinate hp n (omegaPlus p O n : PowerSeries O)) = 0 ↔
      r ≠ 0 ∧ Even r := by
  rw [lift_levelCoordinate_coe, aeval_omegaPlus_eq_zero_iff (Fact.out : p.Prime).ne_one hχ
    (le_of_isPrimitiveRoot_apply_ofAdd_one hχ)]

/-- **Characters killing `ω_n⁻`.** Let `χ` be a character of `Γ / Γ_n ≅ ℤ/pⁿ` with values in a
domain in which `p ≠ 0`, of exact order `p ^ r`, that is, with `χ(1)` a primitive `p ^ r`-th root
of unity. Applied to `O⟦X⟧` through the level coordinate, `χ` kills `ω_n⁻` exactly when `r = 0` or
`r` is odd, that is, when its conductor exponent is even. -/
theorem lift_levelCoordinate_omegaMinus_eq_zero_iff
    (hχ : IsPrimitiveRoot (χ (Multiplicative.ofAdd 1)) (p ^ r)) :
    MonoidAlgebra.lift O L _ χ (levelCoordinate hp n (omegaMinus p O n : PowerSeries O)) = 0 ↔
      r = 0 ∨ Odd r := by
  rw [lift_levelCoordinate_coe, aeval_omegaMinus_eq_zero_iff (Fact.out : p.Prime).ne_one hχ
    (le_of_isPrimitiveRoot_apply_ofAdd_one hχ)]

end Character

end TauCeti.Iwasawa
