/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Separable
public import TauCeti.RingTheory.Polynomial.Cyclotomic.AdjoinRoot
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Basic
import TauCeti.Algebra.Polynomial.AlgebraMap
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Singleton
import TauCeti.RingTheory.Polynomial.Cyclotomic.Separable
import TauCeti.RingTheory.Polynomial.Resultant.Basic

/-!
# Leading coefficients and first-order jets of Taylor expansions

Let `n ∈ S`, let `ζ` be a root of the cyclotomic polynomial `Φ_n` in an `R`-algebra `B`, and let
`T x ∈ B⟦X⟧`, `X = q - ζ`, be the Taylor expansion at `ζ` of `x ∈ R[q]^S`. This file determines
which leading terms the series `T x` have if `Φ_n` divides every polynomial over `R` vanishing at
`ζ`, and deduces that `T` then misses even the series with the first-order jet `X` unless `Φ_n` is
separable over `R`.

The expansion of `Φ_n ^ k * x` is divisible by `X ^ k`, with coefficient `Φ_n′(ζ) ^ k * x(ζ)` of
`X ^ k`. Suppose that `Φ_n` divides every polynomial over `R` vanishing at `ζ`. Then an element with
value zero at `ζ` is a multiple of `Φ_n`, so the coefficient of `X` in its expansion is divisible by
`Φ_n′(ζ)`. If moreover `Φ_n′(ζ)` is a non-zero-divisor, the coefficients of `X ^ k` in the
expansions divisible by `X ^ k` are exactly the elements of `Φ_n′(ζ) ^ k R[ζ]`.

If `Φ_n` divides every polynomial vanishing at `ζ`, then, whether or not `Φ_n′(ζ)` is a
non-zero-divisor, some expansion is `X` modulo `X ^ 2` exactly when `Φ_n′(ζ)` is invertible in
`R[ζ]`, that is when `Φ_n` is separable over `R`. By `Polynomial.separable_cyclotomic_iff` this
means that the primes dividing `n` are invertible in `R`, except that `2` need not be if `4 ∤ n`. So
over `ℤ`, at every root of `Φ_n` in a ring of characteristic zero, the jet `X` is attained only for
`n = 1` and `n = 2`, by `Φ_1 = q - 1` and `Φ_2 = q + 1`, and the Taylor expansion is not surjective
for any `n ≥ 3`.

The hypothesis on the polynomials vanishing at `ζ` cannot be dropped: over `R = ℤ[i]` the polynomial
`q - i` has the expansion `X` at the root `i` of `Φ_4`, which is not separable over `ℤ[i]`.

## Main results

* `TauCeti.CycloCompletion.coeff_taylorAt_fromPoly_cyclotomic_pow_mul`: the coefficient of `X ^ k`
  in the expansion of `Φ_n ^ k * x` is `Φ_n′(ζ) ^ k * x(ζ)`.
* `TauCeti.CycloCompletion.aeval_derivative_cyclotomic_dvd_coeff_one_taylorAt`: if `Φ_n` divides
  every polynomial vanishing at `ζ` and `x(ζ) = 0`, then `Φ_n′(ζ)` divides the coefficient of `X` in
  the expansion of `x`.
* `TauCeti.CycloCompletion.exists_X_pow_dvd_and_coeff_taylorAt_eq_iff`: if `Φ_n` divides every
  polynomial vanishing at `ζ` and `Φ_n′(ζ)` is a non-zero-divisor, the coefficients of `X ^ k` in
  the expansions divisible by `X ^ k` are the elements of `Φ_n′(ζ) ^ k R[ζ]`.
* `TauCeti.CycloCompletion.exists_X_sq_dvd_taylorAt_sub_X_iff`: if `Φ_n` divides every polynomial
  vanishing at `ζ`, the jet `X` is attained if and only if `Φ_n` is separable over `R`.
* `TauCeti.CycloCompletion.taylorAt_singleton_surjective_iff`: if `Φ_n` divides every polynomial
  vanishing at `ζ`, the expansion of `R[q]^{n}` is surjective if and only if `Φ_n` is separable over
  `R` and `ζ` generates `B`.
* `TauCeti.CycloCompletion.taylorAt_singleton_root_bijective_iff`: at the universal root of `Φ_n`,
  the expansion of `R[q]^{n}` is bijective if and only if `Φ_n` is separable over `R`.
* `TauCeti.CycloCompletion.exists_X_sq_dvd_taylorAt_int_sub_X_iff`,
  `TauCeti.CycloCompletion.taylorAt_int_not_surjective`: over `ℤ`, at a root in a ring of
  characteristic zero, the jet `X` is attained if and only if `n ≤ 2`, and the expansion is not
  surjective if `n ≥ 3`.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. Res. Inst. Math. Sci. **40**
  (2004), 1127–1146, §1, p. 1128, for the expansion at a root of unity.
-/

public section

open Polynomial

open scoped PowerSeries nonZeroDivisors

namespace TauCeti.CycloCompletion

variable {R : Type*} [CommRing R] {S : Set ℕ} {n : ℕ} {B : Type*} [CommRing B] [Algebra R B]
  {ζ : B} (hn : n ∈ S) (hζ : aeval ζ (cyclotomic n R) = 0)

/-! ### The expansion of multiples of powers of `Φ_n` -/

/-- The Taylor expansion at a root of `Φ_n` of a multiple of `Φ_n ^ k` is divisible by `X ^ k`. If
`Φ_n` divides every polynomial vanishing at `ζ` and `Φ_n′(ζ)` is a non-zero-divisor, the converse
holds (`TauCeti.CycloCompletion.X_pow_dvd_taylorAt_iff`). -/
theorem X_pow_dvd_taylorAt_of_dvd {k : ℕ} {x : CycloCompletion R S}
    (h : fromPoly R S (cyclotomic n R) ^ k ∣ x) : PowerSeries.X ^ k ∣ taylorAt hn ζ hζ x := by
  refine dvd_trans ?_ (map_dvd (taylorAt hn ζ hζ) h)
  rw [map_pow]
  exact pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.2 <| by
    rw [constantCoeff_taylorAt, evalRoot_fromPoly, hζ]) k

/-- The coefficient of `X ^ k` in the Taylor expansion at `ζ` of `Φ_n ^ k * x` is
`Φ_n′(ζ) ^ k * x(ζ)`. -/
theorem coeff_taylorAt_fromPoly_cyclotomic_pow_mul (k : ℕ) (x : CycloCompletion R S) :
    PowerSeries.coeff k (taylorAt hn ζ hζ (fromPoly R S (cyclotomic n R) ^ k * x)) =
      aeval ζ (derivative (cyclotomic n R)) ^ k * evalRoot hn ζ hζ x := by
  obtain ⟨u, hu⟩ : PowerSeries.X ∣ taylorAt hn ζ hζ (fromPoly R S (cyclotomic n R)) := by
    simpa using X_pow_dvd_taylorAt_of_dvd hn hζ (k := 1) (pow_one _).dvd
  have hu0 : PowerSeries.constantCoeff u = aeval ζ (derivative (cyclotomic n R)) := by
    rw [← hasseDeriv_one, ← coeff_taylorAt_fromPoly hn ζ hζ, hu, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rw [map_mul, map_pow, hu, mul_pow, mul_assoc]
  simpa [hu0] using PowerSeries.coeff_X_pow_mul (u ^ k * taylorAt hn ζ hζ x) k 0

/-- If the Taylor expansion at `ζ` is surjective, the first-order jet `X` is attained. -/
private theorem exists_X_sq_dvd_taylorAt_sub_X_of_surjective
    (h : Function.Surjective (taylorAt hn ζ hζ)) :
    ∃ x : CycloCompletion R S, PowerSeries.X ^ 2 ∣ taylorAt hn ζ hζ x - PowerSeries.X :=
  (h PowerSeries.X).imp fun _ hx ↦ by simp [hx]

/-! ### Leading coefficients -/

section Dvd

variable (hdvd : ∀ p : R[X], aeval ζ p = 0 → cyclotomic n R ∣ p)
include hdvd

/-- **The linear coefficient of an element vanishing at `ζ`.** If `Φ_n` divides every polynomial
vanishing at `ζ` and `x(ζ) = 0`, then `Φ_n′(ζ)` divides the coefficient of `X` in the Taylor
expansion of `x` at `ζ`. -/
theorem aeval_derivative_cyclotomic_dvd_coeff_one_taylorAt {x : CycloCompletion R S}
    (hx : evalRoot hn ζ hζ x = 0) :
    aeval ζ (derivative (cyclotomic n R)) ∣ PowerSeries.coeff 1 (taylorAt hn ζ hζ x) := by
  obtain ⟨y, rfl⟩ := (evalRoot_eq_zero_iff_dvd hn hζ hdvd).1 hx
  have := coeff_taylorAt_fromPoly_cyclotomic_pow_mul hn hζ 1 y
  rw [pow_one, pow_one] at this
  exact ⟨_, this⟩

/-- **The leading coefficients of the Taylor expansions.** If `Φ_n` divides every polynomial
vanishing at `ζ` and `Φ_n′(ζ)` is a non-zero-divisor, then `b` is the coefficient of `X ^ k` in the
Taylor expansion at `ζ` of an element of `R[q]^S` whose expansion is divisible by `X ^ k` if and
only if `b = Φ_n′(ζ) ^ k * c` for some `c ∈ R[ζ]`. -/
theorem exists_X_pow_dvd_and_coeff_taylorAt_eq_iff
    (hd : aeval ζ (derivative (cyclotomic n R)) ∈ B⁰) {k : ℕ} {b : B} :
    (∃ x : CycloCompletion R S, PowerSeries.X ^ k ∣ taylorAt hn ζ hζ x ∧
        PowerSeries.coeff k (taylorAt hn ζ hζ x) = b) ↔
      ∃ c ∈ Algebra.adjoin R {ζ}, aeval ζ (derivative (cyclotomic n R)) ^ k * c = b := by
  rw [← range_evalRoot hn ζ hζ]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, rfl⟩ := (X_pow_dvd_taylorAt_iff hn hζ hdvd hd).1 hx
    exact ⟨_, ⟨y, rfl⟩, (coeff_taylorAt_fromPoly_cyclotomic_pow_mul hn hζ k y).symm⟩
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨_, X_pow_dvd_taylorAt_of_dvd hn hζ (dvd_mul_right _ y),
      coeff_taylorAt_fromPoly_cyclotomic_pow_mul hn hζ k y⟩

/-! ### The first-order jet `X` -/

/-- **When the first-order jet `X = q - ζ` is attained.** If `Φ_n` divides every polynomial
vanishing at `ζ`, some element of `R[q]^S` has a Taylor expansion at `ζ` congruent to `X` modulo
`X ^ 2` if and only if `Φ_n` is separable over `R`. See `Polynomial.separable_cyclotomic_iff` for
the primes which then have to be invertible in `R`. -/
theorem exists_X_sq_dvd_taylorAt_sub_X_iff :
    (∃ x : CycloCompletion R S, PowerSeries.X ^ 2 ∣ taylorAt hn ζ hζ x - PowerSeries.X) ↔
      (cyclotomic n R).Separable := by
  constructor
  · rintro ⟨x, hx⟩
    rw [PowerSeries.X_pow_dvd_iff] at hx
    -- The value of `x` at `ζ` is `0`, so `x = Φ_n * y`, and `Φ_n′(ζ) * y(ζ) = 1`.
    have h0 : evalRoot hn ζ hζ x = 0 := by simpa using hx 0 two_pos
    have h1 : PowerSeries.coeff 1 (taylorAt hn ζ hζ x) = 1 := by
      simpa [sub_eq_zero] using hx 1 one_lt_two
    obtain ⟨y, rfl⟩ := (evalRoot_eq_zero_iff_dvd hn hζ hdvd).1 h0
    obtain ⟨p, hp⟩ := Algebra.adjoin_mem_exists_aeval R ζ
      (range_evalRoot hn ζ hζ ▸ AlgHom.mem_range_self _ y)
    have h2 := coeff_taylorAt_fromPoly_cyclotomic_pow_mul hn hζ 1 y
    rw [pow_one, pow_one, h1, ← hp] at h2
    -- So `Φ_n` divides `1 - Φ_n′ * p`.
    obtain ⟨r, hr⟩ := hdvd (1 - derivative (cyclotomic n R) * p) (by simp [← h2])
    exact ⟨r, p, by linear_combination -hr⟩
  · rintro ⟨a, b, hab⟩
    refine ⟨fromPoly R S (cyclotomic n R) ^ 1 * fromPoly R S b, PowerSeries.X_pow_dvd_iff.2 ?_⟩
    have h1 : aeval ζ (derivative (cyclotomic n R)) * aeval ζ b = 1 := by
      simpa [hζ, mul_comm] using congrArg (aeval ζ) hab
    intro m hm
    interval_cases m
    · rw [map_sub, PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_taylorAt, map_mul,
        map_pow, evalRoot_fromPoly, hζ]
      simp
    · rw [map_sub, coeff_taylorAt_fromPoly_cyclotomic_pow_mul]
      simp [h1]

/-- If `Φ_n` divides every polynomial vanishing at `ζ` and the Taylor expansion of `R[q]^S` at `ζ`
is surjective, then `Φ_n` is separable over `R`. -/
theorem separable_cyclotomic_of_taylorAt_surjective
    (h : Function.Surjective (taylorAt hn ζ hζ)) : (cyclotomic n R).Separable :=
  (exists_X_sq_dvd_taylorAt_sub_X_iff hn hζ hdvd).1 <|
    exists_X_sq_dvd_taylorAt_sub_X_of_surjective hn hζ h

/-- **When the expansion at a single order is surjective.** If `Φ_n` divides every polynomial
vanishing at `ζ`, the Taylor expansion `R[q]^{n} → B⟦X⟧` at `ζ` is surjective if and only if `Φ_n`
is separable over `R` and `ζ` generates `B`. -/
theorem taylorAt_singleton_surjective_iff :
    Function.Surjective (taylorAt (Set.mem_singleton n) ζ hζ) ↔
      (cyclotomic n R).Separable ∧ Algebra.adjoin R {ζ} = ⊤ := by
  refine ⟨fun h ↦ ⟨separable_cyclotomic_of_taylorAt_surjective _ hζ hdvd h, ?_⟩,
    fun h ↦ taylorAt_singleton_surjective hζ (isUnit_aeval_of_isCoprime hζ h.1) h.2⟩
  rw [← range_evalRoot (Set.mem_singleton n) ζ hζ, AlgHom.range_eq_top]
  intro b
  obtain ⟨x, hx⟩ := h (PowerSeries.C b)
  exact ⟨x, by rw [← constantCoeff_taylorAt, hx, PowerSeries.constantCoeff_C]⟩

end Dvd

/-- The Taylor expansion of `R[q]^{n}` at the universal root of `Φ_n`, the class of `q` in
`A_n = R[q]/(Φ_n)`, is a bijection onto `A_n⟦X⟧` if and only if `Φ_n` is separable over `R`. -/
theorem taylorAt_singleton_root_bijective_iff :
    Function.Bijective (taylorAt (Set.mem_singleton n) _ (aeval_root_cyclotomic R R n)) ↔
      (cyclotomic n R).Separable :=
  ⟨fun h ↦ separable_cyclotomic_of_taylorAt_surjective _ _
    (fun p hp ↦ AdjoinRoot.mk_eq_zero.1 (AdjoinRoot.aeval_eq p ▸ hp)) h.2,
    taylorAt_singleton_root_bijective⟩

/-! ### Integral coefficients -/

section Int

variable {B : Type*} [CommRing B] [CharZero B] {ζ : B} (hn : n ∈ S)
  (hζ : aeval ζ (cyclotomic n ℤ) = 0)

/-- **Over `ℤ`, the first-order jet `q - ζ` is missing for `n ≥ 3`.** At a root `ζ` of `Φ_n` in a
ring of characteristic zero, some element of `ℤ[q]^S` has a Taylor expansion congruent to
`X = q - ζ` modulo `X ^ 2` if and only if `n ≤ 2`. -/
theorem exists_X_sq_dvd_taylorAt_int_sub_X_iff :
    (∃ x : CycloCompletion ℤ S, PowerSeries.X ^ 2 ∣ taylorAt hn ζ hζ x - PowerSeries.X) ↔
      n ≤ 2 := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hζ
  rw [exists_X_sq_dvd_taylorAt_sub_X_iff hn hζ fun _ ↦ (cyclotomic.monic n ℤ).dvd_of_aeval_eq_zero
    (F := ℤ) (by simpa using cyclotomic.irreducible (Nat.pos_of_ne_zero hn0)) hζ,
    separable_cyclotomic_iff_le_two]

/-- Over `ℤ`, the Taylor expansion of `ℤ[q]^S` at a root of `Φ_n`, `n ≥ 3`, in a ring of
characteristic zero is not surjective: its image contains no series congruent to `X` modulo
`X ^ 2`. -/
theorem taylorAt_int_not_surjective (h : 2 < n) :
    ¬Function.Surjective (taylorAt hn ζ hζ) := fun hs ↦
  h.not_ge <| (exists_X_sq_dvd_taylorAt_int_sub_X_iff hn hζ).1 <|
    exists_X_sq_dvd_taylorAt_sub_X_of_surjective hn hζ hs

end Int

end TauCeti.CycloCompletion
