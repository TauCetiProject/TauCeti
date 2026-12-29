/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Basic identities for cyclotomic polynomials

`TauCeti.cyclotomic_four` and `Polynomial.cyclotomic_five` give the fourth and fifth cyclotomic
polynomials as `X² + 1` and as the finite geometric sum `X⁴ + X³ + X² + X + 1`, over any ring.

Mathlib defines `Φ₅` abstractly, as a product over primitive roots of unity, and only unfolds it
to a sum through `Polynomial.cyclotomic_prime`. Recording the expanded form once, as a `simp`
lemma over an arbitrary ring, lets explicit factorisation and Galois-group computations work with
the concrete coefficients directly. It is used for the factorisation of `Φ₅` over a field
containing `√5` in `TauCeti.RingTheory.Polynomial.Cyclotomic.SqrtFive`, and to identify
`X⁴ + X³ + X² + X + 1` with `Φ₅` in the worked quartic examples in
`TauCeti.FieldTheory.GaloisGroups.Quartic.Examples`, where its Galois group over `ℚ` is
computed as `(ℤ/5)ˣ`. The expanded `Φ₄` gives the values of Kontsevich's element at the primitive
fourth roots of unity in `TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Factorial.Taylor`.

`Polynomial.cyclotomic_twelve`, `Polynomial.cyclotomic_eighteen` and
`Polynomial.cyclotomic_thirty` expand `Φ₁₂`, `Φ₁₈` and `Φ₃₀` in the same way, which is what is
needed to check that these polynomials annihilate an explicit matrix.

For odd `m`, `Odd.prod_cyclotomic_two_mul_eq_X_pow_add_one` factors `X ^ m + 1` as the
product of the `Φ_{2 d}` over the divisors `d` of `m`, and
`Odd.prod_cyclotomic_two_mul_eq_sum_neg_X_pow` factors the alternating sum
`∑_{i < m} (-X) ^ i = (X ^ m + 1) / (X + 1)` as the product of the `Φ_{2 d}` over the divisors
`d ≠ 1`. They are the counterparts for `-X` of Mathlib's
`Polynomial.prod_cyclotomic_eq_X_pow_sub_one` and `Polynomial.prod_cyclotomic_eq_geom_sum`.

Over a nonzero ring, `Polynomial.cyclotomic_eq_one_iff` records that `Φ_n = 1` exactly when
`n = 0`, and `Polynomial.isUnit_cyclotomic_iff` that `Φ_n` with `n ≠ 0` is a unit only over the
zero ring. Over a field, an irreducible `Φ_n` is separable also when `n` is zero in the field, as it
comes from the prime field, which is perfect (`Polynomial.separable_cyclotomic_of_irreducible`).
For an odd prime `p`, an irreducible `Φ_p` forces `p ≠ 0` in the field
(`Polynomial.natCast_ne_zero_of_irreducible_cyclotomic`), and the irreducible factors of
`X ^ p - 1 = Φ_p · (X - 1)` are then `X - 1` and `Φ_p` up to units
(`Polynomial.associated_X_sub_one_or_cyclotomic_of_dvd_X_pow_sub_one`).
In characteristic `p`, `Polynomial.cyclotomic_mul_prime_pow_eq_pow_of_dvd` gives
`Φ_{n p ^ e} = Φ_n ^ (p ^ e)` when `p ∣ n`, complementing Mathlib's
`Polynomial.cyclotomic_mul_prime_pow_eq` for `p ∤ n`, and for every `n`
`Polynomial.cyclotomic_pow_dvd_cyclotomic_mul_prime_pow` shows that `Φ_n ^ (p ^ e)` divides
`Φ_{n p ^ (e + 1)}`. Such identities over `ℤ / p` become
congruences modulo `p` over every ring by `Polynomial.C_dvd_cyclotomic_sub_pow_of_zmod_eq`. Modulo
an ideal of `R[X]` containing `Φ_k`, the class of `X` is a root of `Φ_k`
(`Polynomial.isRoot_cyclotomic_mk_X`), and every ring homomorphism sends roots of `Φ_n` to roots
of `Φ_n` (`Polynomial.IsRoot.map_cyclotomic`).

Over any ring, `Polynomial.monic_cyclotomic_comp_X_add_one` and
`Polynomial.natDegree_cyclotomic_comp_X_add_one` record that the shifted cyclotomic polynomial
`Φ_n(X + 1)` is monic of degree `φ(n)`, and `Polynomial.cyclotomic_comp_X_add_one_dvd` shows that
`Φ_m(X + 1)` divides `(1 + X) ^ n - 1` whenever `m ∣ n`. The first two are used for the shifted
prime-power cyclotomic polynomials in `TauCeti.RingTheory.Polynomial.Cyclotomic.PrimePow`. Over a
commutative `ℚ`-algebra, `Polynomial.isCoprime_cyclotomic` and
`Polynomial.isCoprime_cyclotomic_comp_X_add_one` show that `Φ_m` and `Φ_n` (and hence `Φ_m(X + 1)`
and `Φ_n(X + 1)`) are coprime for `m ≠ n`, so over a characteristic-zero domain no nonunit
polynomial can divide both (`Polynomial.not_dvd_cyclotomic_of_dvd`,
`Polynomial.not_dvd_cyclotomic_comp_X_add_one_of_dvd`). For a prime `p`,
`Polynomial.coeff_cyclotomic_prime_comp_X_add_one` gives the coefficients of `Φ_p(X + 1)` as the
binomial coefficients `p choose (n + 1)`; this is the explicit form behind the Eisenstein property
of `Φ_p(X + 1)` at `p`, and it computes the Newton polygon of `Φ_p(X + 1)` over a `p`-adic field.
-/

public section

namespace TauCeti

open Polynomial

/-- The fourth cyclotomic polynomial is `X ^ 2 + 1`. -/
@[simp]
theorem cyclotomic_four (R : Type*) [Ring R] : cyclotomic 4 R = X ^ 2 + 1 := by
  suffices cyclotomic 4 ℤ = X ^ 2 + 1 by
    rw [← map_cyclotomic_int, this]
    simp
  calc cyclotomic 4 ℤ = expand ℤ 2 (cyclotomic 2 ℤ) := by
        simpa only [Nat.reduceMul] using
          (expand_cyclotomic_of_dvd (dvd_refl 2) (R := ℤ)).symm
    _ = X ^ 2 + 1 := by simp only [cyclotomic_two, map_add, expand_X, map_one]

end TauCeti

namespace Polynomial

/-- The fifth cyclotomic polynomial is `X ^ 4 + X ^ 3 + X ^ 2 + X + 1`. -/
@[simp]
theorem cyclotomic_five (R : Type*) [Ring R] : cyclotomic 5 R = X ^ 4 + X ^ 3 + X ^ 2 + X + 1 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  rw [cyclotomic_prime]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add]
  abel

/-- The twelfth cyclotomic polynomial is `X ^ 4 - X ^ 2 + 1`. -/
@[simp]
theorem cyclotomic_twelve (R : Type*) [Ring R] : cyclotomic 12 R = X ^ 4 - X ^ 2 + 1 := by
  suffices cyclotomic 12 ℤ = X ^ 4 - X ^ 2 + 1 by
    rw [← map_cyclotomic_int, this]
    simp
  rw [show (12 : ℕ) = 6 * 2 from rfl,
    ← expand_cyclotomic_of_dvd (m := 2) (n := 6) (by decide), cyclotomic_six]
  simp only [map_add, map_sub, map_pow, expand_X, map_one]
  ring

/-- The eighteenth cyclotomic polynomial is `X ^ 6 - X ^ 3 + 1`. -/
@[simp]
theorem cyclotomic_eighteen (R : Type*) [Ring R] : cyclotomic 18 R = X ^ 6 - X ^ 3 + 1 := by
  suffices cyclotomic 18 ℤ = X ^ 6 - X ^ 3 + 1 by
    rw [← map_cyclotomic_int, this]
    simp
  rw [show (18 : ℕ) = 6 * 3 from rfl,
    ← expand_cyclotomic_of_dvd (m := 3) (n := 6) (by decide), cyclotomic_six]
  simp only [map_add, map_sub, map_pow, expand_X, map_one]
  ring

/-- The thirtieth cyclotomic polynomial is `X ^ 8 + X ^ 7 - X ^ 5 - X ^ 4 - X ^ 3 + X + 1`. -/
@[simp]
theorem cyclotomic_thirty (R : Type*) [Ring R] :
    cyclotomic 30 R = X ^ 8 + X ^ 7 - X ^ 5 - X ^ 4 - X ^ 3 + X + 1 := by
  suffices cyclotomic 30 ℤ = X ^ 8 + X ^ 7 - X ^ 5 - X ^ 4 - X ^ 3 + X + 1 by
    rw [← map_cyclotomic_int, this]
    simp
  have h := cyclotomic_expand_eq_cyclotomic_mul (p := 5) (n := 6) Nat.prime_five (by decide) ℤ
  apply mul_right_cancel₀ (cyclotomic_ne_zero 6 ℤ)
  rw [show (30 : ℕ) = 6 * 5 from rfl, ← h, cyclotomic_six]
  simp only [map_add, map_sub, map_pow, expand_X, map_one]
  ring

/-- For odd `m`, `X ^ m + 1` is the product of the cyclotomic polynomials `Φ_{2 d}` over the
divisors `d` of `m`: these are the divisors of `2 m` that do not divide `m`. -/
theorem _root_.Odd.prod_cyclotomic_two_mul_eq_X_pow_add_one {m : ℕ} (hm : Odd m) (R : Type*)
    [CommRing R] :
    ∏ d ∈ m.divisors, cyclotomic (2 * d) R = X ^ m + 1 := by
  suffices h : ∏ d ∈ m.divisors, cyclotomic (2 * d) ℤ = X ^ m + 1 by
    simpa [Polynomial.map_prod, map_cyclotomic_int] using congr(map (Int.castRingHom R) $h)
  have hm0 : m ≠ 0 := hm.pos.ne'
  have hset : (2 * m).divisors \ m.divisors =
      m.divisors.map ⟨(2 * ·), mul_right_injective₀ two_ne_zero⟩ := by
    ext x
    simp only [Finset.mem_sdiff, Nat.mem_divisors, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨hx, -⟩, hxm⟩
      -- An odd divisor of `2 m` divides `m`.
      obtain ⟨d, rfl⟩ : 2 ∣ x := by
        by_contra h2
        exact hxm ⟨Nat.Coprime.dvd_of_dvd_mul_left
          (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 h2)) hx, hm0⟩
      exact ⟨d, ⟨Nat.dvd_of_mul_dvd_mul_left two_pos hx, hm0⟩, rfl⟩
    · rintro ⟨d, ⟨hd, -⟩, rfl⟩
      refine ⟨⟨mul_dvd_mul_left 2 hd, by omega⟩, fun h ↦ ?_⟩
      exact (Nat.not_even_iff_odd.2 hm) (even_iff_two_dvd.2 ((dvd_mul_right 2 d).trans h.1))
  have key := X_pow_sub_one_mul_prod_cyclotomic_eq_X_pow_sub_one_of_dvd ℤ (dvd_mul_left m 2)
    (by omega : 2 * m ≠ 0)
  rw [hset, Finset.prod_map] at key
  simp only [Function.Embedding.coeFn_mk] at key
  have hne : (X ^ m - 1 : ℤ[X]) ≠ 0 := by simpa using X_pow_sub_C_ne_zero hm.pos (1 : ℤ)
  refine mul_left_cancel₀ hne (key.trans ?_)
  ring

/-- For odd `m`, the alternating sum `∑_{i < m} (-X) ^ i` is the product of the cyclotomic
polynomials `Φ_{2 d}` over the divisors `d ≠ 1` of `m`: it is `(X ^ m + 1) / (X + 1)`, and
`X + 1 = Φ₂`. -/
theorem _root_.Odd.prod_cyclotomic_two_mul_eq_sum_neg_X_pow {m : ℕ} (hm : Odd m) (R : Type*)
    [CommRing R] :
    ∏ d ∈ m.divisors.erase 1, cyclotomic (2 * d) R = ∑ i ∈ Finset.range m, (-X) ^ i := by
  suffices h : ∏ d ∈ m.divisors.erase 1, cyclotomic (2 * d) ℤ =
      ∑ i ∈ Finset.range m, (-X) ^ i by
    simpa [Polynomial.map_prod, map_cyclotomic_int, Polynomial.map_sum] using
      congr(map (Int.castRingHom R) $h)
  have key := hm.prod_cyclotomic_two_mul_eq_X_pow_add_one ℤ
  rw [← Finset.mul_prod_erase _ _ (Nat.one_mem_divisors.2 hm.pos.ne'), mul_one] at key
  refine mul_left_cancel₀ (cyclotomic_ne_zero 2 ℤ) (key.trans ?_)
  have := mul_neg_geom_sum (-X : ℤ[X]) m
  rw [hm.neg_pow, sub_neg_eq_add, sub_neg_eq_add] at this
  rw [cyclotomic_two, add_comm X 1, this, add_comm]

section Ring

variable {R : Type*} [Ring R]

/-- `Φ_n(X + 1)` has degree `φ(n)`. -/
@[simp]
theorem natDegree_cyclotomic_comp_X_add_one [Nontrivial R] (n : ℕ) :
    ((cyclotomic n R).comp (X + 1)).natDegree = n.totient := by
  have h1 : (X + 1 : R[X]).leadingCoeff = 1 := by simpa using (monic_X_add_C (1 : R)).leadingCoeff
  rw [natDegree_comp_eq_of_mul_ne_zero (by simp [(cyclotomic.monic n R).leadingCoeff, h1]),
    natDegree_cyclotomic]
  simp

/-- Over a nonzero ring, `Φ_n = 1` exactly when `n = 0`: `Φ₀ = 1`, and `Φ_n` has degree
`φ(n) ≠ 0` for `n ≠ 0`. -/
@[simp]
theorem cyclotomic_eq_one_iff [Nontrivial R] {n : ℕ} : cyclotomic n R = 1 ↔ n = 0 :=
  ⟨fun h ↦ by simpa [h] using (natDegree_cyclotomic n R).symm, fun h ↦ h ▸ cyclotomic_zero R⟩

/-- For `n ≠ 0`, `Φ_n` is a unit only over the zero ring, since it is monic and not `1`. -/
theorem isUnit_cyclotomic_iff {n : ℕ} (hn : n ≠ 0) :
    IsUnit (cyclotomic n R) ↔ Subsingleton R := by
  refine ⟨fun h ↦ ?_, fun _ ↦ isUnit_of_subsingleton _⟩
  by_contra hR
  rw [not_subsingleton_iff_nontrivial] at hR
  exact hn (cyclotomic_eq_one_iff.1 ((cyclotomic.monic n R).isUnit_iff.1 h))

/-- An irreducible cyclotomic polynomial has nonzero order, since `Φ₀ = 1`. -/
theorem ne_zero_of_irreducible_cyclotomic {n : ℕ} (h : Irreducible (cyclotomic n R)) : n ≠ 0 := by
  rintro rfl
  exact h.not_isUnit (cyclotomic_zero R ▸ isUnit_one)

/-- Over a field, an irreducible cyclotomic polynomial is separable, also when its order is zero in
the field: it is the image of the cyclotomic polynomial over the prime field, which is irreducible
too, and the prime field is perfect. -/
theorem separable_cyclotomic_of_irreducible {K : Type*} [Field K] {n : ℕ}
    (h : Irreducible (cyclotomic n K)) : (cyclotomic n K).Separable := by
  obtain ⟨p, hchar⟩ := CharP.exists K
  rcases CharP.char_is_prime_or_zero K p with hp | rfl
  · have : Fact p.Prime := ⟨hp⟩
    rw [← map_cyclotomic n (ZMod.castHom (dvd_refl p) K)] at h ⊢
    exact (PerfectField.separable_of_irreducible
      ((cyclotomic.monic n _).irreducible_of_irreducible_map _ _ h)).map
  · have : CharZero K := CharP.charP_to_charZero K
    exact h.separable

/-- **An irreducible `Φ_p` for an odd prime `p` forces `p ≠ 0`**: in characteristic `p` one has
`Φ_p = Φ₁ ^ (p - 1) = (X - 1) ^ (p - 1)`, a proper power since `p - 1 ≠ 1`. -/
theorem natCast_ne_zero_of_irreducible_cyclotomic {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (h : Irreducible (cyclotomic p R)) : (p : R) ≠ 0 := by
  intro hpR
  have : Nontrivial R := not_subsingleton_iff_nontrivial.1 fun hR ↦
    h.not_isUnit ((isUnit_cyclotomic_iff hp.out.ne_zero).2 hR)
  have : CharP R p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hpR
  have hpow := cyclotomic_mul_prime_eq_pow_of_not_dvd R (n := 1) (p := p)
    (Nat.Prime.not_dvd_one hp.out)
  rw [one_mul] at hpow
  have := hp.out.two_le
  exact not_irreducible_pow (by omega) (hpow ▸ h)

/-- **The irreducible factors of `X ^ p - 1` when `Φ_p` is irreducible**: since
`X ^ p - 1 = Φ_p · (X - 1)`, an irreducible factor is associated to `X - 1` or to `Φ_p`. -/
theorem associated_X_sub_one_or_cyclotomic_of_dvd_X_pow_sub_one {K : Type*} [Field K] {p : ℕ}
    [Fact p.Prime] (hΦ : Irreducible (cyclotomic p K)) {q : K[X]} (hq : Irreducible q)
    (hdvd : q ∣ X ^ p - 1) : Associated q (X - 1) ∨ Associated q (cyclotomic p K) := by
  rw [← cyclotomic_prime_mul_X_sub_one K p] at hdvd
  rcases hq.prime.dvd_or_dvd hdvd with h | h
  · exact Or.inr (hq.associated_of_dvd hΦ h)
  · exact Or.inl (hq.associated_of_dvd (by simpa using irreducible_X_sub_C (1 : K)) h)

/-- In characteristic `p`, if `p ∣ n` then `Φ_{n p ^ e} = Φ_n ^ (p ^ e)`. This iterates
`Polynomial.cyclotomic_mul_prime_dvd_eq_pow`. -/
theorem cyclotomic_mul_prime_pow_eq_pow_of_dvd (R : Type*) [Ring R] {n p : ℕ} [Fact p.Prime]
    [CharP R p] (hpn : p ∣ n) (e : ℕ) : cyclotomic (n * p ^ e) R = cyclotomic n R ^ p ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, cyclotomic_mul_prime_dvd_eq_pow R (hpn.mul_right _), ih, ← pow_mul]

/-- In characteristic `p`, `Φ_n ^ (p ^ e)` divides `Φ_{n p ^ (e + 1)}`. -/
theorem cyclotomic_pow_dvd_cyclotomic_mul_prime_pow (R : Type*) [Ring R] {p : ℕ} [hp : Fact p.Prime]
    [CharP R p] (n e : ℕ) : cyclotomic n R ^ p ^ e ∣ cyclotomic (n * p ^ (e + 1)) R := by
  -- `Φ_{n p}` is `Φ_n ^ (p - 1)` or `Φ_n ^ p`, and `Φ_{n p ^ (e + 1)} = Φ_{n p} ^ (p ^ e)`.
  obtain ⟨j, hj, h⟩ : ∃ j ≠ 0, cyclotomic (n * p) R = cyclotomic n R ^ j := by
    by_cases hpn : p ∣ n
    · exact ⟨p, hp.out.ne_zero, cyclotomic_mul_prime_dvd_eq_pow R hpn⟩
    · exact ⟨p - 1, Nat.sub_ne_zero_of_lt hp.out.one_lt,
        cyclotomic_mul_prime_eq_pow_of_not_dvd R hpn⟩
  rw [pow_succ', ← mul_assoc, cyclotomic_mul_prime_pow_eq_pow_of_dvd R (dvd_mul_left p n), h,
    ← pow_mul]
  exact pow_dvd_pow _ (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hj))

/-- An identity `Φ_m = Φ_n ^ d` over `ℤ / p` gives the congruence `Φ_m ≡ Φ_n ^ d (mod p)` over
every ring. -/
theorem C_dvd_cyclotomic_sub_pow_of_zmod_eq {m n d p : ℕ}
    (h : cyclotomic m (ZMod p) = cyclotomic n (ZMod p) ^ d) :
    C (p : R) ∣ cyclotomic m R - cyclotomic n R ^ d := by
  have hℤ : C (p : ℤ) ∣ cyclotomic m ℤ - cyclotomic n ℤ ^ d := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [← map_cyclotomic_int m, ← map_cyclotomic_int n, ← Polynomial.map_pow] at h
    have hi := congr_arg (fun q ↦ q.coeff i) h
    simp only [coeff_map, eq_intCast] at hi
    rw [coeff_sub, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hi, sub_self]
  simpa [Polynomial.map_sub, Polynomial.map_pow] using Polynomial.map_dvd (Int.castRingHom R) hℤ

/-- `Φ_n(X + 1)` is monic. -/
theorem monic_cyclotomic_comp_X_add_one (n : ℕ) : ((cyclotomic n R).comp (X + 1)).Monic := by
  simpa using (cyclotomic.monic n R).comp_X_add_C 1

/-- For a prime `p`, the coefficients of `Φ_p(X + 1)` are the binomial coefficients
`p choose (n + 1)`. -/
@[simp]
theorem coeff_cyclotomic_prime_comp_X_add_one (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ((cyclotomic p R).comp (X + 1)).coeff n = (p.choose (n + 1) : R) := by
  rw [cyclotomic_prime, geom_sum_X_comp_X_add_one_eq_sum, finsetSum_coeff]
  simp only [← C_eq_natCast, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

/-- `Φ_m(X + 1)` divides `(1 + X) ^ n - 1` whenever `m ∣ n`. -/
theorem cyclotomic_comp_X_add_one_dvd {m n : ℕ} (h : m ∣ n) :
    (cyclotomic m R).comp (X + 1) ∣ (1 + X) ^ n - 1 := by
  have hZ : (cyclotomic m ℤ).comp (X + 1) ∣ (1 + X : ℤ[X]) ^ n - 1 := by
    simpa [add_comm (1 : ℤ[X]) X] using
      _root_.map_dvd (compRingHom (X + 1 : ℤ[X]))
        ((cyclotomic.dvd_X_pow_sub_one m ℤ).trans (dvd_pow_sub_one_of_dvd h))
  simpa [Polynomial.map_comp] using _root_.map_dvd (mapRingHom (Int.castRingHom R)) hZ

end Ring

/-- Modulo an ideal of `R[X]` containing `Φ_k`, the class of `X` is a root of `Φ_k`. -/
theorem isRoot_cyclotomic_mk_X {R : Type*} [CommRing R] {M : Ideal R[X]} {k : ℕ}
    (hk : cyclotomic k R ∈ M) : (cyclotomic k (R[X] ⧸ M)).IsRoot (Ideal.Quotient.mk M X) := by
  -- `Φ_k` over `R[X] / M` is the image of `Φ_k` over `R`; evaluating it at the class of `X` gives
  -- the class of `Φ_k` (`Polynomial.eval₂_algebraMap_X`), which vanishes.
  rw [IsRoot.def, ← map_cyclotomic k (algebraMap R (R[X] ⧸ M)), eval_map]
  simpa [Ideal.Quotient.eq_zero_iff_mem.2 hk] using
    eval₂_algebraMap_X (cyclotomic k R) (Ideal.Quotient.mkₐ R M)

/-- A ring homomorphism sends the roots of the cyclotomic polynomial `Φ_n` to roots of `Φ_n`. -/
theorem IsRoot.map_cyclotomic {R S : Type*} [Ring R] [Ring S] {n : ℕ} {ζ : R}
    (h : (cyclotomic n R).IsRoot ζ) (ψ : R →+* S) : (cyclotomic n S).IsRoot (ψ ζ) := by
  rw [IsRoot.def, ← Polynomial.map_cyclotomic n ψ, eval_map_apply, h.eq_zero, map_zero]

/-- Over a commutative `ℚ`-algebra, the cyclotomic polynomials `Φ_m` and `Φ_n` are coprime for
`m ≠ n`. -/
theorem isCoprime_cyclotomic {R : Type*} [CommRing R] [Algebra ℚ R] {m n : ℕ} (h : m ≠ n) :
    IsCoprime (cyclotomic m R) (cyclotomic n R) := by
  simpa using (cyclotomic.isCoprime_rat h).map (mapRingHom (algebraMap ℚ R))

/-- Over a commutative `ℚ`-algebra, the shifted cyclotomic polynomials `Φ_m(X + 1)` and
`Φ_n(X + 1)` are coprime for `m ≠ n`. -/
theorem isCoprime_cyclotomic_comp_X_add_one {R : Type*} [CommRing R] [Algebra ℚ R] {m n : ℕ}
    (h : m ≠ n) : IsCoprime ((cyclotomic m R).comp (X + 1)) ((cyclotomic n R).comp (X + 1)) := by
  simpa using (isCoprime_cyclotomic h).map (compRingHom (X + 1 : R[X]))

/-- Over a characteristic-zero integral domain, a nonunit polynomial dividing `Φ_n` divides no
`Φ_m` with `m ≠ n`. -/
theorem not_dvd_cyclotomic_of_dvd {R : Type*} [CommRing R] [IsDomain R] [CharZero R] {F : R[X]}
    (hFu : ¬ IsUnit F) {m n : ℕ} (hmn : m ≠ n) (hdn : F ∣ cyclotomic n R) :
    ¬ F ∣ cyclotomic m R := by
  intro hdm
  let φ := algebraMap R (FractionRing R)
  have hcop : IsCoprime ((cyclotomic m R).map φ) ((cyclotomic n R).map φ) := by
    simpa using isCoprime_cyclotomic (R := FractionRing R) hmn
  have hu : IsUnit (F.map φ) :=
    hcop.isUnit_of_dvd' (Polynomial.map_dvd φ hdm) (Polynomial.map_dvd φ hdn)
  have hdeg : F.natDegree = 0 := by
    rw [← natDegree_map_eq_of_injective (IsFractionRing.injective R (FractionRing R))]
    exact natDegree_eq_zero_of_isUnit hu
  obtain ⟨G, hFG⟩ := hdn
  have h1 : F.coeff 0 * G.leadingCoeff = 1 := by
    rw [← hdeg, ← leadingCoeff, ← leadingCoeff_mul, ← hFG, (cyclotomic.monic n R).leadingCoeff]
  exact hFu (eq_C_of_natDegree_eq_zero hdeg ▸ (IsUnit.of_mul_eq_one _ h1).map C)

/-- Over a characteristic-zero integral domain, a nonunit polynomial dividing `Φ_n(X + 1)` divides
no `Φ_m(X + 1)` with `m ≠ n`. -/
theorem not_dvd_cyclotomic_comp_X_add_one_of_dvd {R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] {F : R[X]} (hFu : ¬ IsUnit F) {m n : ℕ} (hmn : m ≠ n)
    (hdn : F ∣ (cyclotomic n R).comp (X + 1)) :
    ¬ F ∣ (cyclotomic m R).comp (X + 1) := by
  intro hdm
  have h1 (P : R[X]) : (P.comp (X - 1)).comp (X + 1) = P := by
    rw [comp_assoc, sub_comp, X_comp, one_comp, add_sub_cancel_right, comp_X]
  have h2 (P : R[X]) : (P.comp (X + 1)).comp (X - 1) = P := by
    rw [comp_assoc, add_comp, X_comp, one_comp, sub_add_cancel, comp_X]
  have hFu' : ¬ IsUnit (F.comp (X - 1)) := fun hu ↦
    hFu (by rw [← h1 F]; exact hu.map (compRingHom (X + 1 : R[X])))
  exact not_dvd_cyclotomic_of_dvd hFu' hmn
    (by rw [← h2 (cyclotomic n R)]; exact _root_.map_dvd (compRingHom (X - 1 : R[X])) hdn)
    (by rw [← h2 (cyclotomic m R)]; exact _root_.map_dvd (compRingHom (X - 1 : R[X])) hdm)

end Polynomial
