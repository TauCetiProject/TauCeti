/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Data.ZMod.Units
public import Mathlib.FieldTheory.Normal.Defs
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.FieldTheory.KummerExtension
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.Algebra.Module.Torsion.Free
import TauCeti.Algebra.Field.Basic
import TauCeti.Algebra.Group.Action.Pow
import TauCeti.Algebra.Polynomial.IterateComp
import TauCeti.Data.Nat.Factorization.Basic
import TauCeti.GroupTheory.OrderOfElement.PPart
import TauCeti.RingTheory.RootsOfUnity.Coprime
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.RingTheory.Polynomial.Cyclotomic.RootEvaluation

/-!
# Maps determined by their value on a primitive root

A power `ζ ^ i` of a primitive `k`-th root of unity, with `i ∈ ℤ` and `0 < k`, is again primitive
exactly when `i` is prime to `k`. Hence an injective homomorphism sending `ζ` to `ζ ^ d` has `d`
prime to `k`.

The cyclotomic character `IsPrimitiveRoot.autToPow` records nothing but the power to which an
automorphism raises the chosen primitive root, so it kills an automorphism exactly when that
automorphism fixes the chosen primitive root, and it takes the value `-1` exactly when the
automorphism inverts it. A multiplicative map inverting one primitive `n`-th root of unity inverts
all `n`-th roots of unity.

Over a normal extension of a field where `Φ_n` is irreducible, every coprime power of a
primitive `n`-th root is attained by an automorphism. Indeed the two primitive roots have the
same cyclotomic minimal polynomial, and normality extends that conjugacy to the ambient field.

Every character of a group of order `n` takes values whose `n`-th power is `1`; for `n = p` prime
it therefore sends each element outside its kernel to a primitive `p`-th root of unity.

Multiplying one `n`-th root of a nonzero `a` by the powers of a primitive `n`-th root of unity gives
`n` distinct `n`-th roots of `a`, and these are all of them.

A primitive root of unity in an extension of a field pulls back: if `ζ` is a primitive
`m * ℓ`-th root of unity and `η` maps to `ζ ^ ℓ`, then `η` is a primitive `m`-th root of unity.

If `q²` is a primitive `l`-th root of unity, then `q^(l(l+1)) = (-1)^(l+1)`, the sign that appears
when quantum binomial coefficients are evaluated at such a `q`.

A primitive `r`-th root of unity with `3 ≤ r` gives an `r`-th root of unity avoiding `1` and any
one prescribed value.

Two primitive roots of unity with a common `p ^ e`-th power have orders with the same prime-to-`p`
part. Conversely, given primitive roots of two such orders, the second can be chosen to share a
`p ^ e`-th power with the first.

The product of all `n`-th roots of unity is `(-1) ^ (n + 1)`, read off from the constant term of
`X ^ n - 1`.

An eigenvalue `μ` of an element `g` of finite order acting linearly on a nonzero vector is a
primitive root of unity of order `orderOf g` as soon as `μ ^ l = 1` forces `g ^ l = 1`.

For a primitive `n`-th root of unity `ζ` with `0 < n`, factoring `1 - X ^ n` via the powers of `ζ`
gives the reciprocal cyclotomic factorization `∏ i < n, (1 - ζ ^ i X) = 1 - X ^ n` and its
evaluated scalar form.
Applied to the primitive `n`-th root `ζ ^ m`, where `ζ` is a primitive `m * n`-th root of unity,
it factors `1 - ζ ^ (b * n)` into the `n` differences `1 - ζ ^ (b + j * m)`. For `ζ` of order
`p ^ a`, `n = p ^ r` with `r < a` and `b` prime to `p`, this writes a difference whose exponent is
divisible by `p ^ r` as a product of differences with exponents prime to `p`.

A polynomial over `K` vanishing at all the powers of a primitive `n`-th root of unity in an
extension field is divisible by `X ^ n - 1`, so it vanishes at every element `σ` of a `K`-algebra
with `σ ^ n = 1`.

A product over the `n`-th roots of unity is a product over the powers of a primitive one, and
`∏_{μ ^ n = 1} (μ X - a) = (-1) ^ (n - 1) (X ^ n - a ^ n)` for `0 < n`, the homogeneous form of
the factorization of `X ^ n - a ^ n`. Applied once per root, it turns the product over the
`n`-th roots of unity of `∏_{α ∈ s} (X - α)` evaluated at `μ X` into
`∏_{α ∈ s} (X ^ n - α ^ n)`, up to sign.

Over a domain `R` in which `(n : R) ≠ 0`, `R` contains a primitive `n`-th root of unity if and only
if `X ^ n - 1` splits over `R`. In the same way the splitting of the iterates of `(X + 1) ^ q - 1`
corresponds to the existence of primitive roots of unity of order `q ^ m`.

## Main results

* `IsPrimitiveRoot.ordCompl_eq_of_pow_prime_pow_eq`,
  `IsPrimitiveRoot.exists_pow_prime_pow_eq_of_ordCompl_eq`: primitive roots with a common
  `p ^ e`-th power correspond to orders with the same prime-to-`p` part.
* `IsPrimitiveRoot.zpow_intUnits_injective`: the two signs give different powers of a primitive
  root of order greater than two.
* `IsPrimitiveRoot.inv_eq_self_iff`: a primitive `n`-th root of unity, `n ≠ 0`, is its own
  inverse exactly when `n ≤ 2`.
* `IsPrimitiveRoot.add_inv_sq_sub_four_ne_zero`: for a primitive root `ζ` of order greater than two,
  the polynomial `X ^ 2 - (ζ + ζ⁻¹) X + 1` has nonzero discriminant.
* `IsPrimitiveRoot.ratCast_ne`: a primitive root of unity of order greater than two in a field of
  characteristic zero is not rational.
* `IsPrimitiveRoot.of_algebraMap_eq_pow`: if `ζ` is a primitive `m * ℓ`-th root of unity and `η`
  maps to `ζ ^ ℓ`, then `η` is a primitive `m`-th root of unity.
* `IsPrimitiveRoot.autToPow_eq_one_iff`: the cyclotomic character kills an automorphism exactly
  when it fixes the chosen primitive root.
* `IsPrimitiveRoot.autToPow_eq_neg_one_iff`: it sends an automorphism to `-1` exactly when the
  automorphism inverts the chosen primitive root.
* `IsPrimitiveRoot.forall_apply_eq_inv_iff`: a multiplicative map inverts all `n`-th roots of unity
  as soon as it inverts a primitive one.
* `IsPrimitiveRoot.coe_autToPow_eq_natCast_iff`: an automorphism has cyclotomic character `k`
  exactly when it raises the primitive root to the `k`-th power.
* `IsPrimitiveRoot.cast_autToPow_eq_natCast_iff`: modulo a divisor `d` of the level, the
  cyclotomic character is read off from the action on a primitive `d`-th root of unity.
* `IsPrimitiveRoot.cast_autToPow_restrictNormalHom_eq`: the same for the restriction of an
  automorphism of an extension field to a normal intermediate field containing the root.
* `IsPrimitiveRoot.autToPow_restrictNormal`: the cyclotomic character of the restriction of an
  automorphism to a normal subextension, at a primitive `m`-th root `ζ ^ (n / m)` of unity, is its
  cyclotomic character at the primitive `n`-th root `ζ` reduced modulo `m`.
* `AlgEquiv.apply_eq_apply_of_abelianization_of_eq`: two automorphisms with the same image in the
  abelianization agree on every root of unity.
* `IsPrimitiveRoot.exists_algEquiv_apply_eq_pow_of_coprime`: every coprime power of a primitive
  root in a normal extension is realized by an automorphism if `Φ_n` is irreducible.
* `MonoidHom.apply_pow_eq_one_of_card_eq`: a character of a group of order `n` takes values whose
  `n`-th power is `1`.
* `MonoidHom.isPrimitiveRoot_apply_of_card_eq_prime`: a character of a group of prime order `p`
  sends every element outside its kernel to a primitive `p`-th root of unity.
* `IsPrimitiveRoot.card_nthRootsFinset_of_pow_eq`: in the presence of a primitive `n`-th root of
  unity, a nonzero element with one `n`-th root has exactly `n` of them.
* `IsPrimitiveRoot.ncard_setOf_pow_eq_one`: in the presence of a primitive `n`-th root of unity,
  `n ≠ 0`, exactly `n` elements have `n`-th power `1`.
* `IsPrimitiveRoot.pow_mul_add_one_eq_neg_one_pow`: if `q²` is a primitive `l`-th root of unity
  with `l > 0`, then `q^(l(l+1)) = (-1)^(l+1)`.
* `IsPrimitiveRoot.neg_one_pow_mul_pow_mul_sub_one_eq_neg_one`: under the same hypotheses,
  `(-1)^l q^(l(l-1)) = -1`.
* `IsPrimitiveRoot.prod_range_pow_eq_neg_one_pow`: for a primitive `n`-th root of unity `ζ` in a
  domain with `0 < n`, the product of the `n`-th roots of unity is
  `∏ i ∈ range n, ζ ^ i = (-1) ^ (n + 1)`.
* `TauCeti.isPrimitiveRoot_orderOf_of_smul_eq`: if `g • v = μ • v` for a nonzero `v`, and
  `μ ^ l = 1` forces `g ^ l = 1`, then `μ` is a primitive root of unity of order `orderOf g`.
* `IsPrimitiveRoot.prod_one_sub_pow_mul_X`: for a primitive `n`-th root of unity `ζ` in a domain
  with `0 < n`, `∏ i ∈ range n, (1 - C (ζ ^ i) * X) = 1 - X ^ n` in `R[X]`.
* `IsPrimitiveRoot.prod_sub_pow_mul`: for a primitive `n`-th root of unity `ζ` in a domain and
  `0 < n`, `∏ i < n, (u - ζ ^ i * v) = u ^ n - v ^ n`.
* `IsPrimitiveRoot.prod_one_sub_pow_mul`: the evaluated form
  `∏ i ∈ range n, (1 - ζ ^ i * z) = 1 - z ^ n`.
* `IsPrimitiveRoot.prod_one_sub_pow_add_mul`: for a primitive `m * n`-th root of unity `ζ`,
  `1 - ζ ^ (b * n)` is the product of the differences `1 - ζ ^ (b + j * m)` over `j < n`.
* `IsPrimitiveRoot.X_pow_sub_one_dvd_of_forall_aeval_pow_eq_zero`: a polynomial vanishing at all
  the powers of a primitive `n`-th root of unity is divisible by `X ^ n - 1`;
  `IsPrimitiveRoot.aeval_eq_zero_of_forall_aeval_pow_eq_zero`: it then vanishes at every `σ` with
  `σ ^ n = 1` in an algebra.
* `IsPrimitiveRoot.prod_nthRootsFinset_eq_prod_range`: a product over the `n`-th roots of unity
  is the product over `ζ ^ i` for `i < n`.
* `IsPrimitiveRoot.prod_nthRootsFinset_C_mul_X_sub_C`: for `0 < n`,
  `∏_{μ ^ n = 1} (C μ * X - C a) = (-1) ^ (n - 1) * (X ^ n - C (a ^ n))` in `R[X]`.
* `IsPrimitiveRoot.prod_nthRootsFinset_multiset_prod_comp`: for `0 < n` and a multiset `s`,
  `∏_{μ ^ n = 1} (∏_{α ∈ s} (X - α))(μ X) = (-1) ^ ((n - 1) |s|) ∏_{α ∈ s} (X ^ n - α ^ n)`.
* `IsPrimitiveRoot.exists_iff_splits_X_pow_sub_one`: over a domain `R` with `(n : R) ≠ 0`, `R`
  contains a primitive `n`-th root of unity iff `X ^ n - 1` splits over `R`.
* `IsPrimitiveRoot.splits_map_iterate_X_add_one_pow_sub_one`: the `m`-th iterate of
  `(X + 1) ^ q - 1` splits over a domain containing a primitive `q ^ m`-th root of unity.
* `TauCeti.hasEnoughRootsOfUnity_of_splits_map_iterate_X_add_one_pow_sub_one`: the converse, over a
  domain `R` with `(q ^ m : R) ≠ 0`.

## References

The characterisation of the cyclotomic character's kernel by its value on a chosen primitive root
is due to the Birkbeck--Brasca Chebotarev density project,
[CBirkbeck/chebotarev-density](https://github.com/CBirkbeck/chebotarev-density) (Apache-2.0).
-/

public section

namespace TauCeti

universe u

/-- If `ζ` has order `a * d`, the exponent of `ζ ^ a` can be reduced modulo `d`. -/
theorem _root_.IsPrimitiveRoot.pow_mul_eq_pow_mul_mod {M : Type*} [CommMonoid M] {ζ : M}
    {n a d : ℕ} (hζ : IsPrimitiveRoot ζ n) (had : a * d = n) (k : ℕ) :
    ζ ^ (a * k) = ζ ^ (a * (k % d)) := by
  rw [← pow_mod_orderOf ζ (a * k), ← hζ.eq_orderOf, ← had, Nat.mul_mod_mul_left]

/-- Primitive roots of unity with a common `p ^ e`-th power have orders with the same
prime-to-`p` part. -/
theorem _root_.IsPrimitiveRoot.ordCompl_eq_of_pow_prime_pow_eq {M : Type*} [CommMonoid M]
    {ζ ξ : M} {m n p e : ℕ} (hζ : IsPrimitiveRoot ζ m) (hξ : IsPrimitiveRoot ξ n) (hp : p.Prime)
    (h : ζ ^ p ^ e = ξ ^ p ^ e) : ordCompl[p] m = ordCompl[p] n := by
  have key {ζ ξ : M} {m n : ℕ} (hζ : IsPrimitiveRoot ζ m) (hξ : IsPrimitiveRoot ξ n)
      (h : ζ ^ p ^ e = ξ ^ p ^ e) : ordCompl[p] m ∣ ordCompl[p] n := by
    have hdvd : m ∣ p ^ e * n := hζ.dvd_of_pow_eq_one _ <| by
      rw [pow_mul, h, pow_right_comm, hξ.pow_eq_one, one_pow]
    simpa only [Nat.ordCompl_self_pow_mul _ _ hp] using Nat.ordCompl_dvd_ordCompl_of_dvd hdvd p
  exact Nat.dvd_antisymm (key hζ hξ h) (key hξ hζ h.symm)

/-- Let `ζ` be a primitive `m`-th and `ξ` a primitive `n`-th root of unity, where `m` and `n` have
the same prime-to-`p` part. Then some primitive `n`-th root of unity has the same `p ^ e`-th power
as `ζ`, for some `e`: the product of the `p`-free part of `ζ` and a power of `ξ`. -/
theorem _root_.IsPrimitiveRoot.exists_pow_prime_pow_eq_of_ordCompl_eq {M : Type*} [CommMonoid M]
    {ζ ξ : M} {m n p : ℕ} (hζ : IsPrimitiveRoot ζ m) (hξ : IsPrimitiveRoot ξ n)
    (h : ordCompl[p] m = ordCompl[p] n) :
    ∃ ζ' : M, IsPrimitiveRoot ζ' n ∧ ∃ e, ζ ^ p ^ e = ζ' ^ p ^ e := by
  have hs : IsPrimitiveRoot (pFreePart p ζ) (ordCompl[p] n) :=
    IsPrimitiveRoot.iff_orderOf.mpr (by rw [orderOf_pFreePart, ← hζ.eq_orderOf, h])
  have ht : IsPrimitiveRoot (ξ ^ ordCompl[p] n) (ordProj[p] n) := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · exact hξ.pow (Nat.pos_of_ne_zero hn) (by rw [mul_comm, Nat.ordProj_mul_ordCompl_eq_self])
  refine ⟨ξ ^ ordCompl[p] n * pFreePart p ζ, ?_, m.factorization p + n.factorization p, ?_⟩
  · simpa only [Nat.ordProj_mul_ordCompl_eq_self] using
      ht.mul_of_coprime hs (Nat.coprime_ordProj_ordCompl n p)
  · have hpow := pFreePart_pow_ordProj_orderOf p ζ
    rw [← hζ.eq_orderOf] at hpow
    rw [mul_pow, pow_add, pow_mul' (ξ ^ _), ht.pow_eq_one, one_pow, one_mul, pow_mul, pow_mul, hpow]

/-- A primitive `r`-th root of unity `ζ` with `3 ≤ r` yields an `r`-th root of unity different
from `1` and from any prescribed `v`: one of `ζ` and `ζ ^ 2` will do. -/
theorem _root_.IsPrimitiveRoot.exists_pow_eq_one_ne {M : Type*} [CommMonoid M] {r : ℕ} {ζ : M}
    (hζ : IsPrimitiveRoot ζ r) (hr : 3 ≤ r) (v : M) : ∃ β : M, β ^ r = 1 ∧ β ≠ 1 ∧ β ≠ v := by
  by_cases hv : ζ = v
  · refine ⟨ζ ^ 2, by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow],
      hζ.pow_ne_one_of_pos_of_lt (by norm_num) (by omega), fun h ↦ ?_⟩
    exact absurd (hζ.pow_inj (i := 2) (j := 1) (by omega) (by omega) (by rw [pow_one, h, hv]))
      (by norm_num)
  · exact ⟨ζ, hζ.pow_eq_one, hζ.ne_one (by omega), hv⟩

/-- **A primitive `n`-th root of unity is its own inverse exactly when `n ≤ 2`.** For `n ≠ 0` the
root is a unit, so `ζ⁻¹ = ζ` means `ζ ^ 2 = 1`, that is `n ∣ 2`. -/
theorem _root_.IsPrimitiveRoot.inv_eq_self_iff {G : Type*} [DivisionCommMonoid G] {ζ : G} {n : ℕ}
    [NeZero n] (hζ : IsPrimitiveRoot ζ n) : ζ⁻¹ = ζ ↔ n ≤ 2 := by
  rw [← (hζ.isUnit (NeZero.ne n)).mul_eq_one_iff_inv_eq, ← sq, hζ.pow_eq_one_iff_dvd]
  have := NeZero.pos n
  exact ⟨Nat.le_of_dvd two_pos, fun h ↦ by interval_cases n <;> norm_num⟩

/-- **The reciprocal quadratic of a primitive root is separable.** For a primitive `n`-th root of
unity `ζ` with `2 < n`, the discriminant `(ζ + ζ⁻¹) ^ 2 - 4 = (ζ - ζ⁻¹) ^ 2` of the polynomial
`X ^ 2 - (ζ + ζ⁻¹) X + 1`, with roots `ζ` and `ζ⁻¹`, is nonzero. -/
theorem _root_.IsPrimitiveRoot.add_inv_sq_sub_four_ne_zero {K : Type*} [Field K] {ζ : K} {n : ℕ}
    (hζ : IsPrimitiveRoot ζ n) (hn : 2 < n) : (ζ + ζ⁻¹) ^ 2 - 4 ≠ 0 := by
  have : NeZero n := ⟨by omega⟩
  rw [sub_ne_zero, Ne, sq_eq_four_iff_eq_inv
    (sq_sub_mul_add_one_eq_zero_iff.2 ⟨hζ.ne_zero (NeZero.ne n), rfl⟩)]
  exact fun h ↦ hn.not_ge (hζ.inv_eq_self_iff.1 h.symm)

/-- The two signs give different powers of a primitive root of order greater than two. -/
theorem _root_.IsPrimitiveRoot.zpow_intUnits_injective {R : Type*} [DivisionCommMonoid R] {r : R}
    {m : ℕ} (hr : IsPrimitiveRoot r m) (hm : 2 < m) :
    Function.Injective (fun s : ℤˣ ↦ r ^ (s : ℤ)) := by
  have : NeZero m := ⟨by omega⟩
  have hne : r ≠ r⁻¹ := fun h ↦ hm.not_ge (hr.inv_eq_self_iff.1 h.symm)
  intro u v huv
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases Int.units_eq_one_or v with rfl | rfl <;> simp_all [hne.symm]

/-- **The primitive integral powers of a primitive root.** For a primitive `k`-th root of unity `ζ`
with `0 < k`, the power `ζ ^ i` is again a primitive `k`-th root of unity exactly when `i` is prime
to `k`. This is the integral-exponent form of `IsPrimitiveRoot.pow_iff_coprime`; the reverse
implication is `IsPrimitiveRoot.zpow_of_gcd_eq_one`. -/
theorem _root_.IsPrimitiveRoot.zpow_iff_gcd_eq_one {G : Type*} [DivisionCommMonoid G] {ζ : G}
    {k : ℕ} (h : IsPrimitiveRoot ζ k) (h0 : 0 < k) (i : ℤ) :
    IsPrimitiveRoot (ζ ^ i) k ↔ i.gcd k = 1 := by
  -- Reduce to the natural exponent `i.natAbs`, dropping the inverse when `i` is negative.
  rw [Int.gcd, Int.natAbs_natCast, ← Nat.Coprime, ← h.pow_iff_coprime h0]
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg i
  · rw [zpow_natCast, Int.natAbs_natCast]
  · rw [zpow_neg, zpow_natCast, IsPrimitiveRoot.inv_iff, Int.natAbs_neg, Int.natAbs_natCast]

/-- **An injective map raising a primitive root to a power has a coprime exponent.** If an
injective monoid homomorphism `f` sends a primitive `k`-th root of unity `ζ`, `0 < k`, to `ζ ^ d`,
then `d` is prime to `k`: the image `f ζ = ζ ^ d` is again a primitive `k`-th root of unity, so
`IsPrimitiveRoot.zpow_iff_gcd_eq_one` applies. -/
theorem _root_.IsPrimitiveRoot.isCoprime_of_map_eq_zpow {G F : Type*} [DivisionCommMonoid G]
    [FunLike F G G] [MonoidHomClass F G G] {f : F} (hf : Function.Injective f) {ζ : G} {k : ℕ}
    (h : IsPrimitiveRoot ζ k) (h0 : 0 < k) {d : ℤ} (hd : f ζ = ζ ^ d) : IsCoprime d k :=
  Int.isCoprime_iff_gcd_eq_one.mpr <|
    (h.zpow_iff_gcd_eq_one h0 d).mp (hd ▸ h.map_of_injective hf)

/-- A primitive root of unity of order greater than two in a field of characteristic zero is not
rational: a rational root of unity has order at most two. -/
theorem _root_.IsPrimitiveRoot.ratCast_ne {K : Type*} [Field K] [CharZero K] {ζ : K} {n : ℕ}
    (hζ : IsPrimitiveRoot ζ n) (hn : 2 < n) (q : ℚ) : (q : K) ≠ ζ := by
  rintro rfl
  have h := (hζ.of_map_of_injective (f := Rat.castHom K) Rat.cast_injective).eq_orderOf
  have := LinearOrderedRing.orderOf_le_two (x := q)
  omega

variable {R : Type u} [CommRing R] [IsDomain R]

/-- If `ζ` is a primitive `m * ℓ`-th root of unity and `η` maps to `ζ ^ ℓ`, then `η` is a
primitive `m`-th root of unity. -/
theorem _root_.IsPrimitiveRoot.of_algebraMap_eq_pow {K L : Type*} [Field K] [CommRing L]
    [Nontrivial L] [Algebra K L] {m ℓ : ℕ} [NeZero (m * ℓ)] {ζ : L} {η : K}
    (hζ : IsPrimitiveRoot ζ (m * ℓ)) (hη : algebraMap K L η = ζ ^ ℓ) : IsPrimitiveRoot η m :=
  .of_map_of_injective (hη ▸ hζ.pow (NeZero.pos _) (mul_comm m ℓ)) (algebraMap K L).injective

/-- If `Φ_n` is irreducible over `K`, every coprime power of a primitive root in a normal
extension is the image of that root under a `K`-algebra automorphism. -/
theorem _root_.IsPrimitiveRoot.exists_algEquiv_apply_eq_pow_of_coprime
    {K L : Type*} [Field K] [Field L] [Algebra K L] [Normal K L]
    {n j : ℕ} [NeZero n] {ζ : L} (hζ : IsPrimitiveRoot ζ n) (hj : n.Coprime j)
    (hirr : Irreducible (Polynomial.cyclotomic n K)) :
    ∃ σ : L ≃ₐ[K] L, σ ζ = ζ ^ j := by
  have := hζ.neZero'
  have : NeZero (n : K) := ⟨fun hn ↦
    (NeZero.ne (n : L)) (by simpa using congrArg (algebraMap K L) hn)⟩
  have hpow : IsPrimitiveRoot (ζ ^ j) n := hζ.pow_of_coprime j hj.symm
  have hconj : IsConjRoot K (ζ ^ j) ζ := by
    rw [isConjRoot_def, (hpow.minpoly_eq_cyclotomic_of_irreducible hirr).symm,
      (hζ.minpoly_eq_cyclotomic_of_irreducible hirr).symm]
  exact hconj.exists_algEquiv

/-- A character of a group of order `n` takes values whose `n`-th power is `1`. -/
theorem _root_.MonoidHom.apply_pow_eq_one_of_card_eq {n : ℕ} {G M : Type*} [Group G] [Monoid M]
    (χ : G →* M) (hG : Nat.card G = n) (g : G) : χ g ^ n = 1 := by
  rw [← map_pow, ← hG, pow_card_eq_one', map_one]

/-- A character of a group of prime order `p` sends every element outside its kernel to a
primitive `p`-th root of unity. -/
theorem _root_.MonoidHom.isPrimitiveRoot_apply_of_card_eq_prime {p : ℕ} [Fact p.Prime]
    {G M : Type*} [Group G] [CommMonoid M] (χ : G →* M) (hG : Nat.card G = p) {g : G}
    (hg : χ g ≠ 1) : IsPrimitiveRoot (χ g) p :=
  IsPrimitiveRoot.iff_orderOf.2 <| orderOf_eq_prime (χ.apply_pow_eq_one_of_card_eq hG g) hg

open Polynomial in
/-- If `R` has a primitive `n`-th root of unity, then a nonzero `a` with one `n`-th root `α` has
exactly `n` distinct `n`-th roots, namely `α` times the `n`-th roots of unity. This generalizes
Mathlib's `IsPrimitiveRoot.card_nthRootsFinset` from `a = 1`. -/
theorem _root_.IsPrimitiveRoot.card_nthRootsFinset_of_pow_eq {n : ℕ} {ζ α a : R}
    (hζ : IsPrimitiveRoot ζ n) (hα : α ^ n = a) (ha : a ≠ 0) : (nthRootsFinset n a).card = n := by
  classical
  rw [nthRootsFinset_def, Multiset.toFinset_card_of_nodup (hζ.nthRoots_nodup ha),
    hζ.card_nthRoots, ite_eq_left ⟨α, hα⟩]

open Polynomial in
/-- If `R` has a primitive `n`-th root of unity with `n ≠ 0`, then exactly `n` elements of `R`
have `n`-th power `1`. This is Mathlib's `IsPrimitiveRoot.card_nthRootsFinset` stated for the set
of solutions rather than the finset `nthRootsFinset n 1`. -/
theorem _root_.IsPrimitiveRoot.ncard_setOf_pow_eq_one {n : ℕ} {ζ : R} (hζ : IsPrimitiveRoot ζ n)
    (hn : n ≠ 0) : {x : R | x ^ n = 1}.ncard = n := by
  have h : {x : R | x ^ n = 1} = ↑(nthRootsFinset n (1 : R)) := by
    ext x
    simp [mem_nthRootsFinset (Nat.pos_of_ne_zero hn)]
  rw [h, Set.ncard_coe_finset, hζ.card_nthRootsFinset]

/-- If `q²` is a primitive `l`-th root of unity with `l > 0`, then `q^(l(l+1)) = (-1)^(l+1)`: for
even `l`, `q^l = (q²)^(l/2) = -1`, while for odd `l` the exponent `l(l+1)` is a multiple of
`2l`. -/
theorem _root_.IsPrimitiveRoot.pow_mul_add_one_eq_neg_one_pow {q : R} {l : ℕ}
    (hq : IsPrimitiveRoot (q ^ 2) l) (hl : 0 < l) : q ^ (l * (l + 1)) = (-1) ^ (l + 1) := by
  rcases Nat.even_or_odd l with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · -- `(q²)^k` is a primitive square root of unity, so `q^l = (q²)^k = -1`.
    have hk : 0 < k := by omega
    have h2 : IsPrimitiveRoot ((q ^ 2) ^ k) 2 := by
      have := hq.pow_of_dvd hk.ne' ⟨2, by ring⟩
      rwa [← two_mul, Nat.mul_div_cancel _ hk] at this
    have hql : q ^ (k + k) = -1 := by rw [← h2.eq_neg_one_of_two_right]; ring
    rw [pow_mul, hql]
  · -- For odd `l = 2k + 1`, `q^(l(l+1)) = ((q²)^l)^(k+1) = 1`, and `l + 1` is even.
    rw [show (2 * k + 1) * (2 * k + 1 + 1) = 2 * (2 * k + 1) * (k + 1) by ring, pow_mul, pow_mul,
      hq.pow_eq_one, one_pow, (show Even (2 * k + 1 + 1) from ⟨k + 1, by ring⟩).neg_one_pow]

/-- If `q²` is a primitive `l`-th root of unity with `l > 0`, then `(-1)^l q^(l(l-1)) = -1`. -/
theorem _root_.IsPrimitiveRoot.neg_one_pow_mul_pow_mul_sub_one_eq_neg_one {q : R} {l : ℕ}
    (hq : IsPrimitiveRoot (q ^ 2) l) (hl : 0 < l) : (-1) ^ l * q ^ (l * (l - 1)) = -1 := by
  have h : q ^ (l * (l - 1)) = (-1) ^ (l + 1) := by
    rw [← hq.pow_mul_add_one_eq_neg_one_pow hl, show l + 1 = l - 1 + 2 by omega, mul_add, pow_add,
      mul_comm l 2, pow_mul q 2, hq.pow_eq_one, mul_one]
  rw [h, ← pow_add, Odd.neg_one_pow ⟨l, by ring⟩]

/-- **The cyclotomic character from the action on `ζ`.** An automorphism has cyclotomic character
`k` modulo `m` exactly when it raises the primitive `m`-th root of unity `ζ` to the `k`-th
power. -/
theorem _root_.IsPrimitiveRoot.coe_autToPow_eq_natCast_iff {K M : Type*} [CommRing K]
    [CommRing M] [IsDomain M] [Algebra K M] {m : ℕ} [NeZero m] {ζ : M}
    (hζ : IsPrimitiveRoot ζ m) {x : M ≃ₐ[K] M} {k : ℕ} :
    (hζ.autToPow K x : ZMod m) = k ↔ x ζ = ζ ^ k := by
  rw [← hζ.autToPow_spec K x, (hζ.isOfFinOrder (NeZero.ne _)).pow_eq_pow_iff_modEq,
    ← hζ.eq_orderOf, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]

/-- **The cyclotomic character detects fixing `ζ`.** `autToPow` sends `x` to `1` exactly when `x`
fixes the chosen primitive root, since `autToPow` is defined by the power `x` sends it to. -/
@[simp]
theorem _root_.IsPrimitiveRoot.autToPow_eq_one_iff {K M : Type*} [CommRing K] [CommRing M]
    [IsDomain M] [Algebra K M] {m : ℕ} [NeZero m] {ζ : M} (hζ : IsPrimitiveRoot ζ m)
    (x : M ≃ₐ[K] M) : hζ.autToPow K x = 1 ↔ x ζ = ζ := by
  rw [← Units.val_eq_one, ← Nat.cast_one, hζ.coe_autToPow_eq_natCast_iff, pow_one]

/-- **The cyclotomic character detects inverting `ζ`.** `autToPow` sends `x` to `-1` exactly when
`x` inverts the chosen primitive root. -/
@[simp]
theorem _root_.IsPrimitiveRoot.autToPow_eq_neg_one_iff {K M : Type*} [CommRing K] [Field M]
    [Algebra K M] {m : ℕ} [NeZero m] {ζ : M} (hζ : IsPrimitiveRoot ζ m) (x : M ≃ₐ[K] M) :
    hζ.autToPow K x = -1 ↔ x ζ = ζ⁻¹ := by
  have hinv : ζ ^ (m - 1) = ζ⁻¹ := eq_inv_of_mul_eq_one_left <| by
    rw [← pow_succ, Nat.sub_add_cancel (NeZero.pos m), hζ.pow_eq_one]
  rw [Units.ext_iff, Units.val_neg, Units.val_one, ← hinv, ← hζ.coe_autToPow_eq_natCast_iff,
    Nat.cast_sub (NeZero.pos m), ZMod.natCast_self, Nat.cast_one, zero_sub]

/-- A multiplicative map inverts every `n`-th root of unity as soon as it inverts a primitive
one. -/
theorem _root_.IsPrimitiveRoot.forall_apply_eq_inv_iff {n : ℕ} [NeZero n] {M G : Type*} [Field M]
    [FunLike G M M] [MonoidHomClass G M M] {ζ : M} (hζ : IsPrimitiveRoot ζ n) (σ : G) :
    (∀ x : M, x ^ n = 1 → σ x = x⁻¹) ↔ σ ζ = ζ⁻¹ := by
  refine ⟨fun h ↦ h ζ hζ.pow_eq_one, fun h x hx ↦ ?_⟩
  obtain ⟨k, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hx
  rw [map_pow, h, inv_pow]

/-- **The cyclotomic character modulo a divisor.** Let `d ∣ m`. An automorphism has cyclotomic
character congruent to `k` modulo `d` exactly when it raises the primitive `d`-th root of unity
`ζ ^ (m / d)` to the `k`-th power. -/
theorem _root_.IsPrimitiveRoot.cast_autToPow_eq_natCast_iff {K M : Type*} [CommRing K]
    [CommRing M] [IsDomain M] [Algebra K M] {m d : ℕ} [NeZero m] (hd : d ∣ m) {ζ : M}
    (hζ : IsPrimitiveRoot ζ m) {x : M ≃ₐ[K] M} {k : ℕ} :
    ((hζ.autToPow K x : ZMod m).cast : ZMod d) = k ↔ x (ζ ^ (m / d)) = (ζ ^ (m / d)) ^ k := by
  have : NeZero d := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne m) hd⟩
  have ht := hζ.pow_of_dvd (Nat.div_ne_zero_iff_of_dvd hd |>.2 ⟨NeZero.ne m, NeZero.ne d⟩)
    (Nat.div_dvd_of_dvd hd)
  rw [Nat.div_div_self hd (NeZero.ne m)] at ht
  -- The exponent of `x` on `ζ`, read modulo `d`, is the exponent of `x` on `ζ ^ (m / d)`.
  rw [ZMod.cast_eq_val, ← ht.coe_autToPow_eq_natCast_iff,
    (ht.coe_autToPow_eq_natCast_iff (k := (hζ.autToPow K x : ZMod m).val)).2]
  rw [map_pow, ← hζ.autToPow_spec K x, ← pow_mul, ← pow_mul, mul_comm]

/-- **The cyclotomic character of a restriction.** Let `E` be a normal intermediate field of a field
extension `L / K` containing a primitive `m`-th root of unity `ζ'`, and `d ∣ m`. If an automorphism
`κ` of `L` over `K` raises the `d`-th roots of unity to the `c`-th power, then the cyclotomic
character of its restriction to `E` is congruent to `c` modulo `d`. -/
theorem _root_.IsPrimitiveRoot.cast_autToPow_restrictNormalHom_eq {K L : Type*} [Field K] [Field L]
    [Algebra K L] {m : ℕ} [NeZero m] {E : IntermediateField K L} [Normal K E] {ζ' : E}
    (hζ' : IsPrimitiveRoot ζ' m) {d c : ℕ} (hd : d ∣ m) (κ : L ≃ₐ[K] L)
    (hκ : ∀ t : L, t ^ d = 1 → κ t = t ^ c) :
    ((hζ'.autToPow K (AlgEquiv.restrictNormalHom E κ) : ZMod m).cast : ZMod d) = c :=
  (hζ'.cast_autToPow_eq_natCast_iff hd).2 <| Subtype.ext <|
    (AlgEquiv.restrictNormalHom_apply E κ _).trans <| by
      rw [IntermediateField.coe_pow, IntermediateField.coe_pow]
      exact hκ _ (by rw [← pow_mul, Nat.div_mul_cancel hd,
        (IsPrimitiveRoot.coe_submonoidClass_iff.2 hζ').pow_eq_one])

/-- **Restriction reduces the cyclotomic character.** Let `E` be a normal subextension of `L / K`,
`ζ ∈ L` a primitive `n`-th root of unity and `ζ' ∈ E` a primitive `m`-th root of unity mapping to
`ζ ^ (n / m)`, where `m ∣ n`. If an automorphism `σ` of `L / K` raises `ζ` to the power `a`, then
its restriction to `E` raises `ζ'` to the power `a` modulo `m`. -/
theorem _root_.IsPrimitiveRoot.autToPow_restrictNormal {K E L : Type*} [Field K] [Field E]
    [Field L] [Algebra K E] [Algebra K L] [Algebra E L] [IsScalarTower K E L] [Normal K E]
    {m n : ℕ} [NeZero m] [NeZero n] (hmn : m ∣ n) {ζ : L} (hζ : IsPrimitiveRoot ζ n) {ζ' : E}
    (hζ' : IsPrimitiveRoot ζ' m) (h : algebraMap E L ζ' = ζ ^ (n / m)) (σ : L ≃ₐ[K] L) :
    hζ'.autToPow K (σ.restrictNormal E) = ZMod.unitsMap hmn (hζ.autToPow K σ) := by
  refine Units.ext ?_
  rw [ZMod.unitsMap_val, ← ZMod.natCast_zmod_val (hζ'.autToPow K (σ.restrictNormal E) : ZMod m)]
  refine ((hζ.cast_autToPow_eq_natCast_iff hmn).2 ?_).symm
  rw [← h, ← AlgEquiv.restrictNormal_commutes, ← map_pow, hζ'.autToPow_spec K]

/-- **Roots of unity only see the abelianization.** Two automorphisms with the same image in the
abelianization agree on every root of unity: on the roots of unity of order `d` they act through
the commutative group `(ZMod d)ˣ` (`IsPrimitiveRoot.autToPow`). -/
theorem _root_.AlgEquiv.apply_eq_apply_of_abelianization_of_eq {K M : Type*} [CommRing K]
    [CommRing M] [IsDomain M] [Algebra K M] {σ τ : M ≃ₐ[K] M}
    (h : Group.Abelianization.of σ = Group.Abelianization.of τ) {n : ℕ} (hn : n ≠ 0) {μ : M}
    (hμ : μ ^ n = 1) : σ μ = τ μ := by
  have : NeZero (orderOf μ) :=
    ⟨(isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero hn, hμ⟩).orderOf_pos.ne'⟩
  have hμ' := IsPrimitiveRoot.orderOf μ
  have h' := congrArg (Group.Abelianization.lift (hμ'.autToPow K)) h
  rw [Group.Abelianization.lift_apply_of, Group.Abelianization.lift_apply_of] at h'
  rw [← hμ'.autToPow_spec K σ, ← hμ'.autToPow_spec K τ, h']

/-- If `g` acts on a nonzero vector `v` by the scalar `μ`, and `μ ^ l = 1` forces `g ^ l = 1`, then
`μ` is a primitive root of unity of order the order of `g`. -/
theorem isPrimitiveRoot_orderOf_of_smul_eq {G K M : Type*} [Monoid G] [CommRing K] [IsDomain K]
    [AddCommGroup M] [Module K M] [Module.IsTorsionFree K M] [MulAction G M] [SMulCommClass G K M]
    {g : G} {v : M} {μ : K} (hv : v ≠ 0) (hg : g • v = μ • v)
    (h : ∀ l : ℕ, μ ^ l = 1 → g ^ l = 1) : IsPrimitiveRoot μ (orderOf g) := by
  refine ⟨(smul_left_inj hv).1 ?_, fun l hl ↦ orderOf_dvd_of_pow_eq_one (h l hl)⟩
  rw [← pow_smul_eq_of_smul_eq hg, pow_orderOf_eq_one, one_smul, one_smul]

open Polynomial in
/-- **The product of the `n`-th roots of unity.** If `ζ` is a primitive `n`-th root of unity in an
integral domain and `0 < n`, then `∏ i < n, ζ ^ i = (-1) ^ (n + 1)`: up to the sign `(-1) ^ n`, it
is the constant term of `X ^ n - 1 = ∏ i < n, (X - ζ ^ i)`. -/
theorem _root_.IsPrimitiveRoot.prod_range_pow_eq_neg_one_pow {n : ℕ} {ζ : R}
    (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) : ∏ i ∈ Finset.range n, ζ ^ i = (-1) ^ (n + 1) := by
  have h0 := congrArg (eval 0) (X_pow_sub_C_eq_prod hζ hn (one_pow n))
  simp only [eval_sub, eval_pow, eval_X, eval_C, zero_pow hn.ne', zero_sub, eval_prod, mul_one,
    Finset.prod_neg, Finset.card_range] at h0
  calc ∏ i ∈ Finset.range n, ζ ^ i
      = ((-1) ^ n * (-1) ^ n) * ∏ i ∈ Finset.range n, ζ ^ i := by
        rw [← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    _ = (-1) ^ (n + 1) := by rw [mul_assoc, ← h0, pow_succ]

open Polynomial in
/-- **Factorization of `u ^ n - v ^ n` over the powers of a primitive root.** For `0 < n` and a
primitive `n`-th root of unity `ζ` in an integral domain, the product of `u - ζ ^ i * v` over
`i < n` equals `u ^ n - v ^ n`. -/
theorem _root_.IsPrimitiveRoot.prod_sub_pow_mul {n : ℕ} {ζ : R} (hζ : IsPrimitiveRoot ζ n)
    (hn : 0 < n) (u v : R) : ∏ i ∈ Finset.range n, (u - ζ ^ i * v) = u ^ n - v ^ n := by
  have h := congrArg (eval u) (X_pow_sub_C_eq_prod hζ hn (rfl : v ^ n = v ^ n))
  simpa [eval_prod] using h.symm

open Polynomial in
/-- **Reciprocal cyclotomic factorization of `1 - X ^ n`.** If `ζ` is a primitive `n`-th root of
unity in an integral domain `R` and `0 < n`, then `1 - X ^ n` is the product over `i < n` of the
linear Euler factors `1 - C (ζ ^ i) * X` in `R[X]`. The positivity hypothesis `0 < n` is needed
because at `n = 0` the empty product is `1` while `1 - X ^ 0 = 0`. -/
theorem _root_.IsPrimitiveRoot.prod_one_sub_pow_mul_X {n : ℕ} {ζ : R} (hζ : IsPrimitiveRoot ζ n)
    (hn : 0 < n) : ∏ i ∈ Finset.range n, (1 - C (ζ ^ i) * X) = 1 - X ^ n := by
  simpa using (hζ.map_of_injective C_injective).prod_sub_pow_mul hn 1 X

/-- **Scalar product of `1 - ζ ^ i * z` over the powers of a primitive root.** For `0 < n` and a
primitive `n`-th root of unity `ζ` in an integral domain `R`, the product of `1 - ζ ^ i * z` over
`i < n` equals `1 - z ^ n`. -/
theorem _root_.IsPrimitiveRoot.prod_one_sub_pow_mul {n : ℕ} {ζ : R} (hζ : IsPrimitiveRoot ζ n)
    (hn : 0 < n) (z : R) : ∏ i ∈ Finset.range n, (1 - ζ ^ i * z) = 1 - z ^ n := by
  rw [hζ.prod_sub_pow_mul hn, one_pow]

/-- **Factorization of `1 - ζ ^ (b * n)` into differences.** If `ζ` is a primitive `m * n`-th root
of unity in an integral domain `R` with `0 < m` and `0 < n`, then `1 - ζ ^ (b * n)` is the product
of the differences `1 - ζ ^ (b + j * m)` over `j < n`. -/
theorem _root_.IsPrimitiveRoot.prod_one_sub_pow_add_mul {m n : ℕ} {ζ : R}
    (hζ : IsPrimitiveRoot ζ (m * n)) (hm : 0 < m) (hn : 0 < n) (b : ℕ) :
    ∏ j ∈ Finset.range n, (1 - ζ ^ (b + j * m)) = 1 - ζ ^ (b * n) := by
  have h := (hζ.pow (Nat.mul_pos hm hn) rfl).prod_one_sub_pow_mul hn (ζ ^ b)
  rw [← pow_mul] at h
  rw [← h]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← pow_mul, ← pow_add, add_comm, mul_comm m j]


open Polynomial in
/-- **Divisibility by `X ^ n - 1` from the roots of unity.** If `ζ` is a primitive `n`-th root of
unity in a domain `L` into which `K` embeds (a faithful `K`-algebra) and a polynomial `p` over `K`
vanishes at every power `ζ ^ r`, `r < n`, then `X ^ n - 1` divides `p`. -/
theorem _root_.IsPrimitiveRoot.X_pow_sub_one_dvd_of_forall_aeval_pow_eq_zero {K L : Type*}
    [CommRing K] [CommRing L] [IsDomain L] [Algebra K L] [FaithfulSMul K L] {ζ : L} {n : ℕ}
    (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) {p : K[X]} (hp : ∀ r < n, aeval (ζ ^ r) p = 0) :
    X ^ n - 1 ∣ p := by
  have : NeZero n := ⟨hn.ne'⟩
  exact (X_pow_sub_one_dvd_iff_forall_eval₂_eq_zero _ _
    (FaithfulSMul.algebraMap_injective K L) hn hζ).mpr
    fun z hz ↦ by
      obtain ⟨r, hr, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz; simpa only [aeval_def] using hp r hr

open Polynomial in
/-- **Vanishing at an element of finite order from the roots of unity.** If `ζ` is a primitive
`n`-th root of unity in a domain `L` into which `K` embeds (a faithful `K`-algebra) and a
polynomial `p` over `K` vanishes at every power `ζ ^ r`, `r < n`, then `p` vanishes at every `σ`
with `σ ^ n = 1` in a `K`-algebra. -/
theorem _root_.IsPrimitiveRoot.aeval_eq_zero_of_forall_aeval_pow_eq_zero {K L A : Type*}
    [CommRing K] [CommRing L] [IsDomain L] [Algebra K L] [FaithfulSMul K L] [Ring A]
    [Algebra K A] {ζ : L} {n : ℕ}
    (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) {σ : A} (hσ : σ ^ n = 1) {p : K[X]}
    (hp : ∀ r < n, aeval (ζ ^ r) p = 0) : aeval σ p = 0 := by
  obtain ⟨q, rfl⟩ := hζ.X_pow_sub_one_dvd_of_forall_aeval_pow_eq_zero hn hp
  simp [hσ]

open Polynomial in
/-- **Products over the `n`-th roots of unity.** If `ζ` is a primitive `n`-th root of unity in an
integral domain `R`, a product over the `n`-th roots of unity in `R` is the product over the
powers `ζ ^ i` with `i < n`. -/
theorem _root_.IsPrimitiveRoot.prod_nthRootsFinset_eq_prod_range {M : Type*} [CommMonoid M]
    {n : ℕ} {ζ : R} (hζ : IsPrimitiveRoot ζ n) (f : R → M) :
    ∏ μ ∈ nthRootsFinset n (1 : R), f μ = ∏ i ∈ Finset.range n, f (ζ ^ i) := by
  classical
  have hval : (nthRootsFinset n (1 : R)).val = nthRoots n 1 := by
    rw [nthRootsFinset, Multiset.toFinset_val, hζ.nthRoots_one_nodup.dedup]
  rw [Finset.prod_eq_multiset_prod, hval, hζ.nthRoots_eq (one_pow n), Multiset.map_map,
    Finset.prod_eq_multiset_prod, Finset.range_val]
  simp

open Polynomial in
/-- **Homogeneous factorization of `X ^ n - a ^ n`.** If `ζ` is a primitive `n`-th root of unity
in an integral domain `R` and `0 < n`, then for every `a : R` the product of the linear
polynomials `μ X - a` over the `n`-th roots of unity `μ` is `(-1) ^ (n - 1) (X ^ n - a ^ n)`. -/
theorem _root_.IsPrimitiveRoot.prod_nthRootsFinset_C_mul_X_sub_C {n : ℕ} {ζ : R}
    (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) (a : R) :
    ∏ μ ∈ nthRootsFinset n (1 : R), (C μ * X - C a) = (-1) ^ (n - 1) * (X ^ n - C (a ^ n)) := by
  -- Factor `Y ^ n - X ^ n` over `R[X]` and evaluate at `Y = a`.
  have key := congrArg (eval (C a)) <| X_pow_sub_C_eq_prod (R := R[X])
    (hζ.map_of_injective C_injective) hn (α := X) (a := X ^ n) rfl
  simp only [eval_sub, eval_pow, eval_X, eval_C, eval_prod, ← map_pow] at key
  rw [hζ.prod_nthRootsFinset_eq_prod_range]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hneg : ∏ i ∈ Finset.range (k + 1), (C (ζ ^ i) * X - C a) =
      (-1) ^ (k + 1) * ∏ i ∈ Finset.range (k + 1), (C a - C (ζ ^ i) * X) := by
    simp_rw [← neg_sub (C a), Finset.prod_neg, Finset.card_range]
  rw [hneg, ← key, map_pow, Nat.add_sub_cancel]
  ring

open Polynomial in
/-- **The homogeneous factorization, root by root.** If `ζ` is a primitive `n`-th root of unity
in an integral domain `R` and `0 < n`, then for every multiset `s` of elements of `R`,
`∏_{μ ^ n = 1} (∏_{α ∈ s} (X - α))(μ X) = (-1) ^ ((n - 1) |s|) ∏_{α ∈ s} (X ^ n - α ^ n)`. Each
`α ∈ s` contributes one factor `IsPrimitiveRoot.prod_nthRootsFinset_C_mul_X_sub_C`. -/
theorem _root_.IsPrimitiveRoot.prod_nthRootsFinset_multiset_prod_comp {n : ℕ} {ζ : R}
    (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) (s : Multiset R) :
    ∏ μ ∈ nthRootsFinset n (1 : R), (s.map fun α ↦ X - C α).prod.comp (C μ * X) =
      (-1) ^ ((n - 1) * Multiset.card s) * (s.map fun α ↦ X - C (α ^ n)).prod.comp (X ^ n) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons α s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, mul_comp, sub_comp, X_comp, C_comp,
      Finset.prod_mul_distrib, hζ.prod_nthRootsFinset_C_mul_X_sub_C hn, ih, Multiset.card_cons]
    ring

open Polynomial in
/-- Over a domain `R` in which `(n : R) ≠ 0`, `R` contains a primitive `n`-th root of unity if and
only if `X ^ n - 1` splits over `R`. -/
theorem _root_.IsPrimitiveRoot.exists_iff_splits_X_pow_sub_one {n : ℕ} [NeZero (n : R)] :
    (∃ ζ : R, IsPrimitiveRoot ζ n) ↔ (X ^ n - 1 : R[X]).Splits := by
  have hn : 0 < n := NeZero.pos_of_neZero_natCast R
  refine ⟨fun ⟨ζ, hζ⟩ ↦ ?_, fun hsplits ↦ ?_⟩
  · rw [X_pow_sub_one_eq_prod hn hζ]
    exact .prod fun _ _ ↦ .X_sub_C _
  have hcyc_deg : (cyclotomic n R).degree ≠ 0 := (degree_cyclotomic_pos n R hn).ne'
  obtain ⟨ζ, hζ⟩ := (hsplits.of_dvd (by simpa only [map_one] using X_pow_sub_C_ne_zero hn (1 : R))
    (cyclotomic.dvd_X_pow_sub_one n R)).exists_eval_eq_zero hcyc_deg
  exact ⟨ζ, isRoot_cyclotomic_iff.mp hζ⟩

open Polynomial in
/-- The `m`-th iterate of `(X + 1) ^ q - 1`, which is `(X + 1) ^ q ^ m - 1`, splits over every
domain containing a primitive `q ^ m`-th root of unity. -/
theorem _root_.IsPrimitiveRoot.splits_map_iterate_X_add_one_pow_sub_one (S : Type*) [CommRing S]
    [Algebra S R] {q m : ℕ} {ζ : R} (hζ : IsPrimitiveRoot ζ (q ^ m)) :
    ((((X + 1) ^ q - 1 : S[X]).comp^[m] X).map (algebraMap S R)).Splits := by
  have h : (X ^ q ^ m - 1 : R[X]).Splits := by
    obtain h₀ | h₀ := eq_zero_or_neZero (q ^ m)
    · simp [h₀]
    · have := hζ.neZero'
      exact IsPrimitiveRoot.exists_iff_splits_X_pow_sub_one.mp ⟨ζ, hζ⟩
  simpa using h.comp_X_add_C 1

open Polynomial in
/-- If the `m`-th iterate of `(X + 1) ^ q - 1`, which is `(X + 1) ^ q ^ m - 1`, splits over a domain
`R` in which `(q ^ m : R) ≠ 0`, then `R` has enough roots of unity of order `q ^ m`. -/
theorem hasEnoughRootsOfUnity_of_splits_map_iterate_X_add_one_pow_sub_one {S : Type*} [CommRing S]
    [Algebra S R] {q m : ℕ} [NeZero ((q ^ m : ℕ) : R)]
    (h : ((((X + 1) ^ q - 1 : S[X]).comp^[m] X).map (algebraMap S R)).Splits) :
    HasEnoughRootsOfUnity R (q ^ m) :=
  have : NeZero (q ^ m) := .of_neZero_natCast R
  ⟨IsPrimitiveRoot.exists_iff_splits_X_pow_sub_one.mpr (by simpa using h.comp_X_sub_C 1),
    rootsOfUnity.isCyclic _ _⟩

end TauCeti
