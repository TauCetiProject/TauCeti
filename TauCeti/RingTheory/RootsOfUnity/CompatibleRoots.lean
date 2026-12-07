/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Data.Nat.ChineseRemainder
import TauCeti.Data.ZMod.Divisibility

/-!
# Compatible systems of primitive roots of unity

A `p`-th root of a primitive `p ^ k`-th root of unity is a primitive `p ^ (k + 1)`-th root of
unity whenever `k ≠ 0`. Iterating a choice of `p`-th roots in an algebraically closed
field therefore produces a sequence `ρ 0, ρ 1, …` with `ρ (n + 1) ^ p = ρ n` and `ρ n` primitive
of order `p ^ (n + 1)`, as soon as `ρ 0` is a primitive `p`-th root of unity. Such a compatible
system fixes generators of all levels of the `p`-power cyclotomic tower over any subfield at
once, so that the norm maps between the levels can be computed on these generators.

The sequence is a choice. Compatible lifts exist but are not unique (the primitive ninth roots
`ζ₉` and `ζ₉⁴` have the same cube `ζ₉³`), and independently chosen primitive roots of the right
orders are in general not compatible.

A compatible system of primitive roots of unity of all orders
(`TauCeti.IsCompatiblePrimitiveRoots`) is a family `ζ : ℕ → M` such that `ζ m` is a primitive
`m`-th root of unity for `m ≠ 0`, `ζ (a * b) = ζ a * ζ b` for coprime `a` and `b`, and
`ζ (p ^ (k + 1)) ^ p = ζ (p ^ k)` for every prime `p`. At every order `n ≠ 0` such a family is the
product of its values at the prime-power parts of `n`. For `m ∣ n ≠ 0`, `ζ m = ζ n ^ e` for the
residue `e = TauCeti.cyclotomicTransitionExponent m n` modulo `n` that is congruent to
`p ^ (v_p(n) - v_p(m))` modulo `p ^ v_p(n)` for every prime `p`; this residue does not depend on the
system, and it is in general not `n / m`. For a prime `p` and `m = p ^ k * m' ≠ 0` with `p ∤ m'`,
the exponent of `m → p * m` is the residue congruent to `p` modulo `p ^ (k + 1)` and to `1` modulo
`m'`. These exponents compose along `l ∣ m ∣ n`; they define the transitions between the
cyclotomic algebras of different orders.

## Main definitions and results

* `IsPrimitiveRoot.of_pow`: if `ζ ^ p` is a primitive `p ^ k`-th root of unity with `k ≠ 0`,
  then `ζ` is a primitive `p ^ (k + 1)`-th root of unity.
* `IsPrimitiveRoot.mul_of_coprime`: a product of primitive roots of unity of coprime orders is a
  primitive root of unity of the product order.
* `TauCeti.compatibleCyclotomicRoot p M`: a chosen sequence of `p`-power roots of unity in `M`.
* `TauCeti.compatibleCyclotomicRoot_succ_pow`: `ρ (n + 1) ^ p = ρ n`.
* `TauCeti.isPrimitiveRoot_compatibleCyclotomicRoot`: `ρ n` is a primitive `p ^ (n + 1)`-th root
  of unity.
* `TauCeti.IsCompatiblePrimitiveRoots`: compatible systems of primitive roots of unity of all
  orders, and `TauCeti.IsCompatiblePrimitiveRoots.of_prime_pow`, which checks primitivity at primes
  only.
* `TauCeti.cyclotomicTransitionExponent m n`: the transition exponent, a residue modulo `n`,
  characterized by `TauCeti.eq_cyclotomicTransitionExponent_iff`.
* `TauCeti.IsCompatiblePrimitiveRoots.pow_cyclotomicTransitionExponent`: for `m ∣ n ≠ 0`,
  `ζ n ^ e = ζ m`; by
  `TauCeti.IsCompatiblePrimitiveRoots.eq_cyclotomicTransitionExponent_iff_pow_eq`, `e` is the only
  residue with this property.
* `TauCeti.eq_cyclotomicTransitionExponent_prime_mul_iff`: the exponent of a prime edge.
* `TauCeti.cyclotomicTransitionExponent_self`,
  `TauCeti.cyclotomicTransitionExponent_mul_cyclotomicTransitionExponent`: identity and
  composition.

## References

* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*, Essential Number
  Theory 4 (2025), §9.
* S. Garoufalidis, P. Scholze, C. Wheeler and D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241v2 (2025), §1.3, pp. 5–6.
* F. Wagner, *q-Hodge filtrations, Habiro cohomology, and ku*, PhD thesis, §2.2, item 2.11, p. 31.
-/

public section

namespace IsPrimitiveRoot

variable {M : Type*} [CommMonoid M] {p k : ℕ} {ζ : M}

/-- A `p`-th root of a primitive `p ^ k`-th root of unity, with `k ≠ 0`, is a primitive
`p ^ (k + 1)`-th root of unity. The exponent `k ≠ 0` is needed: `1` is a `p`-th root of the
primitive first root of unity `1`. -/
theorem of_pow (hk : k ≠ 0) (h : IsPrimitiveRoot (ζ ^ p) (p ^ k)) :
    IsPrimitiveRoot ζ (p ^ (k + 1)) := by
  refine ⟨by rw [pow_succ', pow_mul, h.pow_eq_one], fun l hl ↦ ?_⟩
  obtain ⟨m, rfl⟩ : p ^ k ∣ l := h.dvd_of_pow_eq_one l (by rw [← pow_mul, mul_comm, pow_mul, hl,
    one_pow])
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have hm : p ^ (j + 1) ∣ p ^ j * m := h.dvd_of_pow_eq_one _ (by
    rw [← pow_mul, ← mul_assoc, ← pow_succ', hl])
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  rw [pow_succ] at hm
  rw [pow_succ _ (j + 1)]
  exact mul_dvd_mul_left _ (Nat.dvd_of_mul_dvd_mul_left (pow_pos (Nat.pos_of_ne_zero hp) j) hm)

/-- The product of a primitive `a`-th and a primitive `b`-th root of unity, for coprime `a` and
`b`, is a primitive `a * b`-th root of unity. -/
theorem mul_of_coprime {ξ : M} {a b : ℕ} (hζ : IsPrimitiveRoot ζ a) (hξ : IsPrimitiveRoot ξ b)
    (h : a.Coprime b) : IsPrimitiveRoot (ζ * ξ) (a * b) := by
  rw [hζ.eq_orderOf, hξ.eq_orderOf] at h ⊢
  rw [IsPrimitiveRoot.iff_orderOf, (Commute.all ζ ξ).orderOf_mul_eq_mul_orderOf_of_coprime h]

end IsPrimitiveRoot

namespace TauCeti

/-- A chosen compatible system of `p`-power roots of unity in `M`: `ρ 0` is a chosen primitive
`p`-th root of unity and `ρ (n + 1)` is a chosen `p`-th root of `ρ n`. In an algebraically closed
field in which `p` is nonzero, `ρ n` is a primitive `p ^ (n + 1)`-th root of unity
(`isPrimitiveRoot_compatibleCyclotomicRoot`) and `ρ (n + 1) ^ p = ρ n`
(`compatibleCyclotomicRoot_succ_pow`). -/
noncomputable def compatibleCyclotomicRoot (p : ℕ) (M : Type*) [CommMonoid M] : ℕ → M
  | 0 => Classical.epsilon fun z : M => IsPrimitiveRoot z p
  | n + 1 => Classical.epsilon fun w : M => w ^ p = compatibleCyclotomicRoot p M n

variable {p : ℕ}

/-- The level-zero root is the chosen primitive `p`-th root of unity. -/
theorem compatibleCyclotomicRoot_zero (M : Type*) [CommMonoid M] :
    compatibleCyclotomicRoot p M 0 = Classical.epsilon fun z : M => IsPrimitiveRoot z p :=
  (rfl)

/-- The root at level `n + 1` is the chosen `p`-th root of the root at level `n`. -/
theorem compatibleCyclotomicRoot_succ (M : Type*) [CommMonoid M] (n : ℕ) :
    compatibleCyclotomicRoot p M (n + 1) =
      Classical.epsilon fun w : M => w ^ p = compatibleCyclotomicRoot p M n :=
  (rfl)

/-- The chosen level-zero root is a primitive `p`-th root of unity whenever one exists. -/
theorem isPrimitiveRoot_compatibleCyclotomicRoot_zero {M : Type*} [CommMonoid M]
    [HasEnoughRootsOfUnity M p] : IsPrimitiveRoot (compatibleCyclotomicRoot p M 0) p := by
  rw [compatibleCyclotomicRoot_zero]
  exact Classical.epsilon_spec (HasEnoughRootsOfUnity.exists_isPrimitiveRoot M p)

/-- For `p = 2` the chosen level-zero root is `-1`. -/
theorem compatibleCyclotomicRoot_two_zero {R : Type*} [CommRing R] [NoZeroDivisors R]
    [HasEnoughRootsOfUnity R 2] : compatibleCyclotomicRoot 2 R 0 = -1 :=
  isPrimitiveRoot_compatibleCyclotomicRoot_zero.eq_neg_one_of_two_right

variable {K : Type*} [Field K] [IsAlgClosed K]

/-- Consecutive chosen roots are compatible: `ρ (n + 1) ^ p = ρ n`. -/
@[simp]
theorem compatibleCyclotomicRoot_succ_pow [NeZero p] (n : ℕ) :
    compatibleCyclotomicRoot p K (n + 1) ^ p = compatibleCyclotomicRoot p K n := by
  rw [compatibleCyclotomicRoot_succ K n]
  exact Classical.epsilon_spec (IsAlgClosed.exists_pow_nat_eq _ (Nat.pos_of_neZero p))

/-- The chosen roots are compatible across several levels: `ρ (n + k) ^ (p ^ k) = ρ n`. -/
theorem compatibleCyclotomicRoot_add_pow [NeZero p] (n k : ℕ) :
    compatibleCyclotomicRoot p K (n + k) ^ (p ^ k) = compatibleCyclotomicRoot p K n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, pow_succ', pow_mul, compatibleCyclotomicRoot_succ_pow, ih]

/-- The chosen root at level `n` is a primitive `p ^ (n + 1)`-th root of unity. Level zero has
order `p`, not `1`. -/
theorem isPrimitiveRoot_compatibleCyclotomicRoot [NeZero (p : K)] (n : ℕ) :
    IsPrimitiveRoot (compatibleCyclotomicRoot p K n) (p ^ (n + 1)) := by
  induction n with
  | zero => simpa using isPrimitiveRoot_compatibleCyclotomicRoot_zero
  | succ n ih =>
    have : NeZero p := .of_neZero_natCast K
    rw [← compatibleCyclotomicRoot_succ_pow (K := K) n] at ih
    exact ih.of_pow n.succ_ne_zero

/-! ### Compatible systems of roots of unity of all orders -/

section AllOrders

variable {M : Type*} [CommMonoid M]

/-- A family `ζ : ℕ → M` is a *compatible system of primitive roots of unity* when `ζ m` is a
primitive `m`-th root of unity for every `m ≠ 0`, `ζ (a * b) = ζ a * ζ b` for coprime `a` and `b`,
and `ζ (p ^ (k + 1)) ^ p = ζ (p ^ k)` for every prime `p` and every `k`. -/
structure IsCompatiblePrimitiveRoots (ζ : ℕ → M) : Prop where
  /-- Every `ζ m` with `m ≠ 0` is a primitive `m`-th root of unity. -/
  isPrimitiveRoot {m : ℕ} (hm : m ≠ 0) : IsPrimitiveRoot (ζ m) m
  /-- The roots of coprime orders `a` and `b` multiply to the root of order `a * b`. -/
  map_mul_of_coprime {a b : ℕ} (h : a.Coprime b) : ζ (a * b) = ζ a * ζ b
  /-- The `p`-th power of the root of order `p ^ (k + 1)` is the root of order `p ^ k`. -/
  apply_prime_pow_succ_pow {p : ℕ} (hp : p.Prime) (k : ℕ) : ζ (p ^ (k + 1)) ^ p = ζ (p ^ k)

/-- The transition exponent from the order `m` to the order `n`: the residue modulo `n` that is
congruent to `p ^ (v_p(n) - v_p(m))` modulo `p ^ v_p(n)` for every prime `p`, where `v_p` is the
`p`-adic valuation. For `m ∣ n ≠ 0` it is the residue `e` with `ζ n ^ e = ζ m` for every compatible
system `ζ` (`TauCeti.IsCompatiblePrimitiveRoots.pow_cyclotomicTransitionExponent`). -/
def cyclotomicTransitionExponent (m n : ℕ) : ZMod n :=
  (Nat.chineseRemainderOfFinset (fun p ↦ p ^ (n.factorization p - m.factorization p))
    (fun p ↦ p ^ n.factorization p) n.primeFactors
    (fun _ hp ↦ pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)
    (fun _ hp _ hq hpq ↦ Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq) hpq) : ℕ)

/-- The transition exponent from `m` to `n` is congruent to `p ^ (v_p(n) - v_p(m))` modulo
`p ^ v_p(n)` for every `p`. For `p` not a prime factor of `n` the modulus is `1`. -/
theorem cyclotomicTransitionExponent_val_modEq (m n p : ℕ) :
    (cyclotomicTransitionExponent m n).val ≡ p ^ (n.factorization p - m.factorization p)
      [MOD p ^ n.factorization p] := by
  by_cases hpn : p ∈ n.primeFactors
  · rw [cyclotomicTransitionExponent, ZMod.val_natCast]
    exact ((Nat.mod_modEq _ n).of_dvd (Nat.ordProj_dvd n p)).trans
      ((Nat.chineseRemainderOfFinset _ _ _ _ _).prop p hpn)
  · rw [Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization]), pow_zero]
    exact Nat.modEq_one

/-- A residue modulo `n ≠ 0` is the transition exponent from `m` to `n` exactly when it is
congruent to `p ^ (v_p(n) - v_p(m))` modulo `p ^ v_p(n)` for every prime `p`. -/
theorem eq_cyclotomicTransitionExponent_iff {m n : ℕ} [NeZero n] {x : ZMod n} :
    x = cyclotomicTransitionExponent m n ↔ ∀ p, p.Prime →
      x.val ≡ p ^ (n.factorization p - m.factorization p) [MOD p ^ n.factorization p] := by
  refine ⟨fun h p _ ↦ h ▸ cyclotomicTransitionExponent_val_modEq m n p, fun h ↦ ?_⟩
  refine ZMod.eq_of_forall_cast_eq_of_prime_pow_dvd fun p k hp _ hpk ↦ ?_
  rw [ZMod.cast_eq_val, ZMod.cast_eq_val, ZMod.natCast_eq_natCast_iff]
  exact ((h p hp).trans (cyclotomicTransitionExponent_val_modEq m n p).symm).of_dvd
    (pow_dvd_pow p ((hp.pow_dvd_iff_le_factorization (NeZero.ne n)).mp hpk))

/-- The transition exponent to the order `0` is `0`. -/
@[simp] theorem cyclotomicTransitionExponent_zero_right (m : ℕ) :
    cyclotomicTransitionExponent m 0 = 0 := by
  rw [cyclotomicTransitionExponent, Nat.cast_eq_zero, ← Nat.lt_one_iff]
  exact (Nat.chineseRemainderOfFinset_lt_prod _ _ _ _).trans_eq (by simp)

/-- The transition exponent from an order `n ≠ 0` to itself is `1`. -/
theorem cyclotomicTransitionExponent_self {n : ℕ} (hn : n ≠ 0) :
    cyclotomicTransitionExponent n n = 1 := by
  have : NeZero n := ⟨hn⟩
  refine (eq_cyclotomicTransitionExponent_iff.mpr fun p _ ↦ ?_).symm
  rw [Nat.sub_self, pow_zero, ZMod.val_one_eq_one_mod]
  exact (Nat.mod_modEq 1 n).of_dvd (Nat.ordProj_dvd n p)

/-- Transition exponents compose: for `l ∣ m ∣ n`, the exponent from `l` to `n` is the exponent from
`m` to `n` times the exponent from `l` to `m`. -/
theorem cyclotomicTransitionExponent_mul_cyclotomicTransitionExponent {l m n : ℕ}
    (hlm : l ∣ m) (hmn : m ∣ n) :
    cyclotomicTransitionExponent m n * ((cyclotomicTransitionExponent l m).val : ZMod n) =
      cyclotomicTransitionExponent l n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have : NeZero n := ⟨hn⟩
  have hm : m ≠ 0 := ne_zero_of_dvd_ne_zero hn hmn
  have hl : l ≠ 0 := ne_zero_of_dvd_ne_zero hm hlm
  refine eq_cyclotomicTransitionExponent_iff.mpr fun p _ ↦ ?_
  have hlm' := (Nat.factorization_le_iff_dvd hl hm).mpr hlm p
  have hmn' := (Nat.factorization_le_iff_dvd hm hn).mpr hmn p
  have h₁ := cyclotomicTransitionExponent_val_modEq m n p
  have h₂ : (cyclotomicTransitionExponent l m).val % n ≡
      p ^ (m.factorization p - l.factorization p) [MOD p ^ m.factorization p] :=
    ((Nat.mod_modEq _ n).of_dvd ((Nat.ordProj_dvd m p).trans hmn)).trans
      (cyclotomicTransitionExponent_val_modEq l m p)
  have h₃ := h₂.mul_left' (p ^ (n.factorization p - m.factorization p))
  rw [← pow_add, ← pow_add, Nat.sub_add_cancel hmn',
    Nat.sub_add_sub_cancel hmn' hlm'] at h₃
  rw [ZMod.val_mul, ZMod.val_natCast]
  exact ((Nat.mod_modEq _ n).of_dvd (Nat.ordProj_dvd n p)).trans ((h₁.mul_right _).trans h₃)

/-- **The exponent of a prime edge.** For a prime `p` and `m = p ^ k * m' ≠ 0` with `p ∤ m'`, the
transition exponent from `m` to `p * m` is the residue modulo `p * m` that is congruent to `p`
modulo `p ^ (k + 1)` and to `1` modulo `m'`. -/
theorem eq_cyclotomicTransitionExponent_prime_mul_iff {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0)
    {x : ZMod (p * m)} :
    x = cyclotomicTransitionExponent m (p * m) ↔
      x.val ≡ p [MOD p ^ (m.factorization p + 1)] ∧ x.val ≡ 1 [MOD ordCompl[p] m] := by
  have : NeZero (p * m) := ⟨mul_ne_zero hp.ne_zero hm⟩
  have hfac (q : ℕ) : (p * m).factorization q = p.factorization q + m.factorization q := by
    rw [Nat.factorization_mul hp.ne_zero hm, Finsupp.add_apply]
  have hself : (p * m).factorization p = m.factorization p + 1 := by
    rw [hfac, hp.factorization_self, add_comm]
  have hother {q : ℕ} (hq : q ≠ p) : (p * m).factorization q = m.factorization q := by
    rw [hfac, hp.factorization, Finsupp.single_eq_of_ne hq, zero_add]
  have hcompl {q : ℕ} (hq : q ≠ p) :
      (ordCompl[p] m).factorization q = m.factorization q := by
    rw [Nat.factorization_ordCompl, Finsupp.erase_ne hq]
  rw [eq_cyclotomicTransitionExponent_iff]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun h q _ ↦ ?_⟩
  · simpa [hself] using h p hp
  · rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_one]
    refine ZMod.eq_of_forall_cast_eq_of_prime_pow_dvd fun q k hq hk hqk ↦ ?_
    rw [ZMod.cast_natCast hqk, ZMod.cast_one hqk, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
    have hqp : q ≠ p := by
      rintro rfl
      exact Nat.not_dvd_ordCompl hp hm ((dvd_pow_self q hk).trans hqk)
    have h' := h q hq
    rw [hother hqp, Nat.sub_self, pow_zero] at h'
    refine h'.of_dvd (pow_dvd_pow q ?_)
    rw [← hcompl hqp]
    exact (hq.pow_dvd_iff_le_factorization (Nat.ordCompl_pos p hm).ne').mp hqk
  · rcases eq_or_ne q p with rfl | hqp
    · simpa [hself] using h.1
    · rw [hother hqp, Nat.sub_self, pow_zero]
      exact h.2.of_dvd (by rw [← hcompl hqp]; exact Nat.ordProj_dvd _ q)

namespace IsCompatiblePrimitiveRoots

variable {ζ : ℕ → M}

/-- A family that is multiplicative on coprime orders, primitive at primes and compatible along
`p`-th powers is a compatible system of primitive roots of unity. -/
theorem of_prime_pow (hmul : ∀ ⦃a b : ℕ⦄, a.Coprime b → ζ (a * b) = ζ a * ζ b)
    (hprim : ∀ ⦃p : ℕ⦄, p.Prime → IsPrimitiveRoot (ζ p) p)
    (hpow : ∀ ⦃p : ℕ⦄, p.Prime → ∀ k, ζ (p ^ (k + 1)) ^ p = ζ (p ^ k)) :
    IsCompatiblePrimitiveRoots ζ where
  isPrimitiveRoot {m} hm := by
    -- `ζ 1 = 1`, since `ζ 2 = ζ 1 * ζ 2` and `ζ 2` is a unit.
    have h₁ : ζ 1 = 1 := by
      have h2 := hmul (Nat.coprime_one_left 2)
      rw [one_mul] at h2
      exact ((hprim Nat.prime_two).isUnit (by norm_num)).mul_eq_right.mp h2.symm
    -- Primitivity at `p ^ (k + 1)` follows from primitivity at `p` along the `p`-th powers.
    have hpp {p : ℕ} (hp : p.Prime) (k : ℕ) : IsPrimitiveRoot (ζ (p ^ (k + 1))) (p ^ (k + 1)) := by
      induction k with
      | zero => simpa using hprim hp
      | succ k ih => exact IsPrimitiveRoot.of_pow k.succ_ne_zero (hpow hp (k + 1) ▸ ih)
    induction m using Nat.recOnPosPrimePosCoprime with
    | prime_pow p k hp hk =>
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      exact hpp hp k
    | zero => exact absurd rfl hm
    | one => exact h₁ ▸ IsPrimitiveRoot.one
    | coprime a b _ _ hab ha hb =>
      rw [hmul hab]
      exact (ha (left_ne_zero_of_mul hm)).mul_of_coprime (hb (right_ne_zero_of_mul hm)) hab
  map_mul_of_coprime h := hmul h
  apply_prime_pow_succ_pow hp k := hpow hp k

variable (hζ : IsCompatiblePrimitiveRoots ζ)
include hζ

/-- The root of order `1` is `1`. -/
theorem apply_one : ζ 1 = 1 :=
  IsPrimitiveRoot.one_right_iff.mp (hζ.isPrimitiveRoot one_ne_zero)

/-- At an order `n ≠ 0`, a compatible system is the product of its values at the prime-power parts
of `n`. -/
theorem apply_eq_prod_primeFactors {n : ℕ} (hn : n ≠ 0) :
    ζ n = ∏ p ∈ n.primeFactors, ζ (p ^ n.factorization p) := by
  rw [Nat.multiplicative_factorization ζ (fun _ _ h ↦ hζ.map_mul_of_coprime h) hζ.apply_one hn,
    Nat.prod_factorization_eq_prod_primeFactors]

/-- The compatibility along `p`-th powers, iterated: `ζ (p ^ (k + j)) ^ p ^ j = ζ (p ^ k)`. -/
theorem apply_prime_pow_add_pow {p : ℕ} (hp : p.Prime) (k j : ℕ) :
    ζ (p ^ (k + j)) ^ p ^ j = ζ (p ^ k) := by
  induction j with
  | zero => simp
  | succ j ih => rw [← add_assoc, pow_succ' p j, pow_mul, hζ.apply_prime_pow_succ_pow hp, ih]

/-- **The transition formula.** For `m ∣ n ≠ 0`, the root of order `m` is the power of the root of
order `n` by the transition exponent. -/
theorem pow_cyclotomicTransitionExponent {m n : ℕ} (h : m ∣ n) (hn : n ≠ 0) :
    ζ n ^ (cyclotomicTransitionExponent m n).val = ζ m := by
  have hm : m ≠ 0 := ne_zero_of_dvd_ne_zero hn h
  rw [hζ.apply_eq_prod_primeFactors hn, hζ.apply_eq_prod_primeFactors hm, ← Finset.prod_pow,
    Finset.prod_subset (Nat.primeFactors_mono h hn) fun p _ hp ↦ by
      rw [Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization]), pow_zero,
        hζ.apply_one]]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hle := (Nat.factorization_le_iff_dvd hm hn).mpr h p
  have hone := (hζ.isPrimitiveRoot (pow_ne_zero (n.factorization p) hp'.ne_zero)).pow_eq_one
  rw [pow_eq_pow_mod _ hone, cyclotomicTransitionExponent_val_modEq m n p, ← pow_eq_pow_mod _ hone]
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hle
  rw [hj, Nat.add_sub_cancel_left]
  exact hζ.apply_prime_pow_add_pow hp' _ _

/-- For `m ∣ n ≠ 0`, the transition exponent is the only residue `e` modulo `n` with
`ζ n ^ e = ζ m`. -/
theorem eq_cyclotomicTransitionExponent_iff_pow_eq {m n : ℕ} [NeZero n] (h : m ∣ n) {x : ZMod n} :
    x = cyclotomicTransitionExponent m n ↔ ζ n ^ x.val = ζ m := by
  refine ⟨fun hx ↦ hx ▸ hζ.pow_cyclotomicTransitionExponent h (NeZero.ne n), fun hx ↦ ?_⟩
  refine ZMod.val_injective n ((hζ.isPrimitiveRoot (NeZero.ne n)).pow_inj (ZMod.val_lt x)
    (ZMod.val_lt _) ?_)
  rw [hx, hζ.pow_cyclotomicTransitionExponent h (NeZero.ne n)]

end IsCompatiblePrimitiveRoots

end AllOrders

end TauCeti
