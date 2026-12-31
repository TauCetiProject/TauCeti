/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.Divisors

/-!
# Truncation sets

A *truncation set* is a set `S` of positive natural numbers that is closed under taking divisors.
Truncation sets index the coordinates of big Witt vectors: the big Witt ring `W_S(R)` has
underlying set `R ^ S`, and its ring structure is the one making the ghost components `w_n`,
`n ∈ S`, ring homomorphisms. The divisors of `p ^ (k - 1)` give the `p`-typical Witt vectors of
length `k`, and the set of all positive integers gives the full big Witt ring.

The empty set is a truncation set; a nonempty truncation set contains `1`.

## Main definitions

* `TauCeti.BigWitt.TruncationSet`: sets of positive integers closed under divisors.
* `TauCeti.BigWitt.TruncationSet.divisors m`: the finite truncation set `Div(m)` of divisors of
  `m`, the smallest truncation set containing `m` when `m ≠ 0`.
* `TauCeti.BigWitt.TruncationSet.powers p`: the truncation set of powers of a prime `p`, which
  indexes the `p`-typical Witt vectors.
* `TauCeti.BigWitt.TruncationSet.FiniteSubtruncation S`: the finite truncation sets contained
  in `S`.
* `S / n`: the truncation set `{e | n * e ∈ S}`, the indexing set for the target of the
  Frobenius `F_n : W_S(R) → W_{S/n}(R)`.
* `TauCeti.BigWitt.TruncationSet.withoutMultiples S N`: the elements of `S` divisible by no
  element of `N`.
* `⊥` and `⊤`: the empty truncation set and the set of all positive integers.
* `S ⊓ T`: the intersection of two truncation sets.

## References

* L. Hesselholt, *The big de Rham–Witt complex*, Acta Math. 214 (2015), §1.
-/

public section

namespace TauCeti.BigWitt

/-- A truncation set is a set of positive natural numbers closed under positive divisors.
The empty truncation set is allowed. -/
structure TruncationSet where
  /-- The underlying set of positive natural numbers. -/
  carrier : Set ℕ
  /-- Every element of a truncation set is positive. -/
  positive : ∀ n ∈ carrier, 0 < n
  /-- A truncation set contains every positive divisor of each of its elements. -/
  divisor_closed : ∀ {n d : ℕ}, n ∈ carrier → 0 < d → d ∣ n → d ∈ carrier

namespace TruncationSet

instance : SetLike TruncationSet ℕ :=
  ⟨carrier, fun S T h ↦ by cases S; cases T; congr⟩

instance : PartialOrder TruncationSet :=
  .ofSetLike TruncationSet

variable {S T : TruncationSet} {n d e k m : ℕ}

@[simp]
theorem mem_carrier : n ∈ S.carrier ↔ n ∈ S :=
  Iff.rfl

@[simp]
theorem coe_mk (s : Set ℕ) (h₁ h₂) : ((⟨s, h₁, h₂⟩ : TruncationSet) : Set ℕ) = s :=
  rfl

@[simp]
theorem mem_mk (s : Set ℕ) (h₁ h₂) : n ∈ (⟨s, h₁, h₂⟩ : TruncationSet) ↔ n ∈ s :=
  Iff.rfl

@[ext]
theorem ext (h : ∀ n, n ∈ S ↔ n ∈ T) : S = T :=
  SetLike.ext h

theorem pos_of_mem (hn : n ∈ S) : 0 < n :=
  S.positive n hn

theorem ne_zero_of_mem (hn : n ∈ S) : n ≠ 0 :=
  (S.pos_of_mem hn).ne'

@[simp]
theorem zero_notMem (S : TruncationSet) : 0 ∉ S :=
  fun h ↦ S.ne_zero_of_mem h rfl

/-- A truncation set contains every divisor of each of its elements. -/
theorem mem_of_dvd (hn : n ∈ S) (hd : d ∣ n) : d ∈ S :=
  S.divisor_closed hn (Nat.pos_of_dvd_of_pos hd (S.pos_of_mem hn)) hd

/-- A nonempty truncation set contains `1`. -/
theorem one_mem_of_mem (hn : n ∈ S) : 1 ∈ S :=
  S.mem_of_dvd hn (one_dvd n)

theorem one_mem_iff_nonempty : 1 ∈ S ↔ (S : Set ℕ).Nonempty :=
  ⟨fun h ↦ ⟨1, h⟩, fun ⟨_, hn⟩ ↦ S.one_mem_of_mem hn⟩

/-! ### The empty truncation set and the truncation set of all positive integers -/

instance : Bot TruncationSet :=
  ⟨⟨∅, fun _ h ↦ h.elim, fun h ↦ h.elim⟩⟩

instance : Top TruncationSet :=
  ⟨⟨{n | 0 < n}, fun _ h ↦ h, fun _ hd _ ↦ hd⟩⟩

@[simp]
theorem notMem_bot : n ∉ (⊥ : TruncationSet) :=
  id

@[simp]
theorem mem_top : n ∈ (⊤ : TruncationSet) ↔ 0 < n :=
  Iff.rfl

@[simp]
theorem coe_bot : ((⊥ : TruncationSet) : Set ℕ) = ∅ :=
  rfl

@[simp]
theorem coe_top : ((⊤ : TruncationSet) : Set ℕ) = {n | 0 < n} :=
  rfl

instance : OrderBot TruncationSet where
  bot_le _ _ h := h.elim

instance : OrderTop TruncationSet where
  le_top S _ hn := S.pos_of_mem hn

theorem eq_bot_iff_one_notMem : S = ⊥ ↔ 1 ∉ S := by
  rw [one_mem_iff_nonempty, Set.not_nonempty_iff_eq_empty, ← coe_bot, SetLike.coe_set_eq]

/-! ### Intersections -/

/-- The intersection of two truncation sets is their infimum. -/
instance : SemilatticeInf TruncationSet where
  inf S T :=
    { carrier := S ∩ T
      positive _ hn := S.pos_of_mem hn.1
      divisor_closed hn _ hd := ⟨S.mem_of_dvd hn.1 hd, T.mem_of_dvd hn.2 hd⟩ }
  inf_le_left _ _ _ hn := hn.1
  inf_le_right _ _ _ hn := hn.2
  le_inf _ _ _ h₁ h₂ _ hn := ⟨h₁ hn, h₂ hn⟩

@[simp]
theorem mem_inf : n ∈ S ⊓ T ↔ n ∈ S ∧ n ∈ T :=
  Iff.rfl

@[simp]
theorem coe_inf (S T : TruncationSet) : ((S ⊓ T : TruncationSet) : Set ℕ) = (S : Set ℕ) ∩ T :=
  rfl

/-- The truncation set of positive indices at most `N`. -/
def Ioc (N : ℕ) : TruncationSet where
  carrier := Set.Ioc 0 N
  positive _ h := h.1
  divisor_closed hn hd h := ⟨hd, (Nat.le_of_dvd hn.1 h).trans hn.2⟩

/-- Membership in `Ioc N` is bounded positivity. -/
@[simp] theorem mem_Ioc {N : ℕ} : n ∈ Ioc N ↔ 0 < n ∧ n ≤ N := Iff.rfl

/-- The carrier of `Ioc N` is the interval `(0, N]`. -/
@[simp] theorem coe_Ioc (N : ℕ) : (Ioc N : Set ℕ) = Set.Ioc 0 N :=
  Set.ext fun _ ↦ mem_Ioc.trans Set.mem_Ioc.symm

/-- The interval `Ioc 0` is empty. -/
@[simp] theorem Ioc_zero : Ioc 0 = ⊥ := SetLike.coe_injective (by simp)

/-- Increasing the upper bound enlarges `Ioc`. -/
theorem monotone_Ioc : Monotone Ioc := fun _ _ h _ hn ↦
  mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1, (mem_Ioc.mp hn).2.trans h⟩

/-! ### Divisors -/

/-- The finite truncation set `Div(m)` of divisors of `m`. Following `Nat.divisors`, it is empty
for `m = 0`. -/
def divisors (m : ℕ) : TruncationSet where
  carrier := m.divisors
  positive _ h := Nat.pos_of_mem_divisors h
  divisor_closed hn _ hd := Nat.mem_divisors.2
    ⟨hd.trans (Nat.dvd_of_mem_divisors hn), (Nat.mem_divisors.1 hn).2⟩

@[simp]
theorem mem_divisors : d ∈ divisors m ↔ d ∣ m ∧ m ≠ 0 :=
  Nat.mem_divisors

@[simp]
theorem coe_divisors (m : ℕ) : (divisors m : Set ℕ) = m.divisors :=
  Set.ext fun _ ↦ mem_divisors.trans Nat.mem_divisors.symm

theorem mem_divisors_self (hm : m ≠ 0) : m ∈ divisors m :=
  mem_divisors.2 ⟨dvd_rfl, hm⟩

/-- The only divisor of `1` is `1`. -/
instance : Unique (divisors 1) where
  default := ⟨1, mem_divisors_self one_ne_zero⟩
  uniq n := Subtype.ext (Nat.dvd_one.1 (mem_divisors.1 n.property).1)

@[simp]
theorem coe_default_divisors_one : ((default : divisors 1) : ℕ) = 1 :=
  (rfl)

@[simp]
theorem divisors_zero : divisors 0 = ⊥ := by
  ext; simp

/-- For `m ≠ 0`, `Div(m)` is the smallest truncation set containing `m`. -/
theorem divisors_le_iff (hm : m ≠ 0) : divisors m ≤ S ↔ m ∈ S :=
  ⟨fun h ↦ h (mem_divisors_self hm), fun h _ hd ↦ S.mem_of_dvd h (mem_divisors.1 hd).1⟩

theorem divisors_le_divisors_of_dvd (hm : m ≠ 0) (h : k ∣ m) : divisors k ≤ divisors m :=
  fun _ hd ↦ mem_divisors.2 ⟨(mem_divisors.1 hd).1.trans h, hm⟩

theorem mem_divisors_trans (he : e ∈ divisors d) (hd : d ∈ divisors m) : e ∈ divisors m :=
  (divisors m).mem_of_dvd hd (mem_divisors.1 he).1

theorem div_pos_of_mem_divisors (h : d ∈ divisors m) : 0 < m / d :=
  Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (mem_divisors.1 h).2) (mem_divisors.1 h).1)
    (pos_of_mem h)

/-- If `d` divides `m ≠ 0`, then `gcd(d, k)` lies in `Div(d)`. -/
theorem gcd_mem_divisors_left (hd : d ∈ divisors m) (k : ℕ) : d.gcd k ∈ divisors d :=
  mem_divisors.2 ⟨Nat.gcd_dvd_left d k, ne_zero_of_mem hd⟩

/-- If `k` divides `m ≠ 0`, then `gcd(d, k)` lies in `Div(k)`. -/
theorem gcd_mem_divisors_right (d : ℕ) (hk : k ∈ divisors m) : d.gcd k ∈ divisors k :=
  mem_divisors.2 ⟨Nat.gcd_dvd_right d k, ne_zero_of_mem hk⟩

/-- The codivisor of a divisor of `m ≠ 0` is a divisor of `m`. -/
theorem div_mem_divisors (h : d ∈ divisors m) : m / d ∈ divisors m :=
  (divisors m).mem_of_dvd (mem_divisors_self (mem_divisors.1 h).2)
    (Nat.div_dvd_of_dvd (mem_divisors.1 h).1)

/-! ### Powers of a prime -/

section Powers

variable (p : ℕ) [hp : Fact p.Prime]

/-- For a prime `p`, the infinite truncation set `{1, p, p ^ 2, …}` of powers of `p`. It indexes
the `p`-typical Witt vectors. -/
def powers : TruncationSet where
  carrier := Set.range (p ^ ·)
  positive := by
    rintro _ ⟨i, rfl⟩
    exact pow_pos hp.out.pos i
  divisor_closed := by
    rintro _ d ⟨i, rfl⟩ - hd
    obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow hp.out).1 hd
    exact ⟨j, rfl⟩

variable {p}

@[simp]
theorem mem_powers : n ∈ powers p ↔ ∃ i, p ^ i = n :=
  Iff.rfl

variable (p) in
theorem pow_mem_powers (i : ℕ) : p ^ i ∈ powers p :=
  ⟨i, rfl⟩

variable (p) in
/-- The divisors of `p ^ a` are powers of `p`. -/
theorem divisors_pow_le_powers (a : ℕ) : divisors (p ^ a) ≤ powers p :=
  (divisors_le_iff (pow_ne_zero a hp.out.ne_zero)).2 (pow_mem_powers p a)

end Powers

theorem pow_mem_divisors_pow {p i a : ℕ} (hp : p ≠ 0) (h : i ≤ a) : p ^ i ∈ divisors (p ^ a) :=
  mem_divisors.2 ⟨pow_dvd_pow p h, pow_ne_zero a hp⟩

/-- `Div(p ^ a)` is contained in `Div(p ^ b)` for `a ≤ b`. -/
theorem divisors_pow_le_divisors_pow {p a b : ℕ} (hp : p ≠ 0) (h : a ≤ b) :
    divisors (p ^ a) ≤ divisors (p ^ b) :=
  divisors_le_divisors_of_dvd (pow_ne_zero b hp) (pow_dvd_pow p h)

/-! ### Finite subtruncations -/

/-- The finite truncation sets contained in `S`. -/
abbrev FiniteSubtruncation (S : TruncationSet) :=
  {T : TruncationSet // T ≤ S ∧ (T : Set ℕ).Finite}

/-- The smallest finite subtruncation of `S` containing the index `n`. -/
abbrev divisorStage (n : S) : FiniteSubtruncation S :=
  ⟨divisors n, (divisors_le_iff (S.ne_zero_of_mem n.property)).2 n.property,
    by simpa only [coe_divisors] using n.val.divisors.finite_toSet⟩

/-- If two coordinate functions agree on every finite subtruncation of `S`,
they agree at each index of `S`. -/
theorem apply_eq_of_finiteSubtruncations {R : Type*} {x y : S → R}
    (h : ∀ (T : FiniteSubtruncation S) (n : T.val),
      x ⟨n, T.property.1 n.property⟩ = y ⟨n, T.property.1 n.property⟩) (n : S) :
    x n = y n :=
  h (divisorStage n) ⟨n, mem_divisors_self (S.ne_zero_of_mem n.property)⟩

/-! ### Quotients `S / n` -/

/-- The truncation set `S / n = {e | n * e ∈ S}`. It indexes the target of the big Witt Frobenius
`F_n : W_S(R) → W_{S/n}(R)` and the source of the Verschiebung `V_n`. For `n = 0` it is empty. -/
instance : HDiv TruncationSet ℕ TruncationSet where
  hDiv S n :=
    { carrier := {e | n * e ∈ S}
      positive _ he := Nat.pos_of_mul_pos_left (S.pos_of_mem he)
      divisor_closed he _ hd := S.mem_of_dvd he (Nat.mul_dvd_mul_left n hd) }

@[simp]
theorem mem_div : e ∈ S / n ↔ n * e ∈ S :=
  Iff.rfl

@[simp]
theorem coe_div (S : TruncationSet) (n : ℕ) : ((S / n : TruncationSet) : Set ℕ) = {e | n * e ∈ S} :=
  rfl

theorem div_div (S : TruncationSet) (n k : ℕ) : S / n / k = S / (n * k) := by
  ext; simp [mul_assoc]

theorem div_right_comm (S : TruncationSet) (a b : ℕ) : S / a / b = S / b / a := by
  rw [div_div, div_div, mul_comm]

/-- For `c = gcd(a, b)`, the truncation sets `S / a / (b / c)` and `S / b / (a / c)` agree: both
are the quotient of `S` by the least common multiple of `a` and `b`. -/
theorem div_div_gcd (S : TruncationSet) (a b : ℕ) :
    S / a / (b / a.gcd b) = S / b / (a / a.gcd b) := by
  rw [div_div, div_div, ← Nat.mul_div_assoc a (Nat.gcd_dvd_right a b),
    ← Nat.mul_div_assoc b (Nat.gcd_dvd_left a b), mul_comm]

@[simp]
theorem div_one (S : TruncationSet) : S / 1 = S := by
  ext; simp

@[simp]
theorem div_zero (S : TruncationSet) : S / 0 = ⊥ := by
  ext; simp

@[simp]
theorem bot_div (n : ℕ) : (⊥ : TruncationSet) / n = ⊥ := by
  ext; simp

theorem div_le_div (h : S ≤ T) (n : ℕ) : S / n ≤ T / n :=
  fun _ he ↦ h (mem_div.1 he)

/-- Dividing by `n` commutes with intersections. -/
@[simp]
theorem inf_div (S T : TruncationSet) (n : ℕ) : (S ⊓ T) / n = S / n ⊓ T / n := by
  ext; simp

/-- The quotient `S / n` is contained in `S`. -/
theorem div_le_self (S : TruncationSet) (n : ℕ) : S / n ≤ S :=
  fun e he ↦ S.mem_of_dvd (mem_div.1 he) (dvd_mul_left e n)

/-- Dividing the set of all positive integers by a positive integer gives it back. -/
@[simp]
theorem top_div (hn : n ≠ 0) : (⊤ : TruncationSet) / n = ⊤ :=
  top_le_iff.1 fun _ he ↦
    mem_div.2 (mem_top.2 (Nat.mul_pos (Nat.pos_of_ne_zero hn) (mem_top.1 he)))

/-- If `n` divides an element `m` of `S`, then `m / n` lies in `S / n`. -/
theorem div_mem_div (hm : m ∈ S) (h : n ∣ m) : m / n ∈ S / n := by
  rwa [mem_div, Nat.mul_div_cancel' h]

/-- Multiplication by `n` maps `S / n` onto the multiples of `n` in `S`. -/
theorem image_mul_coe_div (S : TruncationSet) (n : ℕ) :
    (n * ·) '' ((S / n : TruncationSet) : Set ℕ) = {m | m ∈ S ∧ n ∣ m} := by
  ext m
  constructor
  · rintro ⟨e, he, rfl⟩
    exact ⟨he, dvd_mul_right n e⟩
  · rintro ⟨hm, e, rfl⟩
    exact ⟨e, hm, rfl⟩

/-- `S / n` has as many elements as there are multiples of `n` in `S`. -/
theorem ncard_coe_div :
    ((S / n : TruncationSet) : Set ℕ).ncard = {m | m ∈ S ∧ n ∣ m}.ncard := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Set.eq_empty_of_forall_notMem (s := {m | m ∈ S ∧ 0 ∣ m}) fun m hm ↦
      S.ne_zero_of_mem hm.1 (zero_dvd_iff.1 hm.2)]
    simp
  rw [← image_mul_coe_div, Set.ncard_image_of_injective _ (mul_right_injective₀ hn)]

/-- `S / n` is nonempty exactly when `n ∈ S`. -/
theorem one_mem_div_iff : 1 ∈ S / n ↔ n ∈ S := by
  simp

/-- Dividing the interval `{1, …, N}` by `n` gives `{1, …, ⌊N / n⌋}`. -/
@[simp]
theorem Ioc_div (N n : ℕ) : Ioc N / n = Ioc (N / n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hn' := Nat.pos_of_ne_zero hn
  ext e
  rw [mem_div, mem_Ioc, mem_Ioc, Nat.le_div_iff_mul_le hn', mul_comm e n,
    Nat.mul_pos_iff_of_pos_left hn']

theorem divisors_div (h : n ∣ m) : divisors m / n = divisors (m / n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  obtain ⟨c, rfl⟩ := h
  ext e
  simp [Nat.mul_div_cancel_left c (Nat.pos_of_ne_zero hn), Nat.mul_dvd_mul_iff_left
    (Nat.pos_of_ne_zero hn), hn]

/-- For a divisor `d` of `m ≠ 0`, the truncation set `Div(m) / (m / d)` is `Div(d)`. -/
theorem divisors_div_div (h : d ∈ divisors m) : divisors m / (m / d) = divisors d := by
  rw [divisors_div (Nat.div_dvd_of_dvd (mem_divisors.1 h).1),
    Nat.div_div_self (mem_divisors.1 h).1 (mem_divisors.1 h).2]

/-- Dividing the powers of a prime `p` by `p` gives the powers of `p` again. -/
@[simp]
theorem powers_div_self (p : ℕ) [hp : Fact p.Prime] : powers p / p = powers p := by
  ext e
  simp only [mem_div, mem_powers]
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow hp.out).1 (Dvd.intro_left p hi.symm)
    exact ⟨j, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i + 1, pow_succ' p i⟩

/-- A truncation set containing the powers of a prime `p` has `S / p` containing them too. -/
theorem powers_le_div {p : ℕ} [Fact p.Prime] (h : powers p ≤ S) : powers p ≤ S / p :=
  (powers_div_self p).ge.trans (div_le_div h p)

/-- If `S` contains the divisors of `p ^ (a + 1)`, then `S / p` contains those of `p ^ a`. -/
theorem divisors_pow_le_div {p a : ℕ} (hp : p ≠ 0) (h : divisors (p ^ (a + 1)) ≤ S) :
    divisors (p ^ a) ≤ S / p := by
  have hdiv := divisors_div (m := p ^ (a + 1)) (dvd_pow_self p a.succ_ne_zero)
  rw [pow_succ, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hp)] at hdiv
  exact hdiv ▸ div_le_div h p

/-! ### Removing multiples -/

/-- The truncation set `{m ∈ S | ∀ n ∈ N, ¬ n ∣ m}` of the elements of `S` divisible by no element
of `N`. -/
def withoutMultiples (S : TruncationSet) (N : Set ℕ) : TruncationSet where
  carrier := {m | m ∈ S ∧ ∀ n ∈ N, ¬ n ∣ m}
  positive _ h := S.pos_of_mem h.1
  divisor_closed hm _ hd := ⟨S.mem_of_dvd hm.1 hd, fun n hn h ↦ hm.2 n hn (h.trans hd)⟩

@[simp]
theorem mem_withoutMultiples {N : Set ℕ} :
    m ∈ S.withoutMultiples N ↔ m ∈ S ∧ ∀ n ∈ N, ¬ n ∣ m :=
  Iff.rfl

@[simp]
theorem coe_withoutMultiples (S : TruncationSet) (N : Set ℕ) :
    (S.withoutMultiples N : Set ℕ) = {m | m ∈ S ∧ ∀ n ∈ N, ¬ n ∣ m} :=
  (rfl)

theorem withoutMultiples_le (S : TruncationSet) (N : Set ℕ) : S.withoutMultiples N ≤ S :=
  fun _ h ↦ (mem_withoutMultiples.1 h).1

/-- Removing the multiples of more integers from a smaller truncation set leaves less. -/
theorem withoutMultiples_le_withoutMultiples {M N : Set ℕ} (h : S ≤ T) (hMN : M ⊆ N) :
    S.withoutMultiples N ≤ T.withoutMultiples M := fun _ hm ↦
  mem_withoutMultiples.2 ⟨h (mem_withoutMultiples.1 hm).1,
    fun n hn ↦ (mem_withoutMultiples.1 hm).2 n (hMN hn)⟩

@[simp]
theorem withoutMultiples_empty (S : TruncationSet) : S.withoutMultiples ∅ = S := by
  ext; simp

/-- Removing the multiples of `1` leaves nothing. -/
theorem withoutMultiples_eq_bot {N : Set ℕ} (h : 1 ∈ N) : S.withoutMultiples N = ⊥ :=
  eq_bot_iff_one_notMem.2 fun h₁ ↦ (mem_withoutMultiples.1 h₁).2 1 h dvd_rfl

theorem withoutMultiples_withoutMultiples (S : TruncationSet) (M N : Set ℕ) :
    (S.withoutMultiples M).withoutMultiples N = S.withoutMultiples (M ∪ N) := by
  ext; simp [or_imp, forall_and, and_assoc]

end TruncationSet

end TauCeti.BigWitt
