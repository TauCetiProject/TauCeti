/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.Nat.Log
public import TauCeti.RingTheory.WittVector.Big.TruncationSet.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PadicValNat
import Mathlib.Order.Interval.Set.Nat
import TauCeti.NumberTheory.Divisors

/-!
# The `p`-typical lengths of a truncation set

Let `S` be a truncation set and `p` a prime. Every positive integer is `d * p ^ j` for a unique
`d` prime to `p` and a unique `j`, so `S` is the disjoint union over `d` of the sets
`{d * p ^ j ∈ S}`. If such a set is finite, it is an initial segment `d, d * p, …, d * p ^ (s - 1)`,
and its size `s = s_S(d)` is the *`p`-typical length* of `S` at `d`. When every prime other than `p`
is invertible in `R` and `S` is finite, the big Witt ring `W_S(R)` splits as the product of the
`p`-typical Witt rings of length `s_S(d)` over the `d ∈ S` prime to `p`
(`TauCeti.BigWittVector.pTypicalTruncatedEquiv`); the lengths are how formulas in big Witt vectors
become formulas in `p`-typical ones. For general `S`, the infinite sets contribute factors `W(R)`
(`TauCeti.BigWittVector.pTypicalProdEquiv`).

For `S = {1, …, m}` and `1 ≤ d ≤ m` the length is the unique `s ≥ 1` with
`d * p ^ (s - 1) ≤ m < d * p ^ s`. Most statements hold for every natural number `p ≠ 1`.

The length is a natural number. If `d * p ^ j` lies in `S` for every `j`, it takes the junk value
`0`.

## Main definitions

* `TauCeti.BigWitt.TruncationSet.pTypicalLength S p d`: the number `s_S(d)` of `j` with
  `d * p ^ j ∈ S`.
* `TauCeti.BigWitt.TruncationSet.pTypicalPart S p d`: the truncation set of the `p ^ j` with
  `d * p ^ j ∈ S`.

## Main results

* `TauCeti.BigWitt.TruncationSet.mul_pow_mem_iff`: for finite `S`, `d * p ^ j ∈ S` iff
  `j < s_S(d)`.
* `TauCeti.BigWitt.TruncationSet.pTypicalLength_eq_add_one_iff`: `s_S(d) = s + 1` iff
  `d * p ^ s ∈ S` and `d * p ^ (s + 1) ∉ S`.
* `TauCeti.BigWitt.TruncationSet.ncard_pTypicalPart`, `pTypicalPart_eq_divisors` and
  `pTypicalPart_eq_powers_iff`: if the `p`-typical part at `d` is finite, it has `s_S(d)` elements
  and is `{1, p, …, p ^ (s_S(d) - 1)}`; otherwise it is the set of all powers of `p`.
* `TauCeti.BigWitt.TruncationSet.pTypicalLength_Ioc`: for `S = {1, …, m}` and `1 ≤ d ≤ m`, the
  length is `⌊log_p (m / d)⌋ + 1`.
* `TauCeti.BigWitt.TruncationSet.pTypicalLength_Ioc_of_mul_pow_eq` and
  `pTypicalLength_Ioc_of_mul_pow_eq_add_one`: for `n = d * p ^ j`, the lengths of `{1, …, n}` and
  `{1, …, n - 1}` at `d` are `j + 1` and `j`.
* `TauCeti.BigWitt.TruncationSet.pTypicalLength_withoutMultiples_of_dvd` and
  `pTypicalLength_withoutMultiples_of_not_dvd`: the lengths after removing the multiples of `n`.
* `TauCeti.BigWitt.TruncationSet.prod_toFinset_eq_prod_prod_range`: a product over a finite `S` is
  the product over `d` prime to `p` of the products over the `d * p ^ j` with `j < s_S(d)`. The
  additive form is `sum_toFinset_eq_sum_sum_range`.
* `TauCeti.BigWitt.TruncationSet.prod_prod_divisors_eq`: the same for a product over the pairs
  `s ∣ n` with `n ∈ S`. The additive form is `sum_sum_divisors_eq`.
* `TauCeti.BigWitt.TruncationSet.finsum_pTypicalLength`: for finite `S`, the lengths `s_S(d)` over
  all `d` prime to `p` add up to the number of elements of `S`.

## References

* L. Hesselholt, *On the K-theory of the coordinate axes in the plane*, Nagoya Math. J. 185
  (2007), 93–109, Introduction.
* L. Hesselholt, T. Nikolaus, *Algebraic K-theory of planar cuspidal curves*, arXiv:1903.08295,
  Introduction.
-/

public section

namespace TauCeti.BigWitt.TruncationSet

variable {S T : TruncationSet} {p d j k m n s : ℕ}

/-- The `p`-typical length `s_S(d)` of a truncation set `S` at `d`: the number of `j` with
`d * p ^ j ∈ S`. If there are infinitely many such `j`, it is `0`. -/
noncomputable def pTypicalLength (S : TruncationSet) (p d : ℕ) : ℕ :=
  {j | d * p ^ j ∈ S}.ncard

theorem pTypicalLength_def (S : TruncationSet) (p d : ℕ) :
    S.pTypicalLength p d = {j | d * p ^ j ∈ S}.ncard :=
  (rfl)

/-! ### The length as a threshold -/

/-- The exponents `j` with `d * p ^ j ∈ S` form an initial segment of `ℕ`. -/
theorem isLowerSet_setOf_mul_pow_mem (S : TruncationSet) (p d : ℕ) :
    IsLowerSet {j | d * p ^ j ∈ S} :=
  fun _ _ h hj ↦ S.mem_of_dvd hj (Nat.mul_dvd_mul_left d (pow_dvd_pow p h))

/-- For `p ≠ 1`, a finite truncation set contains `d * p ^ j` for only finitely many `j`. -/
theorem finite_setOf_mul_pow_mem (hp : p ≠ 1) (hS : (S : Set ℕ).Finite) (d : ℕ) :
    {j | d * p ^ j ∈ S}.Finite := by
  obtain ⟨N, hN⟩ := hS.bddAbove
  refine (Set.finite_Iic N).subset fun j hj ↦ le_trans ?_ (hN hj)
  have hne := S.ne_zero_of_mem hj
  obtain rfl | hp' : p = 0 ∨ 1 < p := by omega
  · simp [show j = 0 by by_contra hj₀; simp [hj₀] at hne]
  · exact (Nat.lt_pow_self hp').le.trans
      (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (left_ne_zero_of_mul hne)))

/-- If `d * p ^ j ∈ S` for only finitely many `j`, these are the `j` below the length. -/
theorem mul_pow_mem_iff_of_finite (h : {j | d * p ^ j ∈ S}.Finite) :
    d * p ^ j ∈ S ↔ j < S.pTypicalLength p d := by
  obtain h' | ⟨s, hs⟩ := (S.isLowerSet_setOf_mul_pow_mem p d).eq_univ_or_Iio
  · exact (Set.infinite_univ (h' ▸ h)).elim
  · rw [pTypicalLength_def, hs, Set.ncard_Iio_nat, ← Set.mem_Iio, ← hs, Set.mem_ofPred_eq]

/-- If `d * p ^ j ∈ S` for infinitely many `j`, it holds for every `j`. -/
theorem forall_mul_pow_mem_of_infinite (h : {j | d * p ^ j ∈ S}.Infinite) (j : ℕ) :
    d * p ^ j ∈ S := by
  obtain h' | ⟨s, hs⟩ := (S.isLowerSet_setOf_mul_pow_mem p d).eq_univ_or_Iio
  · exact Set.eq_univ_iff_forall.1 h' j
  · exact (h (hs ▸ Set.finite_Iio s)).elim

/-- For a finite truncation set `S` and `p ≠ 1`, `d * p ^ j` lies in `S` exactly when `j` is less
than the `p`-typical length of `S` at `d`. -/
theorem mul_pow_mem_iff (hp : p ≠ 1) (hS : (S : Set ℕ).Finite) :
    d * p ^ j ∈ S ↔ j < S.pTypicalLength p d :=
  mul_pow_mem_iff_of_finite (finite_setOf_mul_pow_mem hp hS d)

/-- The `p`-typical length is determined by the threshold it describes. -/
theorem pTypicalLength_eq_of_forall (h : ∀ j, d * p ^ j ∈ S ↔ j < s) :
    S.pTypicalLength p d = s := by
  rw [pTypicalLength_def, show {j | d * p ^ j ∈ S} = Set.Iio s from Set.ext h, Set.ncard_Iio_nat]

/-- The `p`-typical length of `S` at `d` is the unique `s + 1` with `d * p ^ s ∈ S` and
`d * p ^ (s + 1) ∉ S`, if there is one. -/
theorem pTypicalLength_eq_add_one_iff :
    S.pTypicalLength p d = s + 1 ↔ d * p ^ s ∈ S ∧ d * p ^ (s + 1) ∉ S := by
  constructor
  · intro h
    have hfin : {j | d * p ^ j ∈ S}.Finite :=
      Set.finite_of_ncard_ne_zero (by rw [← pTypicalLength_def, h]; exact s.succ_ne_zero)
    simp [mul_pow_mem_iff_of_finite hfin, h]
  · rintro ⟨h₁, h₂⟩
    have hlow := S.isLowerSet_setOf_mul_pow_mem p d
    exact pTypicalLength_eq_of_forall fun j ↦ ⟨fun hj ↦ not_le.1 fun hsj ↦ h₂ (hlow hsj hj),
      fun hj ↦ hlow (Nat.le_of_lt_succ hj) h₁⟩

/-- The `p`-typical length vanishes at every `d ∉ S`. -/
@[simp]
theorem pTypicalLength_eq_zero_of_notMem (h : d ∉ S) : S.pTypicalLength p d = 0 :=
  pTypicalLength_eq_of_forall fun j ↦
    iff_of_false (fun hj ↦ h (S.mem_of_dvd hj (dvd_mul_right d _))) j.not_lt_zero

/-- For `p = 1` every length is `0`: either all `j` satisfy `d * 1 ^ j ∈ S`, or none does. The
priority puts this lemma before `pTypicalLength_self`, which would loop at `p = 1`. -/
@[simp high]
theorem pTypicalLength_one_left (S : TruncationSet) (d : ℕ) : S.pTypicalLength 1 d = 0 := by
  by_cases h : d ∈ S <;> simp [pTypicalLength_def, h, Set.infinite_univ.ncard]

/-- If `d * p ^ j ∈ S` for only finitely many `j`, the `p`-typical length of `S` at `d` is positive
exactly when `d ∈ S`. -/
theorem pTypicalLength_pos_iff (h : {j | d * p ^ j ∈ S}.Finite) :
    0 < S.pTypicalLength p d ↔ d ∈ S := by
  rw [← mul_pow_mem_iff_of_finite h, pow_zero, mul_one]

/-! ### Operations on truncation sets -/

/-- If `S ≤ T` and `d * p ^ j ∈ T` for only finitely many `j`, the `p`-typical length of `S` at `d`
is at most that of `T`. -/
theorem pTypicalLength_mono (hT : {j | d * p ^ j ∈ T}.Finite) (h : S ≤ T) :
    S.pTypicalLength p d ≤ T.pTypicalLength p d := by
  rw [pTypicalLength_def, pTypicalLength_def]
  exact Set.ncard_le_ncard (fun _ hj ↦ h hj) hT

/-- The `p`-typical lengths of `S / n` are those of `S` at the multiples of `n`. For `n = p`, a
positive length of `S` at `d` drops by one, by `pTypicalLength_mul_base`. Accordingly the Frobenius
`F_p : W_S(R) → W_{S/p}(R)` lowers the length of each `p`-typical factor by one, and the
Verschiebung `V_p` raises it by one. -/
@[simp]
theorem pTypicalLength_div (S : TruncationSet) (n p d : ℕ) :
    (S / n).pTypicalLength p d = S.pTypicalLength p (d * n) := by
  simp only [pTypicalLength_def, mem_div, mul_comm d n, mul_assoc]

/-- Multiplying `d` by `p ^ k` lowers the `p`-typical length by `k`, or to `0` if it is less than
`k`. -/
@[simp]
theorem pTypicalLength_mul_pow (S : TruncationSet) (p d k : ℕ) :
    S.pTypicalLength p (d * p ^ k) = S.pTypicalLength p d - k := by
  have h : ∀ j, d * p ^ k * p ^ j ∈ S ↔ d * p ^ (j + k) ∈ S := fun j ↦ by
    rw [mul_assoc, ← pow_add, add_comm]
  obtain h' | ⟨s, hs⟩ := (S.isLowerSet_setOf_mul_pow_mem p d).eq_univ_or_Iio
  · have hs : ∀ j, d * p ^ j ∈ S := Set.eq_univ_iff_forall.1 h'
    simp [pTypicalLength_def, h, hs, Set.infinite_univ.ncard]
  · have hs' : ∀ j, d * p ^ j ∈ S ↔ j < s := Set.ext_iff.1 hs
    rw [pTypicalLength_eq_of_forall hs']
    exact pTypicalLength_eq_of_forall fun j ↦ by rw [h, hs', Nat.lt_sub_iff_add_lt]

/-- Multiplying `d` by `p` lowers the `p`-typical length by one, unless it is already `0`. -/
@[simp]
theorem pTypicalLength_mul_base (S : TruncationSet) (p d : ℕ) :
    S.pTypicalLength p (d * p) = S.pTypicalLength p d - 1 := by
  simpa using S.pTypicalLength_mul_pow p d 1

/-- The `p`-typical length at `p ^ k` is `k` less than the length at `1`, or `0` if the length at
`1` is less than `k`. This is `pTypicalLength_mul_pow` at `d = 1`, stated separately because `simp`
rewrites `1 * p ^ k` to `p ^ k`. -/
@[simp]
theorem pTypicalLength_pow (S : TruncationSet) (p k : ℕ) :
    S.pTypicalLength p (p ^ k) = S.pTypicalLength p 1 - k := by
  simpa using S.pTypicalLength_mul_pow p 1 k

/-- The `p`-typical length at `p` is one less than the length at `1`, unless that is already `0`. -/
@[simp]
theorem pTypicalLength_self (S : TruncationSet) (p : ℕ) :
    S.pTypicalLength p p = S.pTypicalLength p 1 - 1 := by
  simpa using S.pTypicalLength_pow p 1

/-- Suppose that `p` does not divide `d`, that `d * p ^ j ∈ S` for only finitely many `j`, and that
the prime-to-`p` part of `n` divides `d`. Then removing the multiples of `n` from `S` replaces the
`p`-typical length at `d` by its minimum with the exponent of `p` in `n`. -/
theorem pTypicalLength_withoutMultiples_of_dvd (hd : ¬ p ∣ d)
    (hfin : {j | d * p ^ j ∈ S}.Finite) (h : ordCompl[p] n ∣ d) :
    (S.withoutMultiples {n}).pTypicalLength p d =
      min (S.pTypicalLength p d) (n.factorization p) := by
  by_cases hp : p.Prime
  swap
  · -- If `p` is not prime, then `n ∣ d`, and both sides vanish.
    rw [Nat.factorization_eq_zero_of_not_prime n hp, pow_zero, Nat.div_one] at h
    simp [Nat.factorization_eq_zero_of_not_prime n hp, h]
  refine pTypicalLength_eq_of_forall fun j ↦ ?_
  rw [mem_withoutMultiples, Set.forall_mem_singleton, mul_pow_mem_iff_of_finite hfin, lt_min_iff,
    ← not_le (a := n.factorization p)]
  refine and_congr_right fun _ ↦ not_congr ⟨fun hn ↦ ?_, fun hj ↦ ?_⟩
  · have hdvd := ((hp.coprime_iff_not_dvd.2 hd).pow_left _).dvd_of_dvd_mul_left
      ((Nat.ordProj_dvd n p).trans hn)
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 hdvd
  · rw [← Nat.ordProj_mul_ordCompl_eq_self n p, mul_comm d]
    exact Nat.mul_dvd_mul (pow_dvd_pow p hj) h

/-- For a prime `p`, if the prime-to-`p` part of `n` does not divide `d`, then removing the
multiples of `n` from `S` does not change the `p`-typical length at `d`. -/
theorem pTypicalLength_withoutMultiples_of_not_dvd (hp : p.Prime) (h : ¬ ordCompl[p] n ∣ d) :
    (S.withoutMultiples {n}).pTypicalLength p d = S.pTypicalLength p d := by
  simp only [pTypicalLength_def, mem_withoutMultiples, Set.forall_mem_singleton]
  congr! 3 with j
  refine and_iff_left fun hn ↦ h ?_
  rcases eq_or_ne n 0 with rfl | hn₀
  · simpa [hp.ne_zero] using hn
  · exact ((Nat.coprime_ordCompl hp hn₀).symm.pow_right j).dvd_of_dvd_mul_right
      ((Nat.ordCompl_dvd n p).trans hn)

/-! ### The `p`-typical parts -/

section Part

variable [hp : Fact p.Prime]

variable (S p d) in
/-- The `p`-typical part `P_S(d) = {p ^ j | d * p ^ j ∈ S}` of a truncation set `S` at `d`. It is
again a truncation set. If it is finite, it has `s_S(d)` elements (`ncard_pTypicalPart`); otherwise
it consists of all powers of `p`, and `s_S(d) = 0`. -/
def pTypicalPart : TruncationSet :=
  S / d ⊓ powers p

@[simp]
theorem mem_pTypicalPart : n ∈ S.pTypicalPart p d ↔ d * n ∈ S ∧ ∃ j, p ^ j = n := by
  rw [pTypicalPart, mem_inf, mem_div, mem_powers]

theorem pow_mem_pTypicalPart : p ^ j ∈ S.pTypicalPart p d ↔ d * p ^ j ∈ S := by
  simp

variable (S p d) in
theorem pTypicalPart_le_div : S.pTypicalPart p d ≤ S / d :=
  inf_le_left

variable (S p d) in
theorem pTypicalPart_le_powers : S.pTypicalPart p d ≤ powers p :=
  inf_le_right

theorem pTypicalPart_mono (h : S ≤ T) : S.pTypicalPart p d ≤ T.pTypicalPart p d :=
  inf_le_inf_right _ (div_le_div h d)

/-- The `p`-typical part of `S` at `d` is empty for `d ∉ S`. -/
@[simp]
theorem pTypicalPart_eq_bot_iff : S.pTypicalPart p d = ⊥ ↔ d ∉ S := by
  rw [eq_bot_iff_one_notMem, ← pow_zero p, pow_mem_pTypicalPart, pow_zero, mul_one]

variable (S p) in
/-- The `p`-typical parts of `S / n` are those of `S` at the multiples of `n`. -/
@[simp]
theorem pTypicalPart_div (n d : ℕ) : (S / n).pTypicalPart p d = S.pTypicalPart p (n * d) := by
  rw [pTypicalPart, pTypicalPart, div_div]

variable (S p) in
/-- Dividing the `p`-typical part of `S` at `d` by `p` gives the part of `S / p` at `d`. -/
theorem pTypicalPart_div_self (d : ℕ) : S.pTypicalPart p d / p = (S / p).pTypicalPart p d := by
  rw [pTypicalPart, pTypicalPart, inf_div, powers_div_self, div_right_comm]

/-- The `p`-typical part of `S` at `d` has as many elements as the `p`-typical length says; both
numbers are `0` if the part is infinite. -/
@[simp]
theorem ncard_pTypicalPart (S : TruncationSet) (p d : ℕ) [hp : Fact p.Prime] :
    (S.pTypicalPart p d : Set ℕ).ncard = S.pTypicalLength p d := by
  rw [pTypicalLength_def, ← Set.ncard_image_of_injective {j | d * p ^ j ∈ S}
    (Nat.pow_right_injective hp.out.two_le)]
  congr 1
  ext n
  simp only [SetLike.mem_coe, mem_pTypicalPart, Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨hn, j, hj⟩ ↦ ⟨j, hj ▸ hn, hj⟩, fun ⟨j, hn, hj⟩ ↦ ⟨hj ▸ hn, j, hj⟩⟩

/-- If `S` consists of powers of `p`, its `p`-typical part at `1` is `S`. -/
theorem pTypicalPart_one_of_le (h : S ≤ powers p) : S.pTypicalPart p 1 = S := by
  rw [pTypicalPart, div_one, inf_eq_left.2 h]

/-- If the `p`-typical length of `S` at `d` is `s + 1`, the `p`-typical part of `S` at `d` consists
of the divisors of `p ^ s`. -/
theorem pTypicalPart_eq_divisors (h : S.pTypicalLength p d = s + 1) :
    S.pTypicalPart p d = divisors (p ^ s) := by
  obtain ⟨h₁, h₂⟩ := pTypicalLength_eq_add_one_iff.1 h
  refine le_antisymm (fun n hn ↦ ?_)
    ((divisors_le_iff (pow_ne_zero s hp.out.ne_zero)).2 (pow_mem_pTypicalPart.2 h₁))
  obtain ⟨hn, j, rfl⟩ := mem_pTypicalPart.1 hn
  exact pow_mem_divisors_pow hp.out.ne_zero <| not_lt.1 fun hj ↦
    h₂ (S.isLowerSet_setOf_mul_pow_mem p d hj hn)

/-- The `p`-typical part of `S` at `d` consists of all powers of `p` exactly when `d * p ^ j ∈ S`
for every `j`. -/
theorem pTypicalPart_eq_powers_iff : S.pTypicalPart p d = powers p ↔ ∀ j, d * p ^ j ∈ S := by
  refine ⟨fun h j ↦ pow_mem_pTypicalPart.1 (h ▸ pow_mem_powers p j), fun h ↦
    le_antisymm (S.pTypicalPart_le_powers p d) fun n hn ↦ ?_⟩
  obtain ⟨j, rfl⟩ := mem_powers.1 hn
  exact pow_mem_pTypicalPart.2 (h j)

end Part

/-! ### Intervals and divisors -/

/-- For `1 ≤ d ≤ m` and `p ≠ 1`, the `p`-typical length of `{1, …, m}` at `d` is
`⌊log_p (m / d)⌋ + 1`. -/
theorem pTypicalLength_Ioc (hp : p ≠ 1) (hd : 0 < d) (hdm : d ≤ m) :
    (Ioc m).pTypicalLength p d = Nat.log p (m / d) + 1 := by
  obtain rfl | hp : p = 0 ∨ 1 < p := by omega
  · simp [pTypicalLength_eq_add_one_iff, hd, hdm]
  have hp₀ : 0 < p := by omega
  refine pTypicalLength_eq_of_forall fun j ↦ ?_
  rw [mem_Ioc, and_iff_right (Nat.mul_pos hd (Nat.pow_pos hp₀)), Nat.lt_succ_iff,
    Nat.le_log_iff_pow_le hp (Nat.div_pos hdm hd).ne', Nat.le_div_iff_mul_le hd, mul_comm]

/-- For `p ≠ 0`, the `p`-typical length of `{1, …, m}` at `d` is the unique `s + 1` with
`d * p ^ s ≤ m < d * p ^ (s + 1)`, if there is one. -/
theorem pTypicalLength_Ioc_eq_add_one_iff (hp : p ≠ 0) :
    (Ioc m).pTypicalLength p d = s + 1 ↔ d * p ^ s ≤ m ∧ m < d * p ^ (s + 1) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have h (j : ℕ) : 0 < d * p ^ j := Nat.mul_pos hd (Nat.pow_pos (Nat.pos_of_ne_zero hp))
  simp [pTypicalLength_eq_add_one_iff, h]

/-- For `p ≠ 1`, the `p`-typical length of `{1, …, m}` at `d` is `0` exactly when `d` is not one of
`1, …, m`. -/
theorem pTypicalLength_Ioc_eq_zero_iff (hp : p ≠ 1) :
    (Ioc m).pTypicalLength p d = 0 ↔ d = 0 ∨ m < d := by
  have h := pTypicalLength_pos_iff (finite_setOf_mul_pow_mem (S := Ioc m) hp (by simp) d)
  rw [mem_Ioc] at h
  omega

/-- For `p ≠ 1`, if `m = d * p ^ j` is positive, the `p`-typical length of `{1, …, m}` at `d` is
`j + 1`. -/
theorem pTypicalLength_Ioc_of_mul_pow_eq (hp : p ≠ 1) (hm : m ≠ 0) (h : d * p ^ j = m) :
    (Ioc m).pTypicalLength p d = j + 1 := by
  subst h
  obtain rfl | hp : p = 0 ∨ 1 < p := by omega
  · simp_all [pTypicalLength_eq_add_one_iff, Nat.pos_iff_ne_zero]
  rw [pTypicalLength_Ioc_eq_add_one_iff (by omega)]
  exact ⟨le_rfl, Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_succ hp)
    (Nat.pos_of_ne_zero (left_ne_zero_of_mul hm))⟩

/-- For `p ≠ 1`, if `m + 1 = d * p ^ j`, the `p`-typical length of `{1, …, m}` at `d` is `j`. -/
theorem pTypicalLength_Ioc_of_mul_pow_eq_add_one (hp : p ≠ 1) (h : d * p ^ j = m + 1) :
    (Ioc m).pTypicalLength p d = j := by
  obtain rfl | hp : p = 0 ∨ 1 < p := by omega
  · obtain rfl : j = 0 := by by_contra hj; simp [hj] at h
    simp_all
  have hd : 0 < d := Nat.pos_of_ne_zero (left_ne_zero_of_mul (h.trans_ne m.succ_ne_zero))
  refine pTypicalLength_eq_of_forall fun i ↦ ?_
  rw [mem_Ioc, and_iff_right (Nat.mul_pos hd (Nat.pow_pos (by omega))), ← Nat.lt_succ_iff,
    Nat.succ_eq_add_one, ← h, Nat.mul_lt_mul_left hd, Nat.pow_lt_pow_iff_right hp]

/-- For `p ≠ 1`, enlarging `{1, …, m}` by `m + 1` raises the `p`-typical length by one at a `d` for
which `m + 1 = d * p ^ j` for some `j`. -/
theorem pTypicalLength_Ioc_add_one_of_eq (hp : p ≠ 1) (h : d * p ^ j = m + 1) :
    (Ioc (m + 1)).pTypicalLength p d = (Ioc m).pTypicalLength p d + 1 := by
  rw [pTypicalLength_Ioc_of_mul_pow_eq hp m.succ_ne_zero h,
    pTypicalLength_Ioc_of_mul_pow_eq_add_one hp h]

/-- Enlarging `{1, …, m}` by `m + 1` changes no `p`-typical length at a `d` for which `m + 1` is
not of the form `d * p ^ j`. -/
theorem pTypicalLength_Ioc_add_one_of_forall_ne (h : ∀ j, d * p ^ j ≠ m + 1) :
    (Ioc (m + 1)).pTypicalLength p d = (Ioc m).pTypicalLength p d := by
  simp only [pTypicalLength_def, mem_Ioc]
  congr! 3 with j
  have := h j
  omega

/-- For a prime `p` and `d ∣ m`, the `p`-typical length at `d` of the set of divisors of `m` is one
more than the exponent of `p` in `m / d`. For `m = p ^ a` and `d = 1` it is `a + 1`. -/
theorem pTypicalLength_divisors (hp : p.Prime) (hm : m ≠ 0) (h : d ∣ m) :
    (divisors m).pTypicalLength p d = (m / d).factorization p + 1 := by
  obtain ⟨c, rfl⟩ := h
  have hd := Nat.pos_of_ne_zero (left_ne_zero_of_mul hm)
  refine pTypicalLength_eq_of_forall fun j ↦ ?_
  rw [mem_divisors, and_iff_left hm, Nat.mul_dvd_mul_iff_left hd, Nat.mul_div_cancel_left c hd,
    hp.pow_dvd_iff_le_factorization (right_ne_zero_of_mul hm), Nat.lt_succ_iff]

/-! ### Products and sums over a truncation set -/

/-- For `p ≠ 1`, every element of `S` is `d * p ^ j` for some `d ∈ S` not divisible by `p`. -/
theorem exists_mem_withoutMultiples_mul_pow_eq (hp : p ≠ 1) (hn : n ∈ S) :
    ∃ d ∈ S.withoutMultiples {p}, ∃ j, d * p ^ j = n := by
  obtain ⟨j, d, hd, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (S.ne_zero_of_mem hn) p hp
  exact ⟨d, by simpa using ⟨S.mem_of_dvd hn (dvd_mul_left d _), hd⟩, j, mul_comm _ _⟩

/-- For `p ≠ 1`, every element of a finite truncation set `S` is `d * p ^ j` for a unique `d ∈ S`
not divisible by `p` and a unique `j` less than the `p`-typical length of `S` at `d`. So a product
over `S` is a double product over these `d` and `j`. -/
@[to_additive /-- For `p ≠ 1`, every element of a finite truncation set `S` is `d * p ^ j` for a
unique `d ∈ S` not divisible by `p` and a unique `j` less than the `p`-typical length of `S` at `d`.
So a sum over `S` is a double sum over these `d` and `j`. -/]
theorem prod_toFinset_eq_prod_prod_range {M : Type*} [CommMonoid M] (hp : p ≠ 1)
    (hS : (S : Set ℕ).Finite) (f : ℕ → M) :
    ∏ n ∈ hS.toFinset, f n =
      ∏ d ∈ hS.toFinset with ¬ p ∣ d, ∏ j ∈ Finset.range (S.pTypicalLength p d), f (d * p ^ j) := by
  have hmem {d j : ℕ} : d * p ^ j ∈ S ↔ j < S.pTypicalLength p d := mul_pow_mem_iff hp hS
  rw [Finset.prod_sigma']
  refine (Finset.prod_bij (fun x _ ↦ x.1 * p ^ x.2) ?_ ?_ ?_ fun _ _ ↦ rfl).symm
  · rintro ⟨d, j⟩ h
    simpa only [Set.Finite.mem_toFinset, SetLike.mem_coe, hmem, Finset.mem_range] using
      (Finset.mem_sigma.1 h).2
  · rintro ⟨d, j⟩ h ⟨d', j'⟩ h' heq
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, ← hmem] at h h' heq
    have hne := S.ne_zero_of_mem h.2
    have key := (Nat.maxPowDvdDiv_of_pow_mul_eq hne (mul_comm _ _) h.1.2).symm.trans
      (Nat.maxPowDvdDiv_of_pow_mul_eq hne ((mul_comm _ _).trans heq.symm) h'.1.2)
    simpa [and_comm] using key
  · intro m hm
    rw [Set.Finite.mem_toFinset, SetLike.mem_coe] at hm
    obtain ⟨d, hd, j, rfl⟩ := exists_mem_withoutMultiples_mul_pow_eq hp hm
    refine ⟨⟨d, j⟩, ?_, rfl⟩
    simpa [← hmem, hm] using hd

/-- For a prime `p`, a product over the pairs of `n` in a finite truncation set `S` and `s ∣ n` can
be taken over `d ∈ S` not divisible by `p`, `t ∣ d`, and exponents `i ≤ j` less than the `p`-typical
length of `S` at `d`: the pair is `(n, s) = (d * p ^ j, t * p ^ i)`. -/
@[to_additive /-- For a prime `p`, a sum over the pairs of `n` in a finite truncation set `S` and
`s ∣ n` can be taken over `d ∈ S` not divisible by `p`, `t ∣ d`, and exponents `i ≤ j` less than the
`p`-typical length of `S` at `d`: the pair is `(n, s) = (d * p ^ j, t * p ^ i)`. -/]
theorem prod_prod_divisors_eq {M : Type*} [CommMonoid M] (hp : p.Prime)
    (hS : (S : Set ℕ).Finite) (f : ℕ → ℕ → M) :
    ∏ n ∈ hS.toFinset, ∏ s ∈ n.divisors, f n s =
      ∏ d ∈ hS.toFinset with ¬ p ∣ d, ∏ t ∈ d.divisors,
        ∏ j ∈ Finset.range (S.pTypicalLength p d), ∏ i ∈ Finset.range (j + 1),
          f (d * p ^ j) (t * p ^ i) := by
  rw [prod_toFinset_eq_prod_prod_range hp.ne_one hS]
  refine Finset.prod_congr rfl fun d hd ↦ ?_
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [mul_comm _ (p ^ _),
    Nat.prod_divisors_prime_pow_mul hp (Finset.mem_filter.1 hd).2 j (f (p ^ j * d))]

/-- For a finite truncation set `S` and `p ≠ 1`, the `p`-typical lengths at the elements of `S` not
divisible by `p` add up to the number of elements of `S`. -/
theorem sum_pTypicalLength (hp : p ≠ 1) (hS : (S : Set ℕ).Finite) :
    ∑ d ∈ hS.toFinset with ¬ p ∣ d, S.pTypicalLength p d = (S : Set ℕ).ncard := by
  rw [Set.ncard_eq_toFinset_card _ hS, Finset.card_eq_sum_ones, sum_toFinset_eq_sum_sum_range hp hS]
  simp

/-- For a finite truncation set `S` and `p ≠ 1`, the `p`-typical lengths at all `d` not divisible
by `p` add up to the number of elements of `S`. -/
theorem finsum_pTypicalLength (hp : p ≠ 1) (hS : (S : Set ℕ).Finite) :
    ∑ᶠ (d : ℕ) (_ : ¬ p ∣ d), S.pTypicalLength p d = (S : Set ℕ).ncard := by
  rw [← sum_pTypicalLength hp hS]
  refine finsum_cond_eq_sum_of_cond_iff _ fun {d} hd ↦ ?_
  have : d ∈ S := by_contra fun h ↦ hd (pTypicalLength_eq_zero_of_notMem h)
  simp [this]

end TauCeti.BigWitt.TruncationSet
