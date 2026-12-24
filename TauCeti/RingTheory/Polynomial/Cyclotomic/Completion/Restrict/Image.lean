/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Restrict.Injective
import TauCeti.RingTheory.Polynomial.Cyclotomic.Comaximal
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Restrict.Basic

/-!
# Restrictions between cyclotomic completions are not surjective

For sets of orders `T ⊆ S`, the restriction `R[q]^S → R[q]^T` between Habiro's cyclotomic
completions is injective when every order of `S` is joined to `T` by adjacent orders inside `S`
(`TauCeti.CycloCompletion.restrict_injective_of_chain`). Habiro showed that over `ℤ` it is then
not surjective in three basic cases: from two distinct adjacent orders to one of them, from the
divisors of `n` to the divisors of a proper divisor of `n`, and from all positive orders to a
nonempty finite set of positive orders. His proof compares `p`-adic residues; here a unit does it.

By `TauCeti.CycloCompletion.restrict_not_surjective`, an injective restriction to a finite set of
orders `T` is not surjective when some positive order `k` of the source has cyclotomic polynomial
coprime to those of the orders of `T` over a nonzero quotient of `R`. Modulo a natural number `N`
that is not a unit of `R`, this holds when the adjacency indices of `k` with the orders of `T` are
coprime to `N` (`TauCeti.isCoprime_cyclotomic_iff_isUnit_cycloAdjIndex`). In the three cases:

* for two distinct adjacent orders, the index is the prime `p` whose power is their ratio;
* for the divisors of `n`, the index of `n` with a divisor `t` of `m` divides `n t`, so it is
  coprime to every number coprime to `n`;
* from all positive orders to `T`, the restriction factors through `T ∪ {k}` for
  `k = t₀ p ^ a`, where `t₀ ∈ T` and `p ^ a` exceeds the orders of `T`. If `R` is separated at
  the prime `p`, then `k` is adjacent to `t₀`, and its indices with the orders of `T` are `1` or
  `p`.

Over `ℤ`, every natural number other than `1` is a nonunit, and `ℤ` is separated at every prime.

## Main results

* `TauCeti.CycloCompletion.restrict_not_surjective_of_cycloAdjIndex_coprime`: an injective
  restriction to a finite set of orders `T` is not surjective when the source has a positive order
  whose adjacency indices with the orders of `T` are coprime to a natural number that is not a
  unit of `R`.
* `TauCeti.CycloCompletion.restrict_pair_not_surjective`,
  `TauCeti.CycloCompletion.restrict_divisors_not_surjective`,
  `TauCeti.CycloCompletion.restrict_pos_not_surjective`: Habiro's three cases.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. Res. Inst. Math. Sci. **40**
  (2004), 1127–1146, Proposition 7.4, pp. 1144–1145.
-/

public section

open Polynomial

namespace TauCeti

namespace CycloCompletion

variable {R : Type*} [CommRing R]

/-- An injective restriction `R[q]^S → R[q]^T` to a finite set of orders `T` is not surjective
when some positive order `k ∈ S` has adjacency indices with the orders of `T` coprime to a natural
number `N` that is not a unit of `R`: modulo `N`, the cyclotomic polynomial of `k` is then coprime
to those of the orders of `T`. -/
theorem restrict_not_surjective_of_cycloAdjIndex_coprime {S T : Set ℕ} (hTS : T ⊆ S)
    (hinj : Function.Injective (restrict R hTS)) (hT : T.Finite) {k : ℕ} (hk : k ∈ S)
    (hk0 : 0 < k) {N : ℕ} (hN : ¬IsUnit (N : R)) (hkT : ∀ t ∈ T, (cycloAdjIndex k t).Coprime N) :
    ¬Function.Surjective (restrict R hTS) := by
  refine restrict_not_surjective hTS hinj hT hk hk0 (I := Ideal.span {(N : R)})
    (by rwa [Ne, Ideal.span_singleton_eq_top]) fun t ht ↦ ?_
  rw [isCoprime_cyclotomic_iff_isUnit_cycloAdjIndex (.inl hk0.ne')]
  -- `N` vanishes modulo `N`, so a Bézout relation of the index with `N` inverts the index.
  have hN0 : (N : R ⧸ Ideal.span {(N : R)}) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.mk_singleton_self]
  simpa [hN0, isCoprime_zero_right] using
    (Nat.isCoprime_iff_coprime.2 (hkT t ht)).map (Int.castRingHom (R ⧸ Ideal.span {(N : R)}))

/-- **Habiro, Proposition 7.4(1).** Restriction from two adjacent orders `m` and `n` to `m` is
not surjective when their adjacency index is coprime to a natural number `N` that is not a unit
of `R`, such as the index plus one over `ℤ`. The orders are then distinct, as the index of equal
orders is `0`. -/
theorem restrict_pair_not_surjective {m n : ℕ} (h : CycloAdjacent R m n) {N : ℕ}
    (hN : ¬IsUnit (N : R)) (hmnN : (cycloAdjIndex m n).Coprime N) :
    ¬Function.Surjective (restrict R (Set.singleton_subset_iff.2 (Set.mem_insert m {n}))) := by
  have : Nontrivial R := nontrivial_of_ne (N : R) 1 fun h1 ↦ hN (h1 ▸ isUnit_one)
  have hmn : m ≠ n := by
    rintro rfl
    rw [cycloAdjIndex_self, Nat.coprime_zero_left] at hmnN
    exact hN (by simp [hmnN])
  -- Distinct adjacent orders differ by a factor `p ^ a` with `a > 0`, so they are positive.
  have hn : 0 < n := by
    obtain ⟨p, hp, ⟨a, -, hm | hn⟩, -⟩ := (cycloAdjacent_iff_of_ne (R := R) hmn).1 h
    · exact Nat.pos_of_ne_zero fun hn ↦ hmn (by simp [hm, hn])
    · exact Nat.pos_of_ne_zero fun hn' ↦ hmn (by simpa [hn', hp.ne_zero, eq_comm] using hn)
  exact restrict_not_surjective_of_cycloAdjIndex_coprime _
    (restrict_injective_of_isCycloAdjConnected (Relation.isChainConnectedOn_pair_iff.2 h)
      (Set.singleton_nonempty m) _) (Set.finite_singleton m) (Set.mem_insert_of_mem m rfl) hn hN
    fun t ht ↦ by rwa [ht, cycloAdjIndex_comm]

/-- **Habiro, Proposition 7.4(2).** Let `R` be `p`-adically separated for every prime `p`
dividing `n ≠ 0`, so that for `m ∣ n` the restriction from the divisors of `n` to the divisors of
`m` is injective. If `m ≠ n` and `n` is coprime to a natural number `N` that is not a unit of `R`,
such as `n + 1` over `ℤ`, this restriction is not surjective. -/
theorem restrict_divisors_not_surjective {m n : ℕ} (hn : n ≠ 0) (hmn : m ∣ n) (hne : m ≠ n)
    (h : ∀ p ∈ n.primeFactors, IsHausdorff (Ideal.span {(p : R)}) R) {N : ℕ}
    (hN : ¬IsUnit (N : R)) (hnN : n.Coprime N) :
    ¬Function.Surjective
      (restrict R (Finset.coe_subset.mpr (Nat.divisors_subset_of_dvd hn hmn))) := by
  refine restrict_not_surjective_of_cycloAdjIndex_coprime _ (restrict_divisors_injective hn hmn h)
    (Finset.finite_toSet _) (by simpa using hn) (Nat.pos_of_ne_zero hn) hN fun t ht ↦ ?_
  -- The index of `n` with a divisor `t ≠ n` of `m` divides `n * t`, which is coprime to `N`.
  have htm : t ∣ m := Nat.dvd_of_mem_divisors ht
  have hnt : n ≠ t := fun hnt ↦ hne (Nat.dvd_antisymm hmn (hnt ▸ htm))
  exact Nat.Coprime.coprime_dvd_left (cycloAdjIndex_dvd_mul hnt)
    (Nat.Coprime.mul_left hnN (Nat.Coprime.coprime_dvd_left (htm.trans hmn) hnN))

/-- **Habiro, Proposition 7.4(3).** Let `R` be `p`-adically separated for a prime `p` coprime to
a natural number `N` that is not a unit of `R`, such as `p = 2` and `N = 3` over `ℤ`. Then
restriction from all positive orders to a nonempty finite set of positive orders is not
surjective. -/
theorem restrict_pos_not_surjective {p : ℕ} (hp : p.Prime)
    (hpR : IsHausdorff (Ideal.span {(p : R)}) R) {N : ℕ} (hN : ¬IsUnit (N : R))
    (hpN : p.Coprime N) {T : Set ℕ} (hT : T.Finite) (hTne : T.Nonempty)
    (hTpos : T ⊆ {n | 0 < n}) : ¬Function.Surjective (restrict R hTpos) := by
  -- Take `t₀ ∈ T` and `k = t₀ p ^ (B + 1)`, where `p ^ (B + 1)` exceeds the orders of `T`.
  obtain ⟨t₀, ht₀⟩ := hTne
  obtain ⟨B, hB⟩ := hT.bddAbove
  have hlt : ∀ t ∈ T, t < p ^ (B + 1) := fun t ht ↦
    (hB ht).trans_lt ((Nat.lt_succ_self B).trans (Nat.lt_pow_self hp.one_lt))
  obtain ⟨k, hk⟩ : ∃ k, k = t₀ * p ^ (B + 1) := ⟨_, rfl⟩
  have hk0 : 0 < k := hk ▸ Nat.mul_pos (hTpos ht₀) (pow_pos hp.pos _)
  have hkT : ∀ t ∈ T, t < k := fun t ht ↦
    hk ▸ (hlt t ht).trans_le (Nat.le_mul_of_pos_left _ (hTpos ht₀))
  -- The restriction factors through `T ∪ {k}`.
  intro hsurj
  rw [← restrict_comp (Set.subset_insert k T) (Set.insert_subset hk0 hTpos),
    AlgHom.coe_comp] at hsurj
  refine restrict_not_surjective_of_cycloAdjIndex_coprime (Set.subset_insert k T) ?_ hT
    (Set.mem_insert k T) hk0 hN ?_ hsurj.of_comp
  · -- `k` is adjacent to `t₀`, and the other orders lie in `T`.
    refine restrict_injective_of_chain _ fun n hn ↦ ?_
    rcases hn with rfl | hn
    · refine ⟨t₀, ht₀, .single ⟨Set.mem_insert_of_mem _ ht₀, Set.mem_insert _ _, ?_⟩⟩
      rw [hk, cycloAdjacent_self_mul_prime_pow_iff (R := R) (hTpos ht₀).ne' hp B.succ_ne_zero]
      exact hpR
    · exact ⟨n, hn, .refl⟩
  -- The adjacency index of `k` with an order `t` of `T` is `1` or `p`: `t < k`, so `k = t q ^ b`
  -- for the index `q`, and `q = p` as otherwise `p ^ (B + 1)` would divide `t`.
  intro t ht
  obtain h0 | h1 | hq := cycloAdjIndex_eq_zero_or_eq_one_or_prime k t
  · exact absurd (cycloAdjIndex_eq_zero_iff.1 h0) (hkT t ht).ne'
  · rw [h1]
    exact Nat.coprime_one_left N
  generalize hkq : cycloAdjIndex k t = q at hq ⊢
  obtain ⟨-, b, -, hkt | htk⟩ := (cycloAdjIndex_eq_iff_of_prime hq).1 hkq
  · obtain rfl : q = p := by
      by_contra hqp
      have hdvd : p ^ (B + 1) ∣ t * q ^ b := by
        rw [← hkt, hk]
        exact dvd_mul_left _ _
      exact (hlt t ht).not_ge (Nat.le_of_dvd (hTpos ht)
        ((Nat.Coprime.pow _ _ ((Nat.coprime_primes hp hq).2 (Ne.symm hqp))).dvd_of_dvd_mul_right
          hdvd))
    exact hpN
  · exact absurd (htk ▸ Nat.le_mul_of_pos_right _ (pow_pos hq.pos b)) (hkT t ht).not_ge

end CycloCompletion

end TauCeti
