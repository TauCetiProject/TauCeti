/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Order.KrullDimension

/-!
# The prime-chain index of cyclotomic descent

Fix a positive integer `m`. The cyclotomic polynomials `Φ_d` and `Φ_e` of two divisors of `m`
generate a proper ideal of `ℤ[q]` only when one of `d`, `e` is the other times a power of a prime
`p`, and then they meet over `p`. Wagner's finite descent for the cover of
`q ^ m - 1 = ∏_{d ∣ m} Φ_d` by the closed pieces `Φ_d = 0` is therefore indexed by the singletons
`{d}` of the divisors of `m` together with, for each prime factor `p` of `m` and each divisor `d`
of `m` prime to `p`, the maximal `p`-power chain `{d, d p, …, d p ^ v_p(m)}` of divisors of `m`
(`TauCeti.CyclotomicIndex.primeChain`). The finset `TauCeti.CyclotomicIndex.vertices m` collects
these subsets of the divisors of `m`; it is ordered by inclusion, for instance through the
inherited order on its coercion to a type. A chain through a prime `p` not dividing `m` is the
singleton of its starting divisor (`TauCeti.CyclotomicIndex.primeChain_eq_singleton`).

The index has height one. Every vertex is minimal or maximal: a strict inclusion of vertices goes
from a singleton to a chain, and no two strict inclusions compose
(`TauCeti.CyclotomicIndex.height_one`, `TauCeti.CyclotomicIndex.krullDim_le_one`). The edges are
the consecutive prime steps: whenever `p d` divides `m` for a prime `p`, exactly one vertex
contains both `d` and `p d`, the `p`-power chain through the `p`-free part of `d`
(`TauCeti.CyclotomicIndex.existsUnique_mem_vertices`,
`TauCeti.CyclotomicIndex.eq_primeChain_of_mem_of_mul_mem`). In the proof of Wagner's Corollary 2.4,
these two facts reduce descent data on the index to an object for each divisor and a comparison
along each consecutive prime step, with no cocycle condition.

## Main definitions

* `TauCeti.CyclotomicIndex.primeChain m d p`: the finset `{d p ^ i | i ≤ v_p(m)}`.
* `TauCeti.CyclotomicIndex.vertices m`: the singleton divisors of `m` and the maximal prime-power
  chains of divisors of `m`.

## Main results

* `TauCeti.CyclotomicIndex.mem_vertices`: a vertex is a singleton divisor, or the chain
  `primeChain m d p` for a prime factor `p` of `m` and a divisor `d` of `m` prime to `p`.
* `TauCeti.CyclotomicIndex.subset_divisors_of_mem_vertices`,
  `TauCeti.CyclotomicIndex.nonempty_of_mem_vertices`: vertices are nonempty sets of divisors.
* `TauCeti.CyclotomicIndex.primeChain_eq_of_subset`: a chain at a prime factor of `m` that is
  contained in a vertex is equal to that vertex, so such a chain is a maximal vertex.
* `TauCeti.CyclotomicIndex.height_one`: of two composable inclusions of vertices, one is an
  equality; `TauCeti.CyclotomicIndex.krullDim_le_one` states this as `Order.krullDim ≤ 1`.
* `TauCeti.CyclotomicIndex.existsUnique_mem_vertices`: each consecutive prime step `d`, `p d` of
  divisors of `m` lies in exactly one vertex.

## References

* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782v2, §2.1, proof of
  Corollary 2.4, p. 15, for the index spanned by the chains `T_{d,p}`.
-/

public section

open Finset

namespace TauCeti.CyclotomicIndex

/-- The `p`-power chain `{d, d p, …, d p ^ v_p(m)}` through `d`, where `v_p(m)` is the multiplicity
of `p` in `m`. For a prime `p` and a divisor `d` of `m` prime to `p`, it is the maximal `p`-power
chain of divisors of `m` starting at `d`, and a vertex of the index
(`TauCeti.CyclotomicIndex.primeChain_mem_vertices`). The definition is total: for instance
`primeChain m d p = {d}` when `p` does not divide `m`
(`TauCeti.CyclotomicIndex.primeChain_eq_singleton`). -/
def primeChain (m d p : ℕ) : Finset ℕ :=
  (range (m.factorization p + 1)).image fun i ↦ d * p ^ i

/-- The prime-chain index of cyclotomic descent at level `m`: the singletons `{d}` of the divisors
`d` of `m`, and the chains `primeChain m d p` for the prime factors `p` of `m` and the divisors `d`
of `m` prime to `p`. It is ordered by inclusion. -/
def vertices (m : ℕ) : Finset (Finset ℕ) :=
  m.divisors.image (fun d ↦ {d}) ∪
    m.primeFactors.biUnion fun p ↦
      (m.divisors.filter fun d ↦ ¬p ∣ d).image fun d ↦ primeChain m d p

/-- `primeChain m d p` is the image of `i ↦ d p ^ i` on `0, …, v_p(m)`. -/
theorem primeChain_def (m d p : ℕ) :
    primeChain m d p = (range (m.factorization p + 1)).image fun i ↦ d * p ^ i :=
  (rfl)

/-- `vertices m` is the union of the singleton divisors and of the chains at the prime factors. -/
theorem vertices_def (m : ℕ) :
    vertices m = m.divisors.image (fun d ↦ {d}) ∪
      m.primeFactors.biUnion fun p ↦
        (m.divisors.filter fun d ↦ ¬p ∣ d).image fun d ↦ primeChain m d p :=
  (rfl)

variable {m d p : ℕ}

/-- The elements of `primeChain m d p` are the `d p ^ i` with `i ≤ v_p(m)`. -/
@[simp]
theorem mem_primeChain {x : ℕ} : x ∈ primeChain m d p ↔ ∃ i ≤ m.factorization p, d * p ^ i = x := by
  simp [primeChain]

/-- A chain contains its starting point. -/
theorem self_mem_primeChain : d ∈ primeChain m d p :=
  mem_primeChain.2 ⟨0, Nat.zero_le _, by simp⟩

/-- If `p` does not occur in `m`, for instance if `p` does not divide `m` or is not prime, the
chain through `d` is `{d}`. -/
theorem primeChain_eq_singleton (h : m.factorization p = 0) : primeChain m d p = {d} := by
  rw [primeChain, h]
  simp

/-- For `d ≠ 0`, the chain `primeChain m d p` has `v_p(m) + 1` elements. -/
theorem card_primeChain (hd : d ≠ 0) : (primeChain m d p).card = m.factorization p + 1 := by
  by_cases hp : p.Prime
  · rw [primeChain, card_image_of_injective _ fun i j h ↦ Nat.pow_right_injective hp.two_le
      (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd) h), card_range]
  · have h := Nat.factorization_eq_zero_of_not_prime m hp
    rw [primeChain_eq_singleton h, h, card_singleton]

/-- For a divisor `d` of `m ≠ 0` prime to `p`, the chain `primeChain m d p` consists of divisors
of `m`. -/
theorem primeChain_subset_divisors (hm : m ≠ 0) (hd : d ∣ m) (hpd : ¬p ∣ d) :
    primeChain m d p ⊆ m.divisors := by
  by_cases hp : p.Prime
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_primeChain.1 hx
    have hdvd : d * p ^ m.factorization p ∣ m :=
      ((hp.coprime_iff_not_dvd.2 hpd).symm.pow_right _).mul_dvd_of_dvd_of_dvd hd
        (Nat.ordProj_dvd m p)
    exact Nat.mem_divisors.2 ⟨(mul_dvd_mul_left d (pow_dvd_pow p hi)).trans hdvd, hm⟩
  · rw [primeChain_eq_singleton (Nat.factorization_eq_zero_of_not_prime m hp)]
    exact singleton_subset_iff.2 (Nat.mem_divisors.2 ⟨hd, hm⟩)

/-- A vertex is a singleton divisor of `m`, or the chain `primeChain m d p` for a prime factor `p`
of `m` and a divisor `d` of `m` prime to `p`. -/
@[simp]
theorem mem_vertices {S : Finset ℕ} :
    S ∈ vertices m ↔ (∃ d ∈ m.divisors, S = {d}) ∨
      ∃ p ∈ m.primeFactors, ∃ d ∈ m.divisors, ¬p ∣ d ∧ S = primeChain m d p := by
  simp only [vertices, mem_union, mem_image, mem_biUnion, mem_filter]
  refine or_congr (exists_congr fun d ↦ and_congr_right fun _ ↦ eq_comm)
    (exists_congr fun p ↦ and_congr_right fun _ ↦ exists_congr fun d ↦ ?_)
  rw [and_assoc, eq_comm]

/-- The index at level zero is empty. -/
@[simp]
theorem vertices_zero : vertices 0 = ∅ := by
  simp [vertices]

/-- The singleton of a divisor of `m` is a vertex. -/
theorem singleton_mem_vertices (hd : d ∈ m.divisors) : {d} ∈ vertices m :=
  mem_vertices.2 (.inl ⟨d, hd, rfl⟩)

/-- For a divisor `d` of `m ≠ 0` prime to `p`, the chain `primeChain m d p` is a vertex. It is the
singleton `{d}` unless `p` is a prime factor of `m`. -/
theorem primeChain_mem_vertices (hm : m ≠ 0) (hd : d ∣ m) (hpd : ¬p ∣ d) :
    primeChain m d p ∈ vertices m := by
  by_cases hp : p ∈ m.primeFactors
  · exact mem_vertices.2 (.inr ⟨p, hp, d, Nat.mem_divisors.2 ⟨hd, hm⟩, hpd, rfl⟩)
  · rw [primeChain_eq_singleton (Finsupp.notMem_support_iff.1 (by rwa [Nat.support_factorization]))]
    exact singleton_mem_vertices (Nat.mem_divisors.2 ⟨hd, hm⟩)

/-- Every vertex consists of divisors of `m`. -/
theorem subset_divisors_of_mem_vertices {S : Finset ℕ} (hS : S ∈ vertices m) :
    S ⊆ m.divisors := by
  rcases mem_vertices.1 hS with ⟨d, hd, rfl⟩ | ⟨p, hp, d, hd, hpd, rfl⟩
  · exact singleton_subset_iff.2 hd
  · exact primeChain_subset_divisors (Nat.mem_primeFactors.1 hp).2.2
      (Nat.dvd_of_mem_divisors hd) hpd

/-- Every vertex is nonempty. -/
theorem nonempty_of_mem_vertices {S : Finset ℕ} (hS : S ∈ vertices m) : S.Nonempty := by
  rcases mem_vertices.1 hS with ⟨d, -, rfl⟩ | ⟨p, -, d, -, -, rfl⟩
  · exact singleton_nonempty d
  · exact ⟨d, self_mem_primeChain⟩

/-- A vertex that contains `d` and `p d`, for a prime `p`, is the `p`-power chain through the
`p`-free part of `d`. -/
theorem eq_primeChain_of_mem_of_mul_mem {S : Finset ℕ} (hS : S ∈ vertices m) (hp : p.Prime)
    (hd : d ∈ S) (hpd : p * d ∈ S) : S = primeChain m (ordCompl[p] d) p := by
  rcases mem_vertices.1 hS with ⟨e, he, rfl⟩ | ⟨q, hq, e, he, hqe, rfl⟩
  · -- A singleton cannot contain both `d` and `p d`, as `d ≠ 0` and `p ≠ 1`.
    rw [mem_singleton] at hd hpd
    subst hd
    exact absurd (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_mem_divisors he)
      (hpd.trans (one_mul _).symm)) hp.one_lt.ne'
  · obtain ⟨i, -, rfl⟩ := mem_primeChain.1 hd
    obtain ⟨j, -, hj⟩ := mem_primeChain.1 hpd
    have hq' := Nat.prime_of_mem_primeFactors hq
    -- Cancelling `e` gives `q ^ j = p q ^ i`, so the prime `p` divides `q ^ j` and is `q`.
    have hqj : q ^ j = p * q ^ i := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors he)
      (by rw [hj, mul_left_comm])
    obtain rfl : p = q := (Nat.prime_dvd_prime_iff_eq hp hq').1
      (hp.dvd_of_dvd_pow (hqj ▸ dvd_mul_right p _))
    rw [mul_comm, Nat.ordCompl_self_pow_mul _ _ hp,
      (Nat.ordCompl_eq_self_iff_zero_or_not_dvd e hp).2 (.inr hqe)]

/-- **Consecutive prime steps lie in a unique vertex.** If `p` is prime and `p d` divides
`m ≠ 0`, exactly one vertex contains both `d` and `p d`: the `p`-power chain through the `p`-free
part of `d` (`TauCeti.CyclotomicIndex.eq_primeChain_of_mem_of_mul_mem`). -/
theorem existsUnique_mem_vertices (hm : m ≠ 0) (hp : p.Prime) (hpd : p * d ∣ m) :
    ∃! S, S ∈ vertices m ∧ d ∈ S ∧ p * d ∈ S := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [mul_zero, zero_dvd_iff] at hpd
    exact hm hpd
  -- Write `d = e p ^ k` with `e` prime to `p`; then `k + 1 ≤ v_p(m)`.
  have hk : d.factorization p + 1 ≤ m.factorization p := by
    have := (Nat.factorization_le_iff_dvd (mul_ne_zero hp.ne_zero hd0) hm).2 hpd p
    rwa [Nat.factorization_mul hp.ne_zero hd0, add_apply, hp.factorization_self,
      add_comm] at this
  have hd : ordCompl[p] d * p ^ d.factorization p = d := by
    rw [mul_comm, Nat.ordProj_mul_ordCompl_eq_self]
  refine ⟨primeChain m (ordCompl[p] d) p, ⟨primeChain_mem_vertices hm
    ((Nat.ordCompl_dvd d p).trans ((dvd_mul_left d p).trans hpd)) (Nat.not_dvd_ordCompl hp hd0),
    mem_primeChain.2 ⟨_, (Nat.le_succ _).trans hk, hd⟩,
    mem_primeChain.2 ⟨_, hk, by rw [pow_succ, ← mul_assoc, hd, mul_comm]⟩⟩,
    fun S ⟨hS, hdS, hpdS⟩ ↦ eq_primeChain_of_mem_of_mul_mem hS hp hdS hpdS⟩

/-- A chain at a prime factor `p` of `m` that is contained in a vertex is equal to that vertex, so
such a chain is a maximal vertex. -/
theorem primeChain_eq_of_subset {U : Finset ℕ} (hp : p ∈ m.primeFactors) (hU : U ∈ vertices m)
    (h : primeChain m d p ⊆ U) : primeChain m d p = U := by
  obtain ⟨hp', hpm, hm⟩ := Nat.mem_primeFactors.1 hp
  -- The last element `d p ^ v_p(m)` divides `m`, so `d` is prime to `p`.
  have hpd : ¬p ∣ d := fun hdvd ↦ Nat.pow_succ_factorization_not_dvd hm hp' <| by
    rw [pow_succ']
    exact (mul_dvd_mul_right hdvd _).trans (Nat.dvd_of_mem_divisors
      (subset_divisors_of_mem_vertices hU (h (mem_primeChain.2 ⟨_, le_rfl, rfl⟩))))
  -- The chain contains `d` and `p d`, so `U` is the chain through `d`.
  have hmem : p * d ∈ primeChain m d p :=
    mem_primeChain.2 ⟨1, hp'.factorization_pos_of_dvd hm hpm, by rw [pow_one, mul_comm]⟩
  rw [eq_primeChain_of_mem_of_mul_mem hU hp' (h self_mem_primeChain) (h hmem),
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd d hp').2 (.inr hpd)]

/-- **The prime-chain index has height one.** Of two composable inclusions `S ⊆ T ⊆ U` of
vertices, one is an equality: an inclusion of distinct vertices goes from a singleton to a chain,
and a vertex that is a chain is contained in no other vertex
(`TauCeti.CyclotomicIndex.primeChain_eq_of_subset`). -/
theorem height_one {S T U : Finset ℕ} (hS : S ∈ vertices m) (hT : T ∈ vertices m)
    (hU : U ∈ vertices m) (hST : S ⊆ T) (hTU : T ⊆ U) : S = T ∨ T = U := by
  rcases mem_vertices.1 hT with ⟨t, -, rfl⟩ | ⟨p, hp, d, -, -, rfl⟩
  · exact .inl ((nonempty_of_mem_vertices hS).subset_singleton_iff.1 hST)
  · exact .inr (primeChain_eq_of_subset hp hU hTU)

/-- The prime-chain index, ordered by inclusion, has Krull dimension at most one: every vertex is
minimal or maximal. -/
theorem krullDim_le_one (m : ℕ) : Order.krullDim (vertices m) ≤ 1 := by
  refine Order.krullDim_le_one_iff.2 fun T ↦ or_iff_not_imp_left.2 fun hT U hTU ↦ ?_
  obtain ⟨S, hST⟩ := not_isMin_iff.1 hT
  rcases height_one S.property T.property U.property hST.le hTU with h | h
  · exact absurd (Subtype.ext h) hST.ne
  · exact (Subtype.ext h).ge

/-- A nontrivial subset of a vertex lies on a prime chain, with the prime dividing the level
and the starting order prime to it. -/
theorem exists_primeChain_of_subset_vertex {S T : Finset ℕ} (hS : S.Nontrivial)
    (hT : T ∈ vertices m) (h : S ⊆ T) :
    ∃ p ∈ m.primeFactors, ∃ d ∈ m.divisors, ¬p ∣ d ∧ T = primeChain m d p := by
  refine (mem_vertices.1 hT).resolve_left ?_
  rintro ⟨d, -, rfl⟩
  exact hS.not_subset_singleton h

/-- Two vertices sharing at least two orders agree, even when the shared orders are
not consecutive along either chain. -/
theorem eq_of_nontrivial_subset {S T U : Finset ℕ} (hS : S.Nontrivial)
    (hT : T ∈ vertices m) (hU : U ∈ vertices m) (ht : S ⊆ T) (hu : S ⊆ U) : T = U := by
  obtain ⟨p, hp, d, hd, hpd, rfl⟩ := exists_primeChain_of_subset_vertex hS hT ht
  obtain ⟨q, hq, e, he, hqe, rfl⟩ := exists_primeChain_of_subset_vertex hS hU hu
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hq' := Nat.prime_of_mem_primeFactors hq
  obtain ⟨x, hx, y, hy, hxy⟩ := hS
  obtain ⟨i, -, rfl⟩ := mem_primeChain.1 (ht hx)
  obtain ⟨j, -, rfl⟩ := mem_primeChain.1 (ht hy)
  obtain ⟨k, -, hk⟩ := mem_primeChain.1 (hu hx)
  obtain ⟨l, -, hl⟩ := mem_primeChain.1 (hu hy)
  -- Only the exponent of the chain prime can vary between the two shared orders.
  have hd0 := (Nat.pos_of_mem_divisors hd).ne'
  have he0 := (Nat.pos_of_mem_divisors he).ne'
  have hpq : q = p := by
    by_contra hne
    have hval : (d * p ^ i).factorization p = (d * p ^ j).factorization p := by
      rw [← hk, ← hl]
      simp [Nat.factorization_mul he0 (pow_ne_zero _ hq'.ne_zero), hq'.factorization_pow,
        Finsupp.single_eq_of_ne' hne]
    simp only [Nat.factorization_mul hd0 (pow_ne_zero _ hp'.ne_zero),
      add_apply, Nat.factorization_pow_self hp', add_right_inj] at hval
    exact hxy (by rw [hval])
  subst q
  have hed := congrArg (fun n ↦ ordCompl[p] n) hk
  simp only [Nat.ordCompl_mul, Nat.ordCompl_self_pow hp', mul_one,
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd d hp').2 (.inr hpd),
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd e hp').2 (.inr hqe)] at hed
  rw [hed]

/-- A nonempty family of divisors lying in a single infinite prime chain is contained in a
vertex. The chain may start at an order divisible by the prime. -/
theorem exists_vertex_of_subset_range_mul_pow {S : Finset ℕ} (hS : S.Nonempty)
    (hdiv : S ⊆ m.divisors) (hp : p.Prime)
    (h : (S : Set ℕ) ⊆ Set.range fun i ↦ d * p ^ i) :
    ∃ T ∈ vertices m, S ⊆ T := by
  obtain ⟨x, hx⟩ := hS
  obtain ⟨i, rfl⟩ := h hx
  obtain ⟨hdm, hm⟩ := Nat.mem_divisors.1 (hdiv hx)
  have hd := (dvd_mul_right d _).trans hdm
  have hd0 := ne_zero_of_dvd_ne_zero hm hd
  refine ⟨primeChain m (ordCompl[p] d) p, primeChain_mem_vertices hm
    ((Nat.ordCompl_dvd d p).trans hd) (Nat.not_dvd_ordCompl hp hd0), ?_⟩
  intro y hy
  have hym := Nat.dvd_of_mem_divisors (hdiv hy)
  have hle := (Nat.factorization_le_iff_dvd (ne_zero_of_dvd_ne_zero hm hym) hm).2 hym p
  refine mem_primeChain.2 ⟨_, hle, ?_⟩
  have heq : ordCompl[p] y = ordCompl[p] d := by
    obtain ⟨j, rfl⟩ := h hy
    dsimp only
    rw [mul_comm, Nat.ordCompl_self_pow_mul _ _ hp]
  rw [← heq, mul_comm, Nat.ordProj_mul_ordCompl_eq_self]

end TauCeti.CyclotomicIndex
