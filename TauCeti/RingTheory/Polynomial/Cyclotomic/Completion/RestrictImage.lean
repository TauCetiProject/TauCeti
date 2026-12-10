/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.RestrictInjective
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.Polynomial.Cyclotomic.Comaximal

/-!
# Restrictions between cyclotomic completions are not surjective

For sets of orders `T ⊆ S`, the restriction `R[q]^S → R[q]^T` between Habiro's cyclotomic
completions is injective when every order of `S` is joined to `T` by adjacent orders inside `S`
(`TauCeti.CycloCompletion.restrict_injective_of_chain`). Habiro showed that over `ℤ` it is then
not surjective in three basic cases: from two adjacent orders to one of them, from the divisors of
`n` to the divisors of a proper divisor of `n`, and from all positive orders to a nonempty finite
set of them. His proof compares `p`-adic residues; here a unit does it.

Let `T` be finite, and `k ∈ S` a positive order whose cyclotomic polynomial `Φ_k` is coprime to
every `Φ_t`, `t ∈ T`, over a nonzero quotient `R ⧸ I`. A Bézout relation over `R ⧸ I` lifts to a
polynomial `1 - b F`, where `F` is the product of the `Φ_t`. It is a unit of `R[q]^T`, being `1`
modulo `F`, but not of `R[q]^S`, as modulo `I` it becomes a multiple of `Φ_k`. A bijective
restriction would match the units of the two rings, so an injective restriction is not
surjective: the inverse of `1 - b F` in `R[q]^T` is not a restriction. Over a nonzero ring
separated at every prime, such as `ℤ` or a ring of integers, a prime `ℓ` larger than the
adjacency indices of `k` with the orders of `T` is not a unit, and makes these indices units
modulo `ℓ`. This gives Habiro's three cases.

## Main results

* `TauCeti.CycloCompletion.not_surjective_restrict`: an injective restriction to a finite set of
  orders `T` is not surjective when some positive order of the source has cyclotomic polynomial
  coprime to those of `T` over a nonzero quotient of `R`.
* `TauCeti.CycloCompletion.not_surjective_restrict_of_isHausdorff`: over a nonzero ring separated
  at every prime, an injective restriction to a finite set of orders `T` is not surjective as soon
  as the source has a positive order outside `T`.
* `TauCeti.CycloCompletion.not_surjective_restrict_pair`,
  `TauCeti.CycloCompletion.not_surjective_restrict_divisors`,
  `TauCeti.CycloCompletion.not_surjective_restrict_pos`: Habiro's three cases.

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
when some positive order `k ∈ S` has cyclotomic polynomial coprime to those of the orders of `T`
over a nonzero quotient `R ⧸ I`. -/
theorem not_surjective_restrict {S T : Set ℕ} (hTS : T ⊆ S)
    (hinj : Function.Injective (restrict R hTS)) (hT : T.Finite) {k : ℕ} (hk : k ∈ S)
    (hk0 : 0 < k) {I : Ideal R} (hI : I ≠ ⊤)
    (hkT : ∀ t ∈ T, IsCoprime (cyclotomic k (R ⧸ I)) (cyclotomic t (R ⧸ I))) :
    ¬Function.Surjective (restrict R hTS) := by
  -- Over `R ⧸ I`, `Φ_k` is coprime to the product `F` of the `Φ_t`; lift a Bézout coefficient.
  obtain ⟨a, b, hab⟩ : IsCoprime (cyclotomic k (R ⧸ I)) (cycloProd (R ⧸ I) hT) := by
    rw [cycloProd_def]
    exact IsCoprime.prod_right fun t ht ↦ hkT t (hT.mem_toFinset.1 ht)
  obtain ⟨b, rfl⟩ := Polynomial.map_surjective _ Ideal.Quotient.mk_surjective b
  -- `1 - b * F` is a unit on `T`, hence on `S`; but over `R ⧸ I` it becomes `a * Φ_k`.
  intro hsurj
  have hbij : Function.Bijective (restrict R hTS) := ⟨hinj, hsurj⟩
  have hu : IsUnit (fromPoly R S (1 - b * cycloProd R hT)) := by
    rw [← isUnit_map_iff (AlgEquiv.ofBijective _ hbij), AlgEquiv.coe_ofBijective,
      restrict_fromPoly, isUnit_iff_isUnit_proj_cycloProd hT, PolyFamilyLimit.proj_fromPoly,
      map_sub, map_mul, AdjoinRoot.mk_self, mul_zero, sub_zero, map_one]
    exact isUnit_one
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hI
  have h := hu.map (CycloCompletion.map (Ideal.Quotient.mk I) S)
  rw [map_fromPoly, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, map_cycloProd,
    ← hab, add_sub_cancel_right, map_mul] at h
  exact not_isUnit_fromPoly_cyclotomic hk hk0 (isUnit_of_mul_isUnit_right h)

/-- Over a nonzero ring separated at every prime, such as `ℤ`, an injective restriction to a
finite set of orders `T` is not surjective as soon as the source has a positive order outside
`T`. -/
theorem not_surjective_restrict_of_isHausdorff [Nontrivial R]
    (hR : ∀ p : ℕ, p.Prime → IsHausdorff (Ideal.span {(p : R)}) R) {S T : Set ℕ} (hTS : T ⊆ S)
    (hinj : Function.Injective (restrict R hTS)) (hT : T.Finite) {k : ℕ} (hk : k ∈ S)
    (hk0 : 0 < k) (hkT : k ∉ T) : ¬Function.Surjective (restrict R hTS) := by
  -- A prime `ℓ` beyond the adjacency indices of `k` with the orders of `T` is not a unit of `R`,
  -- and these indices are units modulo `ℓ`.
  have hN : ∏ t ∈ hT.toFinset, cycloAdjIndex k t ≠ 0 := Finset.prod_ne_zero_iff.2 fun t ht h ↦
    hkT (cycloAdjIndex_eq_zero_iff.1 h ▸ hT.mem_toFinset.1 ht)
  obtain ⟨ℓ, hNℓ, hℓ⟩ := Nat.exists_infinite_primes (∏ t ∈ hT.toFinset, cycloAdjIndex k t + 1)
  refine not_surjective_restrict hTS hinj hT hk hk0 (I := Ideal.span {(ℓ : R)})
    (by rw [Ne, Ideal.span_singleton_eq_top]; exact (hR ℓ hℓ).not_isUnit_of_span_singleton)
    fun t ht ↦ ?_
  rw [isCoprime_cyclotomic_iff_isUnit_cycloAdjIndex (.inl hk0.ne')]
  have hcop : Nat.Coprime (cycloAdjIndex k t) ℓ := Nat.coprime_comm.1 <|
    hℓ.coprime_iff_not_dvd.2 fun h ↦ by
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hN)
        (h.trans (Finset.dvd_prod_of_mem _ (hT.mem_toFinset.2 ht)))
      omega
  have h := (Nat.isCoprime_iff_coprime.2 hcop).map (Int.castRingHom (R ⧸ Ideal.span {(ℓ : R)}))
  rwa [eq_intCast, eq_intCast, Int.cast_natCast, Int.cast_natCast,
    ← map_natCast (Ideal.Quotient.mk _) ℓ,
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), isCoprime_zero_right] at h

/-- **Habiro, Proposition 7.4(1).** Over a nonzero ring separated at every prime, such as `ℤ`,
restriction from two distinct adjacent orders `m` and `n` to `m` is not surjective. -/
theorem not_surjective_restrict_pair [Nontrivial R]
    (hR : ∀ p : ℕ, p.Prime → IsHausdorff (Ideal.span {(p : R)}) R) {m n : ℕ} (hmn : m ≠ n)
    (h : CycloAdjacent R m n) :
    ¬Function.Surjective (restrict R (Set.singleton_subset_iff.2 (Set.mem_insert m {n}))) := by
  -- Adjacent orders differ by a factor `p ^ a`, so they are positive.
  have hn : 0 < n := by
    obtain ⟨p, hp, ⟨a, -, hm | hn⟩, -⟩ := (cycloAdjacent_iff_of_ne hmn).1 h
    · exact Nat.pos_of_ne_zero fun hn ↦ hmn (by simp [hm, hn])
    · exact Nat.pos_of_ne_zero fun hn' ↦ hmn (by simpa [hn', hp.ne_zero, eq_comm] using hn)
  exact not_surjective_restrict_of_isHausdorff hR _
    (restrict_injective_of_isCycloAdjConnected (Relation.isChainConnectedOn_pair_iff.2 h)
      (Set.singleton_nonempty m) _) (Set.finite_singleton m) (Set.mem_insert_of_mem m rfl) hn
    hmn.symm

/-- **Habiro, Proposition 7.4(2).** Over a nonzero ring separated at every prime, such as `ℤ`,
for `m ∣ n ≠ 0` with `m ≠ n`, restriction from the divisors of `n` to the divisors of `m` is not
surjective. -/
theorem not_surjective_restrict_divisors [Nontrivial R]
    (hR : ∀ p : ℕ, p.Prime → IsHausdorff (Ideal.span {(p : R)}) R) {m n : ℕ} (hn : n ≠ 0)
    (hmn : m ∣ n) (hne : m ≠ n) :
    ¬Function.Surjective
      (restrict R (Finset.coe_subset.mpr (Nat.divisors_subset_of_dvd hn hmn))) :=
  not_surjective_restrict_of_isHausdorff hR _
    (restrict_divisors_injective hn hmn fun p hp ↦ hR p (Nat.prime_of_mem_primeFactors hp))
    (Finset.finite_toSet _) (by simpa using hn) (Nat.pos_of_ne_zero hn)
    fun h ↦ hne (Nat.dvd_antisymm hmn (Nat.dvd_of_mem_divisors h))

/-- **Habiro, Proposition 7.4(3).** Over a nonzero ring separated at every prime, such as `ℤ`,
restriction from all positive orders to a nonempty finite set of positive orders is not
surjective. -/
theorem not_surjective_restrict_pos [Nontrivial R]
    (hR : ∀ p : ℕ, p.Prime → IsHausdorff (Ideal.span {(p : R)}) R) {T : Set ℕ} (hT : T.Finite)
    (hTne : T.Nonempty) (hTpos : T ⊆ {n | 0 < n}) : ¬Function.Surjective (restrict R hTpos) := by
  obtain ⟨k, hk⟩ := (hT.insert 0).infinite_compl.nonempty
  rw [Set.mem_compl_iff, Set.mem_insert_iff, not_or] at hk
  exact not_surjective_restrict_of_isHausdorff hR hTpos (restrict_pos_injective hR hTne hTpos) hT
    (Nat.pos_of_ne_zero hk.1) (Nat.pos_of_ne_zero hk.1) hk.2

end CycloCompletion

end TauCeti
