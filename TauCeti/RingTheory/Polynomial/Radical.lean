/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Radical.Basic

import TauCeti.RingTheory.Polynomial.Localization

/-!
# Zeros and separability of the radical of a polynomial

Let `R` be a commutative ring equipped with normalization (`NormalizationMonoid`) and unique
factorization (`UniqueFactorizationMonoid`), and let `f` be a polynomial in `R[X]`. For `f ≠ 0`,
`radical f` is the product of the distinct normalized prime factors of `f` in `R[X]`, each
occurring once; for `f = 0`, `radical 0 = 1`.

* `Polynomial.roots_toFinset_map_radical`: after any ring map to a domain, the images of
  `radical f` and `f` have the same finite set of roots (`roots.toFinset`). For `f ≠ 0` this holds
  because `radical f ∣ f ∣ radical f ^ n` (by Mathlib's
  `UniqueFactorizationMonoid.radical_dvd_self` and
  `UniqueFactorizationMonoid.exists_dvd_radical_self_pow`), so the two images vanish together, and
  `roots 0` is empty. For `f = 0` both sets are empty, as `radical 0 = 1`.
* `Polynomial.separable_map_radical`: if the fraction field `K` of `R` is perfect, then for every
  commutative `K`-algebra `L` (compatibly an `R`-algebra via `R → K → L`), the image of `radical f`
  along `algebraMap R L` is separable. By `UniqueFactorizationMonoid.squarefree_radical`,
  `radical f` is squarefree in `R[X]`; squarefreeness passes to `K[X]` by
  `Squarefree.map_localization_map`, becomes separability over `K` by
  `PerfectField.separable_iff_squarefree`, and then maps along `K → L`.
* `Polynomial.Splits.natDegree_radical_eq_card_roots_toFinset`: over a field, if `q` splits then
  the degree of `radical q` is the number of distinct roots of `q`.
* `Polynomial.card_roots_toFinset_map_eq_natDegree_radical`: over such a ring `R` with perfect
  fraction field `K`, if `f` splits in a field extension `L` of `K`, then `f` has exactly
  `deg(radical f)` distinct roots in `L`. The image of `radical f` is separable and splits, so its
  roots are distinct and number its degree, and they are the distinct roots of `f`.
* `Polynomial.natDegree_radical_eq_zero_iff`: over such a ring `R`, `radical f` is constant exactly
  when `f` is, since `radical f ∣ f ∣ radical f ^ n` for `f ≠ 0`.

Over a field `k`, the prime factors in `radical f` are normalized, that is monic, so `radical f` is
monic (`Polynomial.monic_radical`), and a polynomial is its own radical exactly when it is monic
and squarefree (`Polynomial.radical_eq_self_iff`). A nonzero `f` is squarefree exactly when
`radical f` has the degree of `f` (`Polynomial.squarefree_iff_natDegree_radical_eq`). The radical of
a positive power of `X - C a` is `X - C a` (`Polynomial.radical_X_sub_C_pow`, and
`Polynomial.radical_X_pow` for `a = 0`).
-/

public section

open UniqueFactorizationMonoid

namespace Polynomial

/-- After a ring map to a domain, the radical of a polynomial over a commutative ring equipped
with normalization and unique factorization has the same finite set of roots (`roots.toFinset`) as
the polynomial itself. For `f ≠ 0` this follows from `radical f ∣ f ∣ radical f ^ n`: the two
images vanish together, and then both sets are empty, since `roots 0 = 0`. For `f = 0` both sets
are empty, as `radical 0 = 1`. -/
theorem roots_toFinset_map_radical {R S : Type*} [CommRing R] [NormalizationMonoid R]
    [UniqueFactorizationMonoid R] [CommRing S] [IsDomain S] [DecidableEq S] (f : R[X])
    (φ : R →+* S) : ((radical f).map φ).roots.toFinset = (f.map φ).roots.toFinset := by
  rcases eq_or_ne f 0 with hf | hf
  · simp [hf]
  obtain ⟨n, hn⟩ := exists_dvd_radical_self_pow hf
  have hn' : f.map φ ∣ (radical f).map φ ^ n := by
    rw [← Polynomial.map_pow]
    exact Polynomial.map_dvd φ hn
  have hr := Polynomial.map_dvd φ (radical_dvd_self (a := f))
  rcases eq_or_ne (f.map φ) 0 with hf' | hf'
  · rw [hf', zero_dvd_iff] at hn'
    rw [hf', eq_zero_of_pow_eq_zero hn']
  refine Finset.Subset.antisymm (Multiset.toFinset_subset.2 ?_) (Multiset.toFinset_subset.2 ?_)
  · exact Multiset.subset_of_le (roots.le_of_dvd hf' hr)
  · have hsub := Multiset.subset_of_le
      (roots.le_of_dvd (pow_ne_zero n (ne_zero_of_dvd_ne_zero hf' hr)) hn')
    rw [roots_pow] at hsub
    exact Multiset.Subset.trans hsub (Multiset.smul_subset_self _ n)

/-- Let `R` be a commutative ring equipped with normalization and unique factorization whose
fraction field `K` is perfect. The radical of a polynomial `f : R[X]` maps to a separable
polynomial along `R → K → L` for every commutative `K`-algebra `L`. -/
theorem separable_map_radical {R : Type*} [CommRing R] [NormalizationMonoid R]
    [UniqueFactorizationMonoid R] (f : R[X]) (K L : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] [PerfectField K] [CommSemiring L] [Algebra R L] [Algebra K L]
    [IsScalarTower R K L] : ((radical f).map (algebraMap R L)).Separable := by
  have hK : ((radical f).map (algebraMap R K)).Separable :=
    PerfectField.separable_iff_squarefree.2 <|
      squarefree_radical.map_localization_map (nonZeroDivisors R)
  have h := hK.map (f := algebraMap K L)
  rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at h

/-- Over a field, if `q` splits, the degree of the radical of `q` is the number of distinct roots
of `q`. -/
theorem Splits.natDegree_radical_eq_card_roots_toFinset {K : Type*} [Field K] [DecidableEq K]
    {q : K[X]} (hq : q.Splits) : (radical q).natDegree = q.roots.toFinset.card := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  -- the radical is squarefree, so its roots are simple
  have hnd : (radical q).roots.Nodup := Multiset.nodup_iff_count_le_one.2 fun x ↦ by
    by_contra! h
    rw [count_roots, ← Nat.succ_le_iff, le_rootMultiplicity_iff radical_ne_zero, pow_two] at h
    exact not_isUnit_X_sub_C x (squarefree_radical _ h)
  have h := roots_toFinset_map_radical q (RingHom.id K)
  rw [Polynomial.map_id, Polynomial.map_id] at h
  rw [← h, Multiset.toFinset_card_of_nodup hnd,
    ← (hq.of_dvd hq0 radical_dvd_self).natDegree_eq_card_roots]

/-- Let `R` be a commutative ring equipped with normalization and unique factorization whose
fraction field `K` is perfect. If `f : R[X]` splits in a field extension `L` of `K`, the number of
distinct roots of `f` in `L` is the degree of the radical of `f`. -/
theorem card_roots_toFinset_map_eq_natDegree_radical {R : Type*} [CommRing R]
    [NormalizationMonoid R] [UniqueFactorizationMonoid R] (f : R[X]) (K L : Type*) [Field K]
    [Algebra R K] [IsFractionRing R K] [PerfectField K] [Field L] [Algebra R L] [Algebra K L]
    [IsScalarTower R K L] [DecidableEq L] (hf : (f.map (algebraMap R L)).Splits) :
    (f.map (algebraMap R L)).roots.toFinset.card = (radical f).natDegree := by
  have hinj : Function.Injective (algebraMap R L) := by
    rw [IsScalarTower.algebraMap_eq R K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective R K)
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  have hsplit : ((radical f).map (algebraMap R L)).Splits :=
    hf.of_dvd ((Polynomial.map_ne_zero_iff hinj).2 hf0) (Polynomial.map_dvd _ radical_dvd_self)
  rw [← roots_toFinset_map_radical f (algebraMap R L),
    Multiset.toFinset_card_of_nodup (nodup_roots (separable_map_radical f K L)),
    ← hsplit.natDegree_eq_card_roots, natDegree_map_eq_of_injective hinj]

/-- Let `R` be a commutative ring equipped with normalization and unique factorization. The radical
of `f : R[X]` is constant exactly when `f` is: `radical f ∣ f ∣ radical f ^ n` for `f ≠ 0`, and
`radical 0 = 1`. -/
theorem natDegree_radical_eq_zero_iff {R : Type*} [CommRing R] [NormalizationMonoid R]
    [UniqueFactorizationMonoid R] {f : R[X]} :
    (radical f).natDegree = 0 ↔ f.natDegree = 0 := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  have : Nontrivial R[X] := nontrivial_of_ne f 0 hf
  obtain ⟨n, hn⟩ := exists_dvd_radical_self_pow hf
  refine ⟨fun h ↦ Nat.eq_zero_of_le_zero ?_, fun h ↦ Nat.eq_zero_of_le_zero ?_⟩
  · exact (natDegree_le_of_dvd hn (pow_ne_zero n radical_ne_zero)).trans
      (natDegree_pow_le.trans (by rw [h, mul_zero]))
  · exact h ▸ natDegree_le_of_dvd radical_dvd_self hf

section Field

variable {k : Type*} [Field k] [DecidableEq k]

/-- The radical of a polynomial over a field is monic: it is a product of normalized, hence monic,
prime factors. -/
@[simp]
theorem monic_radical (f : k[X]) : (radical f).Monic :=
  monic_prod_of_monic _ _ fun q hq ↦ by
    have hq' := mem_primeFactors.mp hq
    rw [id, ← normalize_normalized_factor q hq']
    exact monic_normalize (prime_of_normalized_factor q hq').ne_zero

/-- A polynomial over a field is its own radical if and only if it is monic and squarefree. -/
theorem radical_eq_self_iff {f : k[X]} : radical f = f ↔ f.Monic ∧ Squarefree f := by
  refine ⟨fun h ↦ h ▸ ⟨monic_radical f, squarefree_radical⟩, fun ⟨hm, hf⟩ ↦ ?_⟩
  exact eq_of_monic_of_associated (monic_radical f) hm (radical_associated hf.isRadical hm.ne_zero)

/-- A nonzero polynomial over a field is squarefree exactly when its radical has the same
degree. -/
theorem squarefree_iff_natDegree_radical_eq {f : k[X]} (hf : f ≠ 0) :
    Squarefree f ↔ (radical f).natDegree = f.natDegree :=
  ⟨fun h ↦ natDegree_eq_of_degree_eq (degree_eq_degree_of_associated
      (radical_associated h.isRadical hf)),
    fun h ↦ (associated_of_dvd_of_natDegree_le radical_dvd_self hf h.ge).squarefree_iff.1
      squarefree_radical⟩

/-- Over a field, the radical of `X - C a` is `X - C a`. -/
@[simp]
theorem radical_X_sub_C (a : k) : radical (X - C a) = X - C a := by
  rw [radical_of_prime (prime_X_sub_C a), (monic_X_sub_C a).normalize_eq_self]

/-- Over a field, the radical of `X` is `X`. -/
@[simp]
theorem radical_X : radical (X : k[X]) = X := by
  simpa using radical_X_sub_C (0 : k)

/-- Over a field, the radical of a positive power of `X - C a` is `X - C a`. -/
@[simp]
theorem radical_X_sub_C_pow (a : k) {n : ℕ} (hn : n ≠ 0) : radical ((X - C a) ^ n) = X - C a := by
  rw [radical_pow_of_prime (prime_X_sub_C a) hn, (monic_X_sub_C a).normalize_eq_self]

/-- Over a field, the radical of a positive power of `X` is `X`. -/
@[simp]
theorem radical_X_pow {n : ℕ} (hn : n ≠ 0) : radical (X ^ n : k[X]) = X := by
  simpa using radical_X_sub_C_pow (0 : k) hn

end Field

end Polynomial
