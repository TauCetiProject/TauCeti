/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Defs
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Valuation.Algebraic
import TauCeti.RingTheory.Valuation.LinearIndependent
import TauCeti.RingTheory.Valuation.ValuationRing.Polynomial
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Extensions of a valuation subring to an algebraic extension

Let `L / K` be an algebraic field extension and `O` a valuation subring of `K`. The valuation
subrings `A` of `L` lying over `O`, in the sense that `A ∩ K = O`, are pairwise incomparable, and
any finitely many of them can be told apart by elements of `L` that lie in all of them: for each
`A` there is an element that is a unit of `A` and a nonunit of every other one.

Every element algebraic over `K` is a root of a polynomial over `O` with a coefficient equal to
`1`: clear the denominators of a relation over `K`, then divide by a coefficient that divides all
the others (`ValuationRing.exists_coeff_eq_one_and_eq_C_mul`).

The engine is a single polynomial manipulation. Let `x ∈ A ∖ B` and put `t = x⁻¹`, a nonunit of
`B`. Scale a nonzero polynomial relation `∑ aᵢ tⁱ = 0` over `K` so that every `aᵢ` lies in `O`
and some `aᵢ` is a unit of `O`, and let `j` be the least such index. Then
`u = ∑_{i ≥ j} aᵢ t^{i - j}` is congruent to the unit `aⱼ` modulo the nonunits of `B`, while
`u = -∑_{i < j} aᵢ x^{j - i}` is a nonunit of `A`. Every valuation subring of `L` containing `O`
contains `x` or `t`, so it contains `u` by one of the two expressions; that is, `u` is integral
over `O`.

Separating elements turn into a bound on the number of such extensions through the linear
independence criterion `Valuation.linearIndependent_of_map_lt`, so for `L / K` finite there are at
most `[L : K]` extensions of `O` to `L`. Together these bound the number of points of a valuation
spectrum lying over a given point along a finite ring map by the dimension of the fibre. Along a
purely inseparable extension there is at most one extension, since some `p`-power of each element
of `L` lies in `K`.

## Main results

* `ValuationSubring.exists_coeff_eq_one_and_aeval_eq_zero`: an algebraic element is a root of a
  polynomial over `O` with a coefficient equal to `1`.
* `ValuationSubring.comap_injective_of_isPurelyInseparable`: along a purely inseparable extension
  a valuation subring is determined by its restriction.
* `ValuationSubring.eq_of_le_of_comap_eq`: two comparable valuation subrings of an algebraic
  extension with the same restriction to the base are equal.
* `ValuationSubring.exists_mem_nonunits_valuation_eq_one`: two distinct valuation subrings with
  the same restriction `O` are separated by an element lying in every valuation subring over `O`.
* `ValuationSubring.exists_valuation_eq_one_and_lt_one`: finitely many distinct valuation subrings
  over `O` admit a family of elements, each a unit for its own subring and a nonunit for the others.
* `Valuation.exists_map_eq_one_and_forall_map_lt_one`: the same for valuations: among finitely many
  valuations with equivalent restrictions to `K`, one that is not equivalent to any other is
  separated from them by an element.
* `ValuationSubring.finite_setOf_comap_eq`, `ValuationSubring.ncard_setOf_comap_eq_le_finrank`:
  for `L / K` finite, `O` has finitely many, indeed at most `[L : K]`, extensions to `L`.
* `ValuationSubring.mulArchimedean_valueGroup_of_isAlgebraic`: the value group is archimedean if
  that of the restriction to `K` is.
* `Valuation.comap_algEquiv_eq_of_isEquiv`: an automorphism of an algebraic extension that preserves
  a valuation up to equivalence preserves it.

## References

* A. J. Engler and A. Prestel, *Valued Fields*, Springer Monographs in Mathematics, 2005, §3.2,
  for the extensions of a valuation to an algebraic extension, their incomparability and the
  bound on their number by the degree.
-/

public section

open Polynomial

namespace ValuationSubring

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- **A normalized algebraic relation.** An element `x` algebraic over `K` is a root of a
polynomial with coefficients in a valuation subring `O` of `K` one of whose coefficients is
`1`. -/
theorem exists_coeff_eq_one_and_aeval_eq_zero (O : ValuationSubring K) {E : Type*} [Ring E]
    [Algebra K E] {x : E} (hx : IsAlgebraic K x) :
    ∃ p : O[X], (∃ i, p.coeff i = 1) ∧ aeval x p = 0 := by
  obtain ⟨q, hq0, hqx⟩ := hx
  -- clear the denominators of `q`, then divide by a coefficient that divides all the others
  obtain ⟨b, -, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors O) q
  obtain ⟨c, hc, p, hp, hcp⟩ := ValuationRing.exists_coeff_eq_one_and_eq_C_mul
    ((IsFractionRing.integerNormalization_eq_zero_iff (A := O)).not.mpr hq0)
  refine ⟨p, hp, ?_⟩
  have h : (c : K) • aeval x p = 0 := by
    simpa [hcp, hqx, Algebra.smul_def, IsScalarTower.algebraMap_apply O K E] using
      congrArg (aeval x) hb
  exact (smul_eq_zero.mp h).resolve_left (by simpa using hc)

/-- **Normalizing a polynomial relation.** An element `t` algebraic over `K` satisfies a relation
`∑_{i ≤ n} aᵢ tⁱ = 0` whose coefficients all lie in `O`, with some `aᵢ`, `i ≤ n`, a unit of `O`:
the relation `exists_coeff_eq_one_and_aeval_eq_zero`, written as a sum. -/
private theorem exists_sum_eq_zero_of_isAlgebraic (O : ValuationSubring K) {t : L}
    (ht : IsAlgebraic K t) :
    ∃ (n : ℕ) (a : ℕ → K), (∀ i, a i ∈ O) ∧ (∃ i ≤ n, O.valuation (a i) = 1) ∧
      ∑ i ∈ Finset.range (n + 1), algebraMap K L (a i) * t ^ i = 0 := by
  obtain ⟨p, ⟨k, hk⟩, hp⟩ := O.exists_coeff_eq_one_and_aeval_eq_zero ht
  refine ⟨p.natDegree, fun i ↦ p.coeff i, fun i ↦ (p.coeff i).property,
    ⟨k, le_natDegree_of_ne_zero (by simp [hk]), by simp [hk]⟩, ?_⟩
  rw [aeval_eq_sum_range] at hp
  simpa [Algebra.smul_def, IsScalarTower.algebraMap_apply O K L] using hp

/-- **Two expressions for the tail of a relation.** If `t * x = 1` and `∑_{i ≤ n} cᵢ tⁱ = 0`, then
for `j ≤ n` the tail `∑_{j ≤ i ≤ n} cᵢ t^{i - j}` equals `-∑_{i < j} cᵢ x^{j - i}`. -/
private theorem sum_Ico_mul_pow_eq_neg_sum_range {t x : L} (htx : t * x = 1) {c : ℕ → L}
    {n j : ℕ} (hjn : j ≤ n) (hrel : ∑ i ∈ Finset.range (n + 1), c i * t ^ i = 0) :
    ∑ i ∈ Finset.Ico j (n + 1), c i * t ^ (i - j) =
      -∑ i ∈ Finset.range j, c i * x ^ (j - i) := by
  have ht0 : t ≠ 0 := left_ne_zero_of_mul_eq_one htx
  refine eq_neg_of_add_eq_zero_left (mul_left_cancel₀ (pow_ne_zero j ht0) ?_)
  rw [mul_zero, ← hrel, ← Finset.sum_range_add_sum_Ico _ (hjn.trans n.le_succ), mul_add,
    add_comm, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hij := (Finset.mem_range.mp hi).le
    have htj : t ^ j = t ^ i * t ^ (j - i) := by rw [← pow_add, Nat.add_sub_cancel' hij]
    rw [mul_left_comm, htj, mul_assoc, ← mul_pow, htx, one_pow, mul_one]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' (Finset.mem_Ico.mp hi).1]

/-- **The separating element.** If `A` and `B` are valuation subrings of `L` with
`A ∩ K ⊆ O ⊆ B ∩ K`, an algebraic element `x ∈ A ∖ B` produces a nonunit `u` of `A` that is a
unit of `B` and lies in every valuation subring of `L` whose restriction to `K` contains `O`. -/
private theorem exists_of_mem_of_notMem {O : ValuationSubring K} {A B : ValuationSubring L}
    (hA : A.comap (algebraMap K L) ≤ O) (hB : O ≤ B.comap (algebraMap K L)) {x : L}
    (hx : IsAlgebraic K x) (hxA : x ∈ A) (hxB : x ∉ B) :
    ∃ u : L, u ∈ A.nonunits ∧ B.valuation u = 1 ∧
      ∀ W : ValuationSubring L, O ≤ W.comap (algebraMap K L) → u ∈ W := by
  classical
  have hx0 : x ≠ 0 := by rintro rfl; exact hxB B.zero_mem
  set t := x⁻¹ with ht_def
  have htx : t * x = 1 := inv_mul_cancel₀ hx0
  -- `t` is a nonunit of `B`, and nonunits of `O` are nonunits of `A`
  have htB : B.valuation t < 1 := by
    rw [← mem_nonunits_iff, mem_nonunits_iff_or, ht_def, inv_inv]
    exact Or.inr hxB
  have hnon {a : K} (ha : O.valuation a < 1) : A.valuation (algebraMap K L a) < 1 := by
    rw [← mem_nonunits_iff, ← mem_nonunits_comap]
    exact nonunits_le_nonunits.mpr hA ((O.mem_nonunits_iff).mpr ha)
  -- a relation `∑ aᵢ tⁱ = 0` with all `aᵢ ∈ O` and some `aᵢ` a unit of `O`
  obtain ⟨n, a, haO', ⟨k, hkn, hak⟩, hrel⟩ := exists_sum_eq_zero_of_isAlgebraic O hx.inv
  have haO (i : ℕ) : O.valuation (a i) ≤ 1 := (O.valuation_le_one_iff _).mpr (haO' i)
  -- `j` is the least index with `aⱼ` a unit of `O`
  have hex : ∃ i, O.valuation (a i) = 1 := ⟨k, hak⟩
  set j := Nat.find hex
  have hj : O.valuation (a j) = 1 := Nat.find_spec hex
  have hjn : j ≤ n := (Nat.find_min' hex hak).trans hkn
  have hlt {i : ℕ} (hi : i < j) : O.valuation (a i) < 1 :=
    lt_of_le_of_ne (haO i) (Nat.find_min hex hi)
  set u := ∑ i ∈ Finset.Ico j (n + 1), algebraMap K L (a i) * t ^ (i - j) with hu_def
  -- the two expressions for `u`
  have hus : u = -∑ i ∈ Finset.range j, algebraMap K L (a i) * x ^ (j - i) :=
    sum_Ico_mul_pow_eq_neg_sum_range htx hjn hrel
  refine ⟨u, ?_, ?_, fun W hW ↦ ?_⟩
  · -- the second expression for `u` is a nonunit of `A`
    rw [mem_nonunits_iff, hus, Valuation.map_neg]
    refine Valuation.map_sum_lt _ one_ne_zero fun i hi ↦ ?_
    rw [map_mul, map_pow]
    exact mul_lt_one_of_lt_of_le (hnon (hlt (Finset.mem_range.mp hi)))
      (pow_le_one ((A.valuation_le_one_iff x).mpr hxA) _)
  · -- `u ≡ aⱼ` modulo the nonunits of `B`
    have htail : B.valuation (∑ i ∈ Finset.Ico (j + 1) (n + 1),
        algebraMap K L (a i) * t ^ (i - j)) < B.valuation (algebraMap K L (a j)) := by
      rw [valuation_map_eq_one hB hj]
      refine Valuation.map_sum_lt _ one_ne_zero fun i hi ↦ ?_
      have hi' := (Finset.mem_Ico.mp hi).1
      rw [map_mul, map_pow, mul_comm]
      exact mul_lt_one_of_lt_of_le (pow_lt_one₀ zero_le htB (by omega))
        ((B.valuation_le_one_iff _).mpr (hB (haO' i)))
    rw [hu_def, Finset.sum_eq_sum_Ico_succ_bot (Nat.lt_succ_of_le hjn), Nat.sub_self, pow_zero,
      mul_one, B.valuation.map_add_eq_of_lt_left htail, valuation_map_eq_one hB hj]
  · -- every valuation subring over `O` contains `x` or `t`, hence `u`
    rcases W.mem_or_inv_mem x with hxW | htW
    · rw [hus]
      exact W.neg_mem _ (W.sum_mem fun i _ ↦ W.mul_mem _ _ (hW (haO' i)) (W.pow_mem hxW _))
    · exact W.sum_mem fun i _ ↦ W.mul_mem _ _ (hW (haO' i)) (W.pow_mem htW _)

/-- **A valuation subring extends at most once along a purely inseparable extension**: valuation
subrings of `L` are determined by their restrictions to `K`, since some `p`-power of each element
of `L` lies in `K`. -/
theorem comap_injective_of_isPurelyInseparable [IsPurelyInseparable K L] :
    Function.Injective fun A : ValuationSubring L ↦ A.comap (algebraMap K L) := by
  intro A B h
  dsimp only at h
  ext x
  obtain ⟨n, a, ha⟩ := IsPurelyInseparable.pow_mem K (ringExpChar K) x
  have hq : ringExpChar K ^ n ≠ 0 := pow_ne_zero _ (expChar_ne_zero K _)
  have key (C : ValuationSubring L) : x ∈ C ↔ a ∈ C.comap (algebraMap K L) := by
    rw [mem_comap, ha, ← valuation_le_one_iff, ← valuation_le_one_iff, map_pow,
      pow_le_one_iff_of_nonneg zero_le hq]
  rw [key, key, h]

section Algebraic

variable [Algebra.IsAlgebraic K L]

/-- **Extensions of a valuation subring to an algebraic extension are incomparable.** If `A ≤ B`
are valuation subrings of `L` with the same restriction to `K`, then `A = B`. -/
theorem eq_of_le_of_comap_eq {A B : ValuationSubring L} (hAB : A ≤ B)
    (h : A.comap (algebraMap K L) = B.comap (algebraMap K L)) : A = B := by
  by_contra hne
  obtain ⟨x, hxB, hxA⟩ := exists_mem_notMem_of_lt (lt_of_le_of_ne hAB hne)
  obtain ⟨u, hu, hu1, -⟩ := exists_of_mem_of_notMem (O := B.comap (algebraMap K L)) le_rfl
    h.ge (Algebra.IsAlgebraic.isAlgebraic x) hxB hxA
  exact ((A.mem_nonunits_iff).mp (nonunits_le_nonunits.mpr hAB hu)).ne hu1

/-- **Separating two extensions of a valuation subring.** Let `A ≠ B` be valuation subrings of an
algebraic extension `L` of `K` with the same restriction `O` to `K`. Some `u ∈ L` is a nonunit
of `A` and a unit of `B`, and lies in every valuation subring of `L` whose restriction to `K`
contains `O` (equivalently, `u` is integral over `O`). -/
theorem exists_mem_nonunits_valuation_eq_one {A B : ValuationSubring L} (hAB : A ≠ B)
    (h : A.comap (algebraMap K L) = B.comap (algebraMap K L)) :
    ∃ u : L, u ∈ A.nonunits ∧ B.valuation u = 1 ∧
      ∀ W : ValuationSubring L, A.comap (algebraMap K L) ≤ W.comap (algebraMap K L) → u ∈ W := by
  obtain ⟨x, hxA, hxB⟩ :=
    not_le_iff_exists_mem_notMem.mp fun hle ↦ hAB (eq_of_le_of_comap_eq hle h)
  exact exists_of_mem_of_notMem le_rfl h.le (Algebra.IsAlgebraic.isAlgebraic x) hxA hxB

/-- **Separating finitely many extensions of a valuation subring.** For a finite set `S` of
valuation subrings of an algebraic extension `L` of `K`, all restricting to `O`, there is a family
`e` of elements of `L` such that `e A` is a unit of `A` and a nonunit of every other member of
`S`. -/
theorem exists_valuation_eq_one_and_lt_one (O : ValuationSubring K)
    (S : Finset (ValuationSubring L)) (hS : ∀ A ∈ S, A.comap (algebraMap K L) = O) :
    ∃ e : ValuationSubring L → L,
      ∀ A ∈ S, A.valuation (e A) = 1 ∧ ∀ B ∈ S, B ≠ A → B.valuation (e A) < 1 := by
  classical
  have hsep : ∀ A B : ValuationSubring L, ∃ u : L, A ∈ S → B ∈ S → B ≠ A →
      u ∈ B.nonunits ∧ A.valuation u = 1 ∧
        ∀ W : ValuationSubring L, O ≤ W.comap (algebraMap K L) → u ∈ W := by
    intro A B
    by_cases hAB : A ∈ S ∧ B ∈ S ∧ B ≠ A
    · obtain ⟨hA, hB, hne⟩ := hAB
      obtain ⟨u, hu⟩ := exists_mem_nonunits_valuation_eq_one hne ((hS B hB).trans (hS A hA).symm)
      exact ⟨u, fun _ _ _ ↦ by simpa only [hS B hB] using hu⟩
    · exact ⟨0, fun hA hB hne ↦ (hAB ⟨hA, hB, hne⟩).elim⟩
  choose u hu using hsep
  refine ⟨fun A ↦ ∏ B ∈ S.erase A, u A B, fun A hA ↦ ⟨?_, fun B hB hBA ↦ ?_⟩⟩
  · dsimp only
    rw [map_prod]
    exact Finset.prod_eq_one fun B hB ↦
      (hu A B hA (Finset.mem_of_mem_erase hB) (Finset.ne_of_mem_erase hB)).2.1
  · dsimp only
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hBA, hB⟩), map_mul]
    refine mul_lt_one_of_lt_of_le ((B.mem_nonunits_iff).mp (hu A B hA hB hBA).1) ?_
    rw [map_prod]
    refine Finset.prod_le_one fun C hC ↦ (B.valuation_le_one_iff _).mpr ?_
    have hC' := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hC)
    exact (hu A C hA hC' (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hC))).2.2 B (hS B hB).ge

end Algebraic

/-! ### Finitely many extensions to a finite extension -/

section Finite

variable {O : ValuationSubring K} [FiniteDimensional K L]

/-- Distinct extensions of `O` to `L` number at most `[L : K]`. -/
private theorem card_le_finrank_of_forall_comap_eq {S : Finset (ValuationSubring L)}
    (hS : ∀ W ∈ S, W.comap (algebraMap K L) = O) : S.card ≤ Module.finrank K L := by
  obtain ⟨e, he⟩ := exists_valuation_eq_one_and_lt_one O S hS
  have hli : LinearIndependent K fun W : S ↦ e W := by
    refine Valuation.linearIndependent_of_map_lt (O := O) (fun W : S ↦ W.val.valuation)
      (fun W a ha ↦ ?_) (fun W ↦ ?_) fun W W' hne ↦ ?_
    · rw [valuation_le_one_iff, ← mem_comap, hS W W.property]
      exact ha
    · rw [(he W W.property).1]
      exact one_ne_zero
    · rw [(he W W.property).1]
      exact (he W' W'.property).2 W W.property fun h ↦ hne (Subtype.ext h).symm
  simpa using hli.fintype_card_le_finrank

variable (O)

/-- **A valuation subring has finitely many extensions to a finite extension.** -/
theorem finite_setOf_comap_eq :
    {W : ValuationSubring L | W.comap (algebraMap K L) = O}.Finite := by
  by_contra hinf
  obtain ⟨S, hS, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (Module.finrank K L + 1)
  have := card_le_finrank_of_forall_comap_eq fun W hW ↦ hS hW
  omega

/-- **A valuation subring has at most `[L : K]` extensions to a finite extension `L`.** -/
theorem ncard_setOf_comap_eq_le_finrank :
    {W : ValuationSubring L | W.comap (algebraMap K L) = O}.ncard ≤ Module.finrank K L := by
  rw [Set.ncard_eq_toFinset_card _ (finite_setOf_comap_eq O)]
  exact card_le_finrank_of_forall_comap_eq fun W hW ↦ by simpa using hW

end Finite

/-- **Archimedean value groups pass to algebraic extensions.** Let `L / K` be algebraic. If the
value group of the restriction to `K` of a valuation subring of `L` is archimedean, so is its own
value group. -/
theorem mulArchimedean_valueGroup_of_isAlgebraic [Algebra.IsAlgebraic K L] (A : ValuationSubring L)
    [MulArchimedean (A.comap (algebraMap K L)).ValueGroup] : MulArchimedean A.ValueGroup := by
  -- Some positive power of each value is the value of an element of `K`.
  have key (x : A.ValueGroup) : ∃ n ≠ 0, ∃ r : K, x ^ n = A.valuation (algebraMap K L r) := by
    obtain ⟨x, rfl⟩ := A.valuation_surjective x
    obtain ⟨n, r, hn, -, hr⟩ := A.valuation.exists_map_pow_eq_map_algebraMap_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic (R := K) x)
    exact ⟨n, hn.ne', r, hr⟩
  refine ⟨fun x y hy ↦ ?_⟩
  obtain ⟨m, hm, r, hr⟩ := key x
  obtain ⟨n, hn, s, hs⟩ := key y
  have hs1 : 1 < (A.comap (algebraMap K L)).valuation s := by
    rw [← map_one (valuation _), ← not_le, ← valuation_algebraMap_le_iff rfl, not_le, ← hs,
      map_one, map_one]
    exact one_lt_pow₀ hy hn
  obtain ⟨N, hN⟩ := MulArchimedean.arch ((A.comap (algebraMap K L)).valuation r) hs1
  refine ⟨n * N, ?_⟩
  rcases le_total x 1 with hx | hx
  · exact hx.trans (one_le_pow₀ hy.le)
  · rw [← map_pow, ← valuation_algebraMap_le_iff rfl, ← hr, map_pow, map_pow, ← hs, ← pow_mul] at hN
    exact (le_self_pow₀ hx hm).trans hN

end ValuationSubring

namespace Valuation

/-- If an automorphism `σ` of an algebraic extension `L / K` preserves a valuation `w` of `L` up to
equivalence, then `w ∘ σ = w`. -/
theorem comap_algEquiv_eq_of_isEquiv {K L Δ : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] [LinearOrderedCommGroupWithZero Δ] {w : Valuation L Δ}
    {σ : L ≃ₐ[K] L} (hσ : (w.comap (σ : L →+* L)).IsEquiv w) : w.comap (σ : L →+* L) = w := by
  -- Some positive power of `w x` is the value of an element of `K`, which `σ` fixes.
  ext x
  obtain ⟨n, r, hn, -, hr⟩ := w.exists_map_pow_eq_map_algebraMap_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic (R := K) x)
  have hx : w (σ (x ^ n)) = w (σ (algebraMap K L r)) := hσ.eq_iff.2 (by rw [map_pow, hr])
  rw [σ.commutes, ← hr, map_pow, map_pow] at hx
  exact (pow_left_inj₀ zero_le zero_le hn.ne').1 hx

/-- **Separating a valuation from finitely many others.** Let `L / K` be algebraic and let `u j` be
finitely many valuations on `L` whose restrictions to `K` are equivalent. If `u i` is not equivalent
to any other of them, then some element of `L` has value `1` for `u i` and value less than `1` for
the others. -/
theorem exists_map_eq_one_and_forall_map_lt_one {K L ι : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] [Finite ι] {Γ : ι → Type*}
    [∀ j, LinearOrderedCommGroupWithZero (Γ j)] {u : ∀ j, Valuation L (Γ j)} {i : ι}
    (hu : ∀ j, ((u j).comap (algebraMap K L)).IsEquiv ((u i).comap (algebraMap K L)))
    (hne : ∀ j ≠ i, ¬ (u j).IsEquiv (u i)) :
    ∃ t : L, u i t = 1 ∧ ∀ j ≠ i, u j t < 1 := by
  classical
  let _ := Fintype.ofFinite ι
  let W (j : ι) : ValuationSubring L := (u j).valuationSubring
  obtain ⟨t, ht⟩ := ValuationSubring.exists_valuation_eq_one_and_lt_one
    ((W i).comap (algebraMap K L)) (Finset.univ.image W) fun A hA ↦ by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hA
      simpa only [W, valuationSubring_comap] using (isEquiv_iff_valuationSubring _ _).1 (hu j)
  obtain ⟨h1, h2⟩ := ht (W i) (Finset.mem_image_of_mem W (Finset.mem_univ i))
  refine ⟨t (W i), (u i).isEquiv_valuation_valuationSubring.eq_one_iff_eq_one.2 h1,
    fun j hj ↦ (u j).isEquiv_valuation_valuationSubring.lt_one_iff_lt_one.2
      (h2 (W j) (Finset.mem_image_of_mem W (Finset.mem_univ j)) fun h ↦ hne j hj ?_)⟩
  exact (isEquiv_iff_valuationSubring _ _).2 h

end Valuation
