/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Puiseux.FiniteExtension
public import TauCeti.RingTheory.Polynomial.Factors

import TauCeti.FieldTheory.GaloisGroups.Stabilizer
import TauCeti.FieldTheory.IntermediateField.Adjoin.Basic
import TauCeti.FieldTheory.Perfect
import TauCeti.FieldTheory.Separable.SimpleRoot

/-!
# Conjugate roots of polynomials over the Laurent-series field

Let `K` be a field containing a primitive `n`-th root of unity for every `n > 0`, and let `P` be an
irreducible polynomial of degree `d` over `K⸨X⸩` with a root `η` in the Puiseux field. This file
describes all the roots of `P` in terms of `η`. The degree `d` is the least level of `η`: the
exponents of `η` have denominators dividing `n` exactly when `d ∣ n`. If
`η = ∑ aₖ t ^ (k / d)` and `ζ` is a primitive `d`-th root of unity, then the roots of `P` are the
`d` distinct series `∑ aₖ ζ ^ (j k) t ^ (k / d)`, `0 ≤ j < d`, each of multiplicity one. They are
the images of `η` under the powers of the Kummer automorphism `t ^ (1 / d) ↦ ζ t ^ (1 / d)` of
level `d`, which generates the Galois group of that level. These images are distinct because `η`
generates level `d` over `K⸨X⸩`, so that only the identity automorphism of level `d` fixes it.

A squarefree polynomial over `K⸨X⸩` that splits over the Puiseux field has one such cycle of roots
for each of its irreducible factors. For `K` algebraically closed of characteristic zero this
applies to a separable polynomial over `K⟮X⟯`, for instance the minimal polynomial over `K⟮X⟯`
of an algebraic power series: it may become reducible over `K⸨X⸩`, and its roots form pairwise
disjoint cycles whose sizes, the degrees of its factors over `K⸨X⸩`, add up to its degree.

## Main results

* `TauCeti.puiseuxField.adjoin_simple_eq_level_of_aeval_eq_zero`: a root in level `d` of an
  irreducible polynomial of degree `d` generates level `d`.
* `TauCeti.puiseuxField.mem_level_iff_natDegree_dvd`: a root of an irreducible polynomial of
  degree `d` lies in level `n` exactly when `d ∣ n`.
* `TauCeti.puiseuxField.aroots_eq_map_range_levelKummer`: the roots of an irreducible polynomial
  are the images of one of them under powers of a Kummer automorphism.
* `TauCeti.puiseuxField.rootSet_eq_range_levelKummer`: the roots of an irreducible polynomial with
  a root in level `n` are the images of that root under all Kummer automorphisms of level `n`.
* `TauCeti.puiseuxField.nodup_aroots_of_aeval_eq_zero`: if `n` is nonzero in `K`, an irreducible
  polynomial with a root in level `n` has only simple roots in the Puiseux field.
* `TauCeti.LaurentSeries.nodup_aroots_of_irreducible`: in characteristic zero, the roots of an
  irreducible polynomial over `K⸨X⸩` are simple.
* `TauCeti.puiseuxField.exists_aroots_eq_sum_map_range_levelKummer`: the roots of a squarefree
  polynomial that splits over the Puiseux field form one cycle for each irreducible factor.
* `TauCeti.puiseuxField.exists_aroots_ratFunc_eq_sum_map_range_levelKummer`: the case of a
  separable polynomial over `K⟮X⟯`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press, 1999, §6.1,
  Proposition 6.1.6 and Corollary 6.1.7.

## Provenance

The statements are adapted from `EnumerativeCombinatorics/AlgebraicSeries/Conjugates.lean`
(`isLeast_denom_of_irreducible`, `conjugates_eq_of_irreducible` and `exists_conjugates_eq_sum`) of
`AxiomMath/EnumerativeCombinatorics` (<https://github.com/AxiomMath/EnumerativeCombinatorics>,
commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, Apache 2.0, Copyright 2026 Colin Defant). The
decomposition along the irreducible factors follows the proof there; the roots of an irreducible
polynomial are obtained here from the Galois group of a level.
-/

public section

open IntermediateField Polynomial UniqueFactorizationMonoid
open scoped LaurentSeries RatFunc

namespace TauCeti

/-- In characteristic zero, the roots of an irreducible polynomial over `K⸨X⸩` in any domain over
`K⸨X⸩`, for instance in the Puiseux field, are simple. This applies whenever `K` contains a
primitive `n`-th root of unity for every `n > 0`, since then `K` has characteristic zero. -/
theorem LaurentSeries.nodup_aroots_of_irreducible {K : Type*} [Field K] [CharZero K]
    {P : K⸨X⸩[X]} (hP : Irreducible P) {L : Type*} [CommRing L] [IsDomain L] [Algebra K⸨X⸩ L] :
    (P.aroots L).Nodup :=
  have : CharZero K⸨X⸩ := HahnSeries.charZero
  hP.nodup_aroots L

namespace puiseuxField

variable {K : Type*} [Field K]

section Irreducible

variable {P : K⸨X⸩[X]}

/-- The Kummer automorphisms of level `n` permute the roots in level `n` of a polynomial over
`K⸨X⸩`. -/
private theorem aeval_levelKummer_eq_zero {n : ℕ+} {η : level K n}
    (hη : aeval (η : puiseuxField K) P = 0) (ω : rootsOfUnity n K) :
    aeval (levelKummer K n ω η : puiseuxField K) P = 0 := by
  rw [aeval_coe, ZeroMemClass.coe_eq_zero] at hη
  rw [aeval_coe, aeval_algEquiv, AlgHom.comp_apply, hη, map_zero, ZeroMemClass.coe_zero]

variable (hP : Irreducible P)
include hP

/-- A series `η` of level `d` which is a root of an irreducible polynomial of degree `d` over
`K⸨X⸩` generates the level-`d` subfield `K⸨t ^ (1 / d)⸩` over `K⸨X⸩`. -/
theorem adjoin_simple_eq_level_of_aeval_eq_zero {d : ℕ+} (hd : P.natDegree = d) {η : level K d}
    (hη : aeval (η : puiseuxField K) P = 0) : K⸨X⸩⟮(η : puiseuxField K)⟯ = level K d := by
  have : FiniteDimensional K⸨X⸩ (level K d) := (levelPowerBasis K d).finite
  refine eq_of_le_of_finrank_eq (adjoin_simple_le_iff.2 η.property) ?_
  rw [IntermediateField.finrank_adjoin_simple_eq_natDegree hP hη, hd, level_finrank]

/-- Let `ζ` be a primitive `d`-th root of unity in `K` and `η` a series of level `d` which is a
root of an irreducible polynomial of degree `d` over `K⸨X⸩`. Then the images of `η` under the
Kummer automorphisms attached to `ζ ^ j`, `0 ≤ j < d`, are pairwise distinct: `η` generates level
`d`, and only the identity among the Kummer automorphisms of level `d` fixes a generator. By
`TauCeti.puiseuxField.aroots_eq_map_range_levelKummer` these images are the roots of the
polynomial. -/
theorem injOn_levelKummer_pow {d : ℕ+} (hd : P.natDegree = d) {ζ : rootsOfUnity d K}
    (hζ : IsPrimitiveRoot (ζ : Kˣ) d) {η : level K d} (hη : aeval (η : puiseuxField K) P = 0) :
    Set.InjOn (fun j ↦ (levelKummer K d (ζ ^ j) η : puiseuxField K)) (Finset.range d) :=
  fun _ hi _ hj h ↦ (IsPrimitiveRoot.coe_submonoidClass_iff.mp hζ).pow_inj
    (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) <|
      levelKummer_apply_injective (adjoin_simple_eq_level_of_aeval_eq_zero hP hd hη)
        (Subtype.val_injective h)

/-- If `n` is nonzero in `K`, then an irreducible polynomial over `K⸨X⸩` with a root in level `n`
has only simple roots in the Puiseux field, since level `n` is separable over `K⸨X⸩`. -/
theorem nodup_aroots_of_aeval_eq_zero {n : ℕ+} [NeZero ((n : ℕ) : K)] {η : level K n}
    (hη : aeval (η : puiseuxField K) P = 0) : (P.aroots (puiseuxField K)).Nodup := by
  rw [aeval_coe, ZeroMemClass.coe_eq_zero] at hη
  exact (Algebra.IsSeparable.isSeparable K⸨X⸩ η).nodup_aroots_of_irreducible hP hη _

/-- An irreducible polynomial over `K⸨X⸩` with a root in a Galois level is separable. -/
private theorem separable_of_aeval_level_eq_zero {n : ℕ+} [HasEnoughRootsOfUnity K n]
    {η : level K n} (hη : aeval η P = 0) : P.Separable := by
  have h := Algebra.IsSeparable.isSeparable K⸨X⸩ η
  rw [IsSeparable, ← minpoly.eq_of_irreducible hP hη] at h
  exact h.of_mul_left

/-- **Conjugate roots.** Let `P` be an irreducible polynomial over `K⸨X⸩` with a root `η` in level
`n`, and let `ζ` be a primitive `n`-th root of unity of `K`. Then the roots of `P` in the Puiseux
field, with multiplicity, are the images of `η` under the Kummer automorphisms attached to `ζ ^ j`,
`0 ≤ j < P.natDegree`. By `TauCeti.puiseuxField.coeff_levelKummer` the `j`-th root is obtained from
`η` by multiplying the coefficient of `t ^ (k / n)` by `ζ ^ (j * k)`.

By `TauCeti.puiseuxField.mem_level_natDegree`, one can take `n` to be the degree of `P`. -/
theorem aroots_eq_map_range_levelKummer {n : ℕ+} {ζ : rootsOfUnity n K}
    (hζ : IsPrimitiveRoot (ζ : Kˣ) n) {η : level K n} (hη : aeval (η : puiseuxField K) P = 0) :
    P.aroots (puiseuxField K) =
      (Multiset.range P.natDegree).map fun j ↦ (levelKummer K n (ζ ^ j) η : puiseuxField K) := by
  have : HasEnoughRootsOfUnity K n := ⟨⟨_, IsPrimitiveRoot.coe_units_iff.mpr hζ⟩, inferInstance⟩
  have hη' : aeval η P = 0 := (aeval_algebraMap_eq_zero_iff (puiseuxField K) η P).mp hη
  have hroots := aroots_eq_map_range_pow_of_zpowers_eq_top hP
    (separable_of_aeval_level_eq_zero hP hη') (zpowers_levelKummer_eq_top hζ) hη'
  have hcard : (P.aroots (level K n)).card = (P.map (algebraMap K⸨X⸩ (level K n))).natDegree := by
    rw [hroots, Multiset.card_map, Multiset.card_range, natDegree_map]
  have h := roots_map_of_injective_of_card_eq_natDegree
    (algebraMap (level K n) (puiseuxField K)).injective hcard
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, ← aroots_def, ← aroots_def, hroots,
    Multiset.map_map] at h
  simpa [Function.comp_def, IntermediateField.algebraMap_apply] using h.symm

/-- **Conjugate roots, as a set.** If `K` has a primitive `n`-th root of unity and `η` is a series
of level `n` which is a root of an irreducible polynomial `P` over `K⸨X⸩`, then the roots of `P` in
the Puiseux field are the images of `η` under the Kummer automorphisms
`t ^ (1 / n) ↦ ω t ^ (1 / n)`, `ω ∈ μ_n(K)`, of level `n`. -/
theorem rootSet_eq_range_levelKummer {n : ℕ+} [HasEnoughRootsOfUnity K n] {η : level K n}
    (hη : aeval (η : puiseuxField K) P = 0) :
    P.rootSet (puiseuxField K) =
      Set.range fun ω : rootsOfUnity n K ↦ (levelKummer K n ω η : puiseuxField K) := by
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := rootsOfUnity n K)
  rw [HasEnoughRootsOfUnity.natCard_rootsOfUnity] at hζ
  refine Set.Subset.antisymm (fun y hy ↦ ?_) ?_
  · have hy' : y ∈ P.aroots (puiseuxField K) :=
      mem_aroots.2 ⟨hP.ne_zero, aeval_eq_zero_of_mem_rootSet hy⟩
    rw [aroots_eq_map_range_levelKummer hP
      (IsPrimitiveRoot.coe_submonoidClass_iff.mpr (IsPrimitiveRoot.iff_orderOf.2 hζ)) hη] at hy'
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hy'
    exact ⟨ζ ^ j, rfl⟩
  · rintro _ ⟨ω, rfl⟩
    exact mem_rootSet.2 ⟨hP.ne_zero, aeval_levelKummer_eq_zero hη ω⟩

variable [∀ n : ℕ+, HasEnoughRootsOfUnity K n] {η : puiseuxField K} (hη : aeval η P = 0)
include hη

/-- If `K` contains all roots of unity, then a root in the Puiseux field of an irreducible
polynomial `P` over `K⸨X⸩` lies in level `n` exactly when the degree of `P` divides `n`. In
particular this degree is the least level containing the root. -/
theorem mem_level_iff_natDegree_dvd {n : ℕ+} : η ∈ level K n ↔ P.natDegree ∣ n := by
  rw [mem_level_iff_finrank_adjoin_dvd, IntermediateField.finrank_adjoin_simple_eq_natDegree hP hη]

/-- If `K` contains all roots of unity, then a root in the Puiseux field of an irreducible
polynomial of degree `d` over `K⸨X⸩` lies in level `d`. -/
theorem mem_level_natDegree : η ∈ level K P.natDegree.toPNat' :=
  (mem_level_iff_natDegree_dvd hP hη).mpr (by rw [PNat.toPNat'_coe hP.natDegree_pos])

end Irreducible

/-- **Cycles of roots.** Suppose that `K` contains all roots of unity, and let `P` be a squarefree
polynomial over `K⸨X⸩` that splits over the Puiseux field. Then there is a choice of a root `η Q` of
each irreducible factor `Q` of `P`, in the level given by the degree of `Q`, with the following
property: for any primitive roots of unity `ζ Q` of order `Q.natDegree`, the roots of `P` in the
Puiseux field are the images of the `η Q` under the Kummer automorphisms attached to `ζ Q ^ j`,
`0 ≤ j < Q.natDegree`, and the roots coming from different factors are different. -/
theorem exists_aroots_eq_sum_map_range_levelKummer [∀ n : ℕ+, HasEnoughRootsOfUnity K n]
    [DecidableEq K⸨X⸩] {P : K⸨X⸩[X]} (hP : Squarefree P)
    (hs : (P.map (algebraMap K⸨X⸩ (puiseuxField K))).Splits) :
    ∃ η : (Q : K⸨X⸩[X]) → level K Q.natDegree.toPNat',
      (∀ Q ∈ primeFactors P, aeval (η Q : puiseuxField K) Q = 0) ∧
      ∀ ζ : (Q : K⸨X⸩[X]) → rootsOfUnity Q.natDegree.toPNat' K,
        (∀ Q ∈ primeFactors P, IsPrimitiveRoot (ζ Q : Kˣ) Q.natDegree) →
        (primeFactors P : Set K⸨X⸩[X]).PairwiseDisjoint (fun Q ↦
          (Multiset.range Q.natDegree).map fun j ↦
            (levelKummer K _ (ζ Q ^ j) (η Q) : puiseuxField K)) ∧
        P.aroots (puiseuxField K) = ∑ Q ∈ primeFactors P,
          (Multiset.range Q.natDegree).map fun j ↦
            (levelKummer K _ (ζ Q ^ j) (η Q) : puiseuxField K) := by
  have hfac {Q : K⸨X⸩[X]} (hQ : Q ∈ primeFactors P) : Irreducible Q ∧ Q.Monic ∧ Q ∣ P :=
    (Polynomial.mem_normalizedFactors_iff hP.ne_zero).mp (mem_primeFactors.mp hQ)
  have hroot (Q : K⸨X⸩[X]) : ∃ η : level K Q.natDegree.toPNat',
      Q ∈ primeFactors P → aeval (η : puiseuxField K) Q = 0 := by
    by_cases hQ : Q ∈ primeFactors P
    · obtain ⟨hQi, -, hQP⟩ := hfac hQ
      obtain ⟨x, hx⟩ := (hs.of_dvd (Polynomial.map_ne_zero hP.ne_zero)
        (Polynomial.map_dvd _ hQP)).exists_eval_eq_zero (by
          rw [degree_map]; exact (degree_pos_of_irreducible hQi).ne')
      rw [eval_map_algebraMap] at hx
      exact ⟨⟨x, mem_level_natDegree hQi hx⟩, fun _ ↦ hx⟩
    · exact ⟨0, fun h ↦ absurd h hQ⟩
  choose η hη using hroot
  refine ⟨η, hη, fun ζ hζ ↦ ?_⟩
  have horbit : ∀ Q ∈ primeFactors P, Q.aroots (puiseuxField K) =
      (Multiset.range Q.natDegree).map fun j ↦
        (levelKummer K _ (ζ Q ^ j) (η Q) : puiseuxField K) := fun Q hQ ↦
    aroots_eq_map_range_levelKummer (hfac hQ).1
      (by convert hζ Q hQ; exact PNat.toPNat'_coe (hfac hQ).1.natDegree_pos) (hη Q hQ)
  refine ⟨fun Q hQ Q' hQ' hne ↦ ?_, ?_⟩
  · have h := pairwiseDisjoint_aroots_primeFactors (S := puiseuxField K) P hQ hQ' hne
    rwa [Function.onFun, horbit Q hQ, horbit Q' hQ'] at h
  · rw [aroots_eq_sum_primeFactors hP, Finset.sum_congr rfl horbit]

/-- **Cycles of roots of an algebraic series.** Let `K` be algebraically closed of characteristic
zero, and let `P` be a separable polynomial over `K⟮X⟯`, for instance the minimal polynomial of a
Laurent series algebraic over `K⟮X⟯`. The degrees of the irreducible factors `Q` of `P` over `K⸨X⸩`
add up to the degree of `P`, and the roots of `P` in the Puiseux field form pairwise disjoint
cycles, one of size `Q.natDegree` for each factor `Q`: there is a choice of a root `η Q` of each `Q`
in level `Q.natDegree` such that, for any primitive roots of unity `ζ Q` of order `Q.natDegree`, the
cycle of `Q` consists of the images of `η Q` under the Kummer automorphisms attached to the powers
of `ζ Q`. -/
theorem exists_aroots_ratFunc_eq_sum_map_range_levelKummer [IsAlgClosed K] [CharZero K]
    [DecidableEq K⸨X⸩] {P : K⟮X⟯[X]} (hP : P.Separable) :
    ∑ Q ∈ primeFactors (P.map (algebraMap K⟮X⟯ K⸨X⸩)), Q.natDegree = P.natDegree ∧
    ∃ η : (Q : K⸨X⸩[X]) → level K Q.natDegree.toPNat',
      (∀ Q ∈ primeFactors (P.map (algebraMap K⟮X⟯ K⸨X⸩)), aeval (η Q : puiseuxField K) Q = 0) ∧
      ∀ ζ : (Q : K⸨X⸩[X]) → rootsOfUnity Q.natDegree.toPNat' K,
        (∀ Q ∈ primeFactors (P.map (algebraMap K⟮X⟯ K⸨X⸩)),
          IsPrimitiveRoot (ζ Q : Kˣ) Q.natDegree) →
        (primeFactors (P.map (algebraMap K⟮X⟯ K⸨X⸩)) : Set K⸨X⸩[X]).PairwiseDisjoint (fun Q ↦
          (Multiset.range Q.natDegree).map fun j ↦
            (levelKummer K _ (ζ Q ^ j) (η Q) : puiseuxField K)) ∧
        P.aroots (puiseuxField K) = ∑ Q ∈ primeFactors (P.map (algebraMap K⟮X⟯ K⸨X⸩)),
          (Multiset.range Q.natDegree).map fun j ↦
            (levelKummer K _ (ζ Q ^ j) (η Q) : puiseuxField K) := by
  have hsq : Squarefree (P.map (algebraMap K⟮X⟯ K⸨X⸩)) := hP.map.squarefree
  refine ⟨?_, ?_⟩
  · rw [← toFinset_normalizedFactors, sum_natDegree_toFinset_normalizedFactors hsq, natDegree_map]
  · rw [← aroots_map (puiseuxField K) K⸨X⸩]
    exact exists_aroots_eq_sum_map_range_levelKummer hsq (IsAlgClosed.splits _)

end puiseuxField

end TauCeti
