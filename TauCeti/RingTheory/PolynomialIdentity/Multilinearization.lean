/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.FreeAlgebra.TotalDegree
public import TauCeti.RingTheory.PolynomialIdentity.Basic
public import TauCeti.RingTheory.PolynomialIdentity.MultilinearPolynomial
import Mathlib.LinearAlgebra.Multilinear.Basic
import TauCeti.LinearAlgebra.FreeAlgebra
import TauCeti.LinearAlgebra.Multilinear.Polarization

/-!
# Multilinearization of polynomial identities

An algebra with a nonzero polynomial identity has a nonzero *multilinear* identity of the same
degree. So a lower bound on the degrees of the identities of an algebra, such as the matrix
algebras, needs to be checked only on multilinear polynomials, where the letters can be replaced by
the elements of a basis one at a time.

Let `f` be a noncommutative polynomial of total degree at most `d` in the letters `X`, and let
`w = w_0 ⋯ w_{d-1}` be a word. Replace each letter `a` of `f` by the sum of those new letters `y_j`
with `w_j = a`, restrict to `j ∉ S`, and take the alternating sum over the subsets `S` of `Fin d`.
Only the words which contain every `y_j` survive. Since `f` has degree at most `d`, these are the
words `y_{π 0} ⋯ y_{π (d-1)}` for the permutations `π`, and the coefficient of such a word is the
coefficient of `w_{π 0} ⋯ w_{π (d-1)}` in `f`
(`FreeAlgebra.sum_neg_one_pow_card_smul_lift_eq_lift_multilinearPolynomial`). No division takes
place, so this holds over every commutative ring, in particular over finite fields.

## Main statements

* `FreeAlgebra.IsPolynomialIdentity.multilinearPolynomial_repr`: if `f` is an identity of `A`, then
  so is the multilinear polynomial whose coefficient at `π` is that of `w_{π 0} ⋯ w_{π (d-1)}` in
  `f`.
* `TauCeti.exists_multilinearPolynomial_of_isPolynomialIdentity`: a nonzero identity `f` yields a
  nonzero multilinear identity of degree `f.totalDegree`.

## References

* R. Bezrukavnikov, *18.706 Noncommutative Algebra*, lecture notes, MIT OpenCourseWare, Spring
  2023, Lecture 22, Lemma 22.11(a). The proof there linearizes one letter at a time and can lower
  the degree; the inclusion-exclusion used here keeps it.
-/

public section

open Equiv TauCeti
open scoped Finset

namespace FreeAlgebra

variable {R X A : Type*} {d : ℕ}

section Ring

variable [CommSemiring R] [Ring A] [Algebra R A] [DecidableEq X]

/-- Multilinearization of a single word `v` of length `r ≤ d`: the alternating sum of its values is
the sum of the products `y_{π 0} ⋯ y_{π (d-1)}` over the permutations `π` with `w ∘ π = v`. -/
private theorem sum_neg_one_pow_card_smul_prod_ofFn {r : ℕ} (hr : r ≤ d) (v : Fin r → X)
    (w : Fin d → X) (y : Fin d → A) :
    ∑ S : Finset (Fin d), (-1 : ℤ) ^ #S •
        (List.ofFn fun t => ∑ j ∈ Sᶜ with w j = v t, y j).prod =
      ∑ π : Perm (Fin d),
        if List.ofFn v = List.ofFn (w ∘ π) then (List.ofFn fun i => y (π i)).prod else 0 := by
  have hexp (S : Finset (Fin d)) : (List.ofFn fun t => ∑ j ∈ Sᶜ with w j = v t, y j).prod =
      ∑ g ∈ Fintype.piFinset fun _ : Fin r => Sᶜ,
        if v = w ∘ g then (List.ofFn fun t => y (g t)).prod else 0 := by
    simp_rw [Finset.sum_filter, ← MultilinearMap.mkPiAlgebraFin_apply (R := ℤ)]
    rw [MultilinearMap.map_sum_finset]
    refine Finset.sum_congr rfl fun g _ => ?_
    split_ifs with h
    · simp [h]
    · obtain ⟨t, ht⟩ := Function.ne_iff.mp h
      exact MultilinearMap.map_coord_zero _ t (ite_eq_right (Ne.symm ht))
  simp_rw [hexp]
  obtain rfl | hlt := hr.eq_or_lt
  · simp_rw [sum_neg_one_pow_card_smul_sum_piFinset_compl, List.ofFn_injective.eq_iff]
  · -- A word shorter than `d` cannot contain `d` distinct letters.
    rw [sum_neg_one_pow_card_smul_sum_piFinset_compl_eq_sum_surjective,
      Finset.filter_false_of_mem fun g _ hg => ?_, Finset.sum_empty]
    · refine (Finset.sum_eq_zero fun π _ => ite_eq_right fun h => hlt.ne ?_).symm
      simpa using congrArg List.length h
    · exact hlt.not_ge (by simpa using Fintype.card_le_of_surjective g hg)

/-- **Multilinearization.** Let `f` have total degree at most `d` and let `w` be a word of length
`d`. The alternating sum over the subsets `S` of `Fin d` of the values of `f` at the family
`a ↦ ∑_{j ∉ S, w_j = a} y_j` is the value at `y` of the multilinear polynomial whose coefficient at
`π` is the coefficient of the word `w_{π 0} ⋯ w_{π (d-1)}` in `f`. -/
theorem sum_neg_one_pow_card_smul_lift_eq_lift_multilinearPolynomial (f : FreeAlgebra R X)
    (hf : f.totalDegree ≤ d) (w : Fin d → X) (y : Fin d → A) :
    ∑ S : Finset (Fin d), (-1 : ℤ) ^ #S • lift R (fun a => ∑ j ∈ Sᶜ with w j = a, y j) f =
      lift R y (multilinearPolynomial fun π : Perm (Fin d) =>
        (basisFreeMonoid R X).repr f (FreeMonoid.ofList (List.ofFn (w ∘ π)))) := by
  set b := basisFreeMonoid R X
  have hword (v : FreeMonoid X) (hv : v ∈ (b.repr f).support) :
      ∑ S : Finset (Fin d), (-1 : ℤ) ^ #S • lift R (fun a => ∑ j ∈ Sᶜ with w j = a, y j) (b v) =
        ∑ π : Perm (Fin d), if v.toList = List.ofFn (w ∘ π) then
          (List.ofFn fun i => y (π i)).prod else 0 := by
    have h := sum_neg_one_pow_card_smul_prod_ofFn
      ((le_totalDegree (Finsupp.mem_support_iff.mp hv)).trans hf) v.toList.get w y
    have hmap (S : Finset (Fin d)) :=
      List.ofFn_getElem_eq_map v.toList fun a => ∑ j ∈ Sᶜ with w j = a, y j
    simp only [List.ofFn_get, List.get_eq_getElem, hmap] at h
    simpa only [b, basisFreeMonoid_apply, map_list_prod, List.map_map, Function.comp_def,
      lift_ι_apply] using h
  conv_lhs => rw [← b.linearCombination_repr f, Finsupp.linearCombination_apply, Finsupp.sum]
  simp_rw [map_sum, map_smul, Finset.smul_sum, smul_comm _ (b.repr f _)]
  rw [Finset.sum_comm]
  simp_rw [← Finset.smul_sum]
  rw [Finset.sum_congr rfl fun v hv => by rw [hword v hv], lift_multilinearPolynomial]
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Finset.sum_eq_single (FreeMonoid.ofList (List.ofFn (w ∘ π)))]
  · simp
  · exact fun v _ hv => by rw [ite_eq_right fun h => hv (FreeMonoid.ext h), smul_zero]
  · exact fun hv => by rw [Finsupp.notMem_support_iff.mp hv, zero_smul]

end Ring

variable [CommRing R] [Ring A] [Algebra R A]

/-- If `f` is a polynomial identity of `A` of total degree at most `d`, then for every word `w` of
length `d` the multilinear polynomial whose coefficient at `π` is the coefficient of
`w_{π 0} ⋯ w_{π (d-1)}` in `f` is a polynomial identity of `A`. -/
theorem IsPolynomialIdentity.multilinearPolynomial_repr {f : FreeAlgebra R X}
    (h : f.IsPolynomialIdentity A) (hf : f.totalDegree ≤ d) (w : Fin d → X) :
    (multilinearPolynomial fun π : Perm (Fin d) =>
      (basisFreeMonoid R X).repr f
        (FreeMonoid.ofList (List.ofFn (w ∘ π)))).IsPolynomialIdentity A := by
  classical
  refine isPolynomialIdentity_iff.mpr fun y => ?_
  simp [← sum_neg_one_pow_card_smul_lift_eq_lift_multilinearPolynomial f hf, h.lift_eq_zero]

end FreeAlgebra

namespace TauCeti

open FreeAlgebra

variable {R X A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- **Multilinearization of polynomial identities.** If a nonzero noncommutative polynomial `f` is a
polynomial identity of `A`, then some nonzero multilinear polynomial of the same degree is a
polynomial identity of `A`. -/
theorem exists_multilinearPolynomial_of_isPolynomialIdentity {f : FreeAlgebra R X} (hf0 : f ≠ 0)
    (hf : f.IsPolynomialIdentity A) :
    ∃ α : Perm (Fin f.totalDegree) → R, α ≠ 0 ∧
      (multilinearPolynomial α).IsPolynomialIdentity A := by
  obtain ⟨w, hw, hlen⟩ := exists_length_eq_totalDegree hf0
  refine ⟨_, fun h => hw ?_,
    hf.multilinearPolynomial_repr le_rfl fun i => w.toList.get (i.cast hlen.symm)⟩
  -- The coefficient at the identity permutation is that of the chosen word of maximal length.
  have hword : List.ofFn ((fun i : Fin f.totalDegree => w.toList.get (i.cast hlen.symm)) ∘
      (1 : Perm (Fin f.totalDegree))) = w.toList :=
    (List.ofFn_congr hlen w.toList.get).symm.trans (List.ofFn_get w.toList)
  simpa only [hword, FreeMonoid.ofList_toList, Pi.zero_apply] using congrFun h 1

end TauCeti
