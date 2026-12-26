/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PolynomialIdentity.Basic
public import TauCeti.RingTheory.PolynomialIdentity.MultilinearPolynomial
import TauCeti.Combinatorics.Enumerative.InclusionExclusion

/-!
# Multilinearization of polynomial identities

A nonzero polynomial identity of an algebra yields a nonzero multilinear identity of the same
degree. To bound the degrees of the identities of an algebra from below it is therefore enough to
consider multilinear ones, which can be tested on a basis.

Let `f` be a noncommutative polynomial of degree at most `d` in the letters `X`, and let
`w = w_0 ... w_{d-1}` be a word. Substitute for each letter `a` the sum of the new letters `x_j`
with `w_j = a`, and take the alternating sum over the subsets `S` of the new letters, those in `S`
being replaced by `0`. Only the words containing every new letter survive, and as `f` has degree at
most `d` these are the words `x_{σ 0} ... x_{σ (d-1)}` of the permutations `σ`. The result is the
multilinear polynomial in which `σ` has the coefficient of the word `w_{σ 0} ... w_{σ (d-1)}` in
`f`. When `w` is a word of `f` of maximal length, the identity permutation has nonzero coefficient.

No integer is inverted, so this works over every commutative ring, finite fields included. For
instance the identity `x² - x` of the field with two elements yields `x₀ x₁ + x₁ x₀`.

## Main statements

* `TauCeti.lift_multilinearPolynomial_basisFreeMonoid_repr`: the evaluation of this multilinear
  polynomial as an alternating sum of evaluations of `f`.
* `FreeAlgebra.IsPolynomialIdentity.multilinearPolynomial`: if `f` is a polynomial identity of an
  algebra, then so is this multilinear polynomial.
* `TauCeti.exists_multilinearPolynomial_of_isPolynomialIdentity`: a nonzero polynomial identity
  yields a nonzero multilinear identity of the same degree.

## References

* R. Bezrukavnikov, *18.706 Noncommutative Algebra*, lecture notes, MIT OpenCourseWare, Spring
  2023, Lecture 22, Lemma 22.11(a), where the letters are linearized one after another.
-/

public section

open Equiv FreeAlgebra
open scoped Finset

namespace TauCeti

variable {R X : Type*} [CommRing R] {d : ℕ}

section Lift

variable {A : Type*} [Semiring A] [Algebra R A] [DecidableEq X]

/-- The case of a single word `v` of length `r ≤ d` in
`TauCeti.lift_multilinearPolynomial_basisFreeMonoid_repr`. -/
private theorem sum_neg_one_pow_card_smul_prod_ofFn_sum (w : Fin d → X) (y : Fin d → A) {r : ℕ}
    (hr : r ≤ d) (v : Fin r → X) :
    ∑ S : Finset (Fin d), (-1 : R) ^ #S •
        (List.ofFn fun i => ∑ j ∈ Sᶜ with w j = v i, y j).prod =
      ∑ σ : Perm (Fin d), if List.ofFn (w ∘ σ) = List.ofFn v then
        (List.ofFn (y ∘ σ)).prod else 0 := by
  -- Expand each product over the maps `u` from the positions of `v` to the letters outside `S`.
  have expand (S : Finset (Fin d)) : (List.ofFn fun i => ∑ j ∈ Sᶜ with w j = v i, y j).prod =
      ∑ u ∈ Fintype.piFinset fun _ : Fin r => Sᶜ,
        if w ∘ u = v then (List.ofFn (y ∘ u)).prod else 0 := by
    rw [← Finset.sum_filter, ← MultilinearMap.mkPiAlgebraFin_apply (R := R),
      MultilinearMap.map_sum_finset]
    refine Finset.sum_congr ?_ fun u _ => MultilinearMap.mkPiAlgebraFin_apply _
    ext u
    simp [Fintype.mem_piFinset, funext_iff, forall_and]
  simp_rw [expand]
  obtain rfl | hlt := hr.eq_or_lt
  · simp_rw [sum_neg_one_pow_card_smul_sum_piFinset_compl, List.ofFn_inj]
  · -- No map from fewer than `d` positions is onto, and no word `w ∘ σ` is as short as `v`.
    rw [sum_neg_one_pow_card_smul_sum_piFinset_compl_eq_sum_surjective, Finset.sum_eq_zero,
      Finset.sum_eq_zero]
    · refine fun σ _ => ite_eq_right fun h => hlt.ne' ?_
      simpa using congrArg List.length h
    · refine fun u hu => absurd (Fintype.card_le_of_surjective u (Finset.mem_filter.1 hu).2) ?_
      simpa using hlt

/-- **Polarization of a noncommutative polynomial.** Let `f` have total degree at most `d` and let
`w` be a word of length `d`. The multilinear polynomial in which each permutation `σ` has the
coefficient of the word `w_{σ 0} ... w_{σ (d-1)}` in `f` takes at `y` the value
`∑_S (-1)^{#S} f(y_S)`, where `y_S` sends a letter `a` to the sum of the `y j` with `w j = a` and
`j ∉ S`. -/
theorem lift_multilinearPolynomial_basisFreeMonoid_repr {f : FreeAlgebra R X}
    (hf : f.totalDegree ≤ d) (w : Fin d → X) (y : Fin d → A) :
    lift R y (multilinearPolynomial fun σ =>
        (basisFreeMonoid R X).repr f (FreeMonoid.ofList (List.ofFn (w ∘ σ)))) =
      ∑ S : Finset (Fin d), (-1 : R) ^ #S • lift R (fun a => ∑ j ∈ Sᶜ with w j = a, y j) f := by
  -- Both sides are linear in `f`, which is a combination of words of length at most `d`.
  have hspan : f ∈ Submodule.span R
      (basisFreeMonoid R X '' {v : FreeMonoid X | v.toList.length ≤ d}) :=
    (Module.Basis.mem_span_image _).2 fun v hv =>
      (le_totalDegree (Finsupp.mem_support_iff.1 hv)).trans hf
  clear hf
  induction hspan using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨v, hv, rfl⟩ := hf
    have key := sum_neg_one_pow_card_smul_prod_ofFn_sum (R := R) w y hv v.toList.get
    have hword (g : X → A) : (List.ofFn fun i => g (v.toList.get i)).prod =
        lift R g (basisFreeMonoid R X v) := by
      rw [← Function.comp_def g, ← List.map_ofFn, List.ofFn_get]
      simp [map_list_prod, Function.comp_def]
    rw [← Finset.sum_congr rfl fun S _ => congrArg _ (hword _), key, lift_multilinearPolynomial]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hiff : FreeMonoid.ofList (List.ofFn (w ∘ σ)) = v ↔
        List.ofFn (w ∘ σ) = List.ofFn v.toList.get := by
      rw [List.ofFn_get, FreeMonoid.ext_iff, FreeMonoid.toList_ofList]
    classical
    rw [Module.Basis.repr_self, Finsupp.single_apply, ite_smul, one_smul, zero_smul]
    exact if_congr hiff rfl rfl
  | zero => simp [lift_multilinearPolynomial]
  | add f g _ _ hf hg =>
    simp only [lift_multilinearPolynomial, map_add, add_apply, add_smul, smul_add,
      Finset.sum_add_distrib] at hf hg ⊢
    rw [hf, hg]
  | smul r f _ hf =>
    simp only [lift_multilinearPolynomial, map_smul, smul_apply, smul_eq_mul, mul_smul,
      ← Finset.smul_sum, smul_comm _ r] at hf ⊢
    rw [hf]

end Lift

variable {A : Type*} [Ring A] [Algebra R A]

/-- **Multilinearization.** Let `f` be a polynomial identity of `A` of total degree at most `d`, and
let `w` be a word of length `d`. The multilinear polynomial in which each permutation `σ` has the
coefficient of the word `w_{σ 0} ... w_{σ (d-1)}` in `f` is a polynomial identity of `A`. -/
theorem _root_.FreeAlgebra.IsPolynomialIdentity.multilinearPolynomial {f : FreeAlgebra R X}
    (h : f.IsPolynomialIdentity A) (hf : f.totalDegree ≤ d) (w : Fin d → X) :
    (multilinearPolynomial fun σ : Perm (Fin d) =>
      (basisFreeMonoid R X).repr f
        (FreeMonoid.ofList (List.ofFn (w ∘ σ)))).IsPolynomialIdentity A := by
  classical
  refine isPolynomialIdentity_iff.2 fun y => ?_
  simp [lift_multilinearPolynomial_basisFreeMonoid_repr hf, h.lift_eq_zero]

/-- **Multilinearization.** If a nonzero polynomial `f` is a polynomial identity of an algebra `A`,
then so is some nonzero multilinear polynomial of the same total degree
(`TauCeti.totalDegree_multilinearPolynomial`). -/
theorem exists_multilinearPolynomial_of_isPolynomialIdentity {f : FreeAlgebra R X} (hf : f ≠ 0)
    (h : f.IsPolynomialIdentity A) :
    ∃ α : Perm (Fin f.totalDegree) → R, α ≠ 0 ∧
      (multilinearPolynomial α).IsPolynomialIdentity A := by
  obtain ⟨v, hv, hlen⟩ := exists_length_eq_totalDegree hf
  have hdeg := hlen.ge
  rw [← hlen]
  refine ⟨_, fun h0 => hv ?_, h.multilinearPolynomial hdeg v.toList.get⟩
  simpa using congrFun h0 1

end TauCeti
