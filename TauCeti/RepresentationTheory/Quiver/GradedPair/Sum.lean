/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.GradedPair.Prod
public import TauCeti.RepresentationTheory.Quiver.GradedPair.Standard
public import TauCeti.RepresentationTheory.Quiver.Multisegment.Sum
import Mathlib.LinearAlgebra.Basis.Prod

/-!
# Multisegment addition and direct sums of standard pairs

`TauCeti.Multisegment.standardPairAddEquiv` identifies the direct sum of the standard pairs of
`m` and `n` with the standard pair of `m + n`, in either operator direction. It matches the
occurrence labels using `TauCeti.Multisegment.occurrenceAddEquiv`, preserving every degree and
intertwining the operators. The standard-vector formulas include vectors outside an interval,
which are zero, and keep repeated intervals as distinct summands.

This comparison realizes addition of interval types by direct sums of graded operators, as
needed when comparing the dimensions and images of two sums of interval blocks.

## References

* H. Atobe, S. Kondo, S. Yasuda, *Local newforms for the general linear groups over a
  non-archimedean local field*, Forum of Mathematics, Pi 10 (2022), e24, §3.1 and the proof
  of Proposition 2.7, pp.21–22.
-/

public section

namespace TauCeti.Multisegment

variable (m n : Multisegment)

private noncomputable def standardSumLinearEquiv :
    ((standardSpace m).Carrier × (standardSpace n).Carrier) ≃ₗ[ℂ] (standardSpace (m + n)).Carrier :=
  ((standardBasis m).prod (standardBasis n)).equiv (standardBasis (m + n))
    (standardIndexAddEquiv m n)

private theorem standardSumLinearEquiv_repr
    (v : (standardSpace m).Carrier × (standardSpace n).Carrier)
    (x : StandardIndex m ⊕ StandardIndex n) :
    (standardBasis (m + n)).repr (standardSumLinearEquiv m n v) (standardIndexAddEquiv m n x) =
      ((standardBasis m).prod (standardBasis n)).repr v x := by
  calc
    _ = ((standardBasis (m + n)).reindex (standardIndexAddEquiv m n).symm).repr
        (standardSumLinearEquiv m n v) x := by
      rw [Module.Basis.repr_reindex_apply, Equiv.symm_symm]
    _ = _ := by
      simp only [standardSumLinearEquiv, Module.Basis.equiv, LinearEquiv.trans_apply,
        LinearEquiv.apply_symm_apply]

private theorem standardSumLinearEquiv_mem_grade_iff (a : ℤ)
    (v : (standardSpace m).Carrier × (standardSpace n).Carrier) :
    standardSumLinearEquiv m n v ∈ (standardSpace (m + n)).grade a ↔
      v.1 ∈ (standardSpace m).grade a ∧ v.2 ∈ (standardSpace n).grade a := by
  rw [mem_grade_standardSpace_iff, ← (standardIndexAddEquiv m n).forall_congr_right]
  simp only [coe_snd_standardIndexAddEquiv, standardSumLinearEquiv_repr, Sum.forall,
    Sum.elim_inl, Sum.elim_inr, Module.Basis.prod_repr_inl, Module.Basis.prod_repr_inr,
    mem_grade_standardSpace_iff]

private theorem standardSumLinearEquiv_inl (i : Fin m.card) (a : ℤ) :
    standardSumLinearEquiv m n (standardVector m i a, 0) =
      standardVector (m + n) (occurrenceAddEquiv m n (.inl i)) a := by
  by_cases ha : a ∈ occurrenceInterval m i
  · rw [standardSumLinearEquiv]
    have h := Module.Basis.equiv_apply ((standardBasis m).prod (standardBasis n))
      (.inl (StandardIndex.mk i a ha)) (standardBasis (m + n)) (standardIndexAddEquiv m n)
    simpa only [Module.Basis.prod_apply, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
      LinearMap.inl_apply, LinearMap.inr_apply, standardBasis_eq_standardVector,
      fst_standardIndexAddEquiv, coe_snd_standardIndexAddEquiv, Sum.map_inl, Sum.map_inr,
      StandardIndex.fst_mk, StandardIndex.coe_snd_mk] using h
  · have hb : a ∉ occurrenceInterval (m + n) (occurrenceAddEquiv m n (.inl i)) := by
      simpa using ha
    simp [standardVector_of_notMem ha, standardVector_of_notMem hb]

private theorem standardSumLinearEquiv_inr (i : Fin n.card) (a : ℤ) :
    standardSumLinearEquiv m n (0, standardVector n i a) =
      standardVector (m + n) (occurrenceAddEquiv m n (.inr i)) a := by
  by_cases ha : a ∈ occurrenceInterval n i
  · rw [standardSumLinearEquiv]
    have h := Module.Basis.equiv_apply ((standardBasis m).prod (standardBasis n))
      (.inr (StandardIndex.mk i a ha)) (standardBasis (m + n)) (standardIndexAddEquiv m n)
    simpa only [Module.Basis.prod_apply, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
      LinearMap.inl_apply, LinearMap.inr_apply, standardBasis_eq_standardVector,
      fst_standardIndexAddEquiv, coe_snd_standardIndexAddEquiv, Sum.map_inl, Sum.map_inr,
      StandardIndex.fst_mk, StandardIndex.coe_snd_mk] using h
  · have hb : a ∉ occurrenceInterval (m + n) (occurrenceAddEquiv m n (.inr i)) := by
      simpa using ha
    simp [standardVector_of_notMem ha, standardVector_of_notMem hb]

private theorem standardSumLinearEquiv_operator (d : StepDirection)
    (v : (standardSpace m).Carrier × (standardSpace n).Carrier) :
    standardSumLinearEquiv m n
        ((standardPair m d).operator v.1, (standardPair n d).operator v.2) =
      (standardPair (m + n) d).operator (standardSumLinearEquiv m n v) := by
  have h : (standardSumLinearEquiv m n).toLinearMap.comp
      ((standardPair m d).operator.prodMap (standardPair n d).operator) =
      (standardPair (m + n) d).operator.comp (standardSumLinearEquiv m n).toLinearMap := by
    apply ((standardBasis m).prod (standardBasis n)).ext
    rintro (x | x)
    · simp only [Module.Basis.prod_apply, Sum.elim_inl, Function.comp_apply,
        LinearMap.inl_apply, LinearMap.comp_apply, LinearMap.prodMap_apply,
        LinearEquiv.coe_toLinearMap, map_zero,
        standardBasis_eq_standardVector, standardSumLinearEquiv_inl]
      rw [standardPair_operator_standardVector d x.mem_occurrenceInterval,
        standardSumLinearEquiv_inl, standardPair_operator_standardVector d]
      simp
    · simp only [Module.Basis.prod_apply, Sum.elim_inr, Function.comp_apply,
        LinearMap.inr_apply, LinearMap.comp_apply, LinearMap.prodMap_apply,
        LinearEquiv.coe_toLinearMap, map_zero,
        standardBasis_eq_standardVector, standardSumLinearEquiv_inr]
      rw [standardPair_operator_standardVector d x.mem_occurrenceInterval,
        standardSumLinearEquiv_inr, standardPair_operator_standardVector d]
      simp
  exact LinearMap.congr_fun h v

/-- The direct sum of the standard pairs of `m` and `n` is graded-equivalent to the standard pair
of their multiset sum, with every occurrence retained. -/
noncomputable def standardPairAddEquiv (d : StepDirection) :
    GradedPairEquiv ((standardPair m d).prod (standardPair n d)) (standardPair (m + n) d) where
  toLinearEquiv := ((standardSpace m).prodEquiv (standardSpace n)).trans
    (standardSumLinearEquiv m n)
  mem_grade_iff' a v := by
    rw [LinearEquiv.trans_apply, standardSumLinearEquiv_mem_grade_iff,
      GradedCoordSpace.mem_grade_prod_iff]
  map_operator' v := by
    simp only [LinearEquiv.trans_apply, GradedPair.prodEquiv_operator_prod]
    exact standardSumLinearEquiv_operator m n d _

/-- The left summand's standard vectors keep their degree and matched occurrence. -/
@[simp]
theorem standardPairAddEquiv_inl (d : StepDirection) (i : Fin m.card) (a : ℤ) :
    standardPairAddEquiv m n d
        (((standardSpace m).prodEquiv (standardSpace n)).symm (standardVector m i a, 0)) =
      standardVector (m + n) (occurrenceAddEquiv m n (.inl i)) a := by
  simpa [standardPairAddEquiv] using standardSumLinearEquiv_inl m n i a

/-- The right summand's standard vectors keep their degree and matched occurrence. -/
@[simp]
theorem standardPairAddEquiv_inr (d : StepDirection) (i : Fin n.card) (a : ℤ) :
    standardPairAddEquiv m n d
        (((standardSpace m).prodEquiv (standardSpace n)).symm (0, standardVector n i a)) =
      standardVector (m + n) (occurrenceAddEquiv m n (.inr i)) a := by
  simpa [standardPairAddEquiv] using standardSumLinearEquiv_inr m n i a

/-- Adding multisegments agrees with taking the direct sum of their standard pairs. -/
theorem standardPair_add_isomorphic (d : StepDirection) :
    (standardPair (m + n) d).Isomorphic ((standardPair m d).prod (standardPair n d)) :=
  (standardPairAddEquiv m n d).symm.isomorphic

end TauCeti.Multisegment
