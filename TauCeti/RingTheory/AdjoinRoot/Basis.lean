/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdjoinRoot
import TauCeti.Algebra.Polynomial.Sequence

/-!
# Bases of `K[X] / (P)` from polynomials of distinct degrees

Let `P` be a nonzero polynomial of degree `m` over a field `K`. Any `m` nonzero polynomials of
distinct degrees less than `m` represent a basis of `AdjoinRoot P`. For the powers
`1, X, …, X ^ (m - 1)` this is the basis of `AdjoinRoot.powerBasis`.

## Main declarations

* `AdjoinRoot.linearIndependent_mk_of_injective_natDegree`: such polynomials, in any number, are
  linearly independent modulo `P`, over any commutative ring without zero divisors.
* `AdjoinRoot.basisOfInjectiveNatDegree`: the basis of `AdjoinRoot P` represented by a family of
  polynomials of distinct degrees.
-/

public section

open Module Polynomial

namespace AdjoinRoot

/-- Over a commutative ring without zero divisors, nonzero polynomials of distinct degrees less than
the degree of `P` are linearly independent modulo `P`. The polynomial `P` need not be monic. -/
theorem linearIndependent_mk_of_injective_natDegree {R ι : Type*} [CommRing R] [NoZeroDivisors R]
    {P : R[X]} {f : ι → R[X]} (hf : ∀ i, f i ≠ 0)
    (hdeg : ∀ i, (f i).natDegree < P.natDegree)
    (hinj : Function.Injective fun i ↦ (f i).natDegree) :
    LinearIndependent R fun i ↦ mk P (f i) := by
  have hli : LinearIndependent R f := linearIndependent_of_injective_natDegree hinj fun i ↦
    (IsRegular.of_ne_zero (leadingCoeff_ne_zero.2 (hf i))).right
  refine hli.map (f := (mkₐ P).toLinearMap) (Submodule.disjoint_def.2 fun q hq hq0 ↦ ?_)
  have hspan : Submodule.span R (Set.range f) ≤ degreeLT R P.natDegree :=
    Submodule.span_le.2 (Set.range_subset_iff.2 fun i ↦
      mem_degreeLT.2 ((natDegree_lt_iff_degree_lt (hf i)).1 (hdeg i)))
  by_contra hne
  exact hne (eq_zero_of_dvd_of_natDegree_lt (mk_eq_zero.1 hq0)
    ((natDegree_lt_iff_degree_lt hne).2 (mem_degreeLT.1 (hspan hq))))

variable {K ι : Type*} [Field K] {P : K[X]} {f : ι → K[X]}

/-- The basis of `K[X] / (P)` represented by nonzero polynomials `f i` of distinct degrees less than
the degree of the nonzero polynomial `P`, if their number is the degree of `P`. -/
noncomputable def basisOfInjectiveNatDegree [Fintype ι] (hP : P ≠ 0)
    (hι : Fintype.card ι = P.natDegree) (hf : ∀ i, f i ≠ 0)
    (hdeg : ∀ i, (f i).natDegree < P.natDegree)
    (hinj : Function.Injective fun i ↦ (f i).natDegree) : Basis ι K (AdjoinRoot P) :=
  have : Module.Finite K (AdjoinRoot P) := (powerBasis hP).finite
  basisOfLinearIndependentOfCardEqFinrank'
    _ (linearIndependent_mk_of_injective_natDegree hf hdeg hinj)
    (hι.trans (finrank_quotient_span_eq_natDegree (f := P)).symm)

@[simp]
theorem basisOfInjectiveNatDegree_apply [Fintype ι] (hP : P ≠ 0)
    (hι : Fintype.card ι = P.natDegree) (hf : ∀ i, f i ≠ 0)
    (hdeg : ∀ i, (f i).natDegree < P.natDegree)
    (hinj : Function.Injective fun i ↦ (f i).natDegree) (i : ι) :
    basisOfInjectiveNatDegree hP hι hf hdeg hinj i = mk P (f i) := by
  simp [basisOfInjectiveNatDegree]

end AdjoinRoot
