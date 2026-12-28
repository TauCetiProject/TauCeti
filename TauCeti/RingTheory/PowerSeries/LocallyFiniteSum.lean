/-
Copyright (c) 2026 Leonardo Rastelli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli, Jin-Cheng Guu
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Coefficientwise locally finite sums of formal power series

The sum of a family of formal power series is algebraic when every coefficient receives
finitely many nonzero contributions. The coefficientwise `finsum` is defined for every
family and returns zero at coefficients with infinite support.

Reindexing a family along an equivalence preserves both the coefficientwise finiteness
condition and the sum. This applies to sums indexed by occupation profiles and their
equivalent descending tail-count chains.

## References

* F. K. Popov and L. Rastelli, *Vertex Operator Algebras in Lean*, v1.1, Definition 20.7,
  printed p. 1035, PDF p. 1081.
* Adapted from the maintained [Lean_VOA source](
  https://github.com/jcguu95/Lean_VOA/blob/72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1/VOA/Maintained/Foundations/Commutative/LocallyFinitePowerSeriesSum.lean),
  which is by Leonardo Rastelli and released under Apache 2.0; modified for Tau Ceti by
  Jin-Cheng Guu.
-/

public section

namespace PowerSeries.LocallyFiniteSum

open scoped BigOperators

noncomputable section

universe u v w

variable {R : Type u} [Semiring R]
variable {ι : Type v} {κ : Type w}

/-- Every coefficient of the family has finite support in the summand index. -/
def IsCoefficientwiseFinite (F : ι → PowerSeries R) : Prop :=
  ∀ n, (Function.support fun i => PowerSeries.coeff n (F i)).Finite

/-- A finite bounding set for each coefficient's support certifies coefficientwise finiteness. -/
theorem isCoefficientwiseFinite_of_mem_finset (F : ι → PowerSeries R)
    (bound : ℕ → Finset ι)
    (hbound : ∀ n i, PowerSeries.coeff n (F i) ≠ 0 → i ∈ bound n) :
    IsCoefficientwiseFinite F := by
  intro n
  exact (bound n).finite_toSet.subset fun i hi => hbound n i hi

/-- Sum a family coefficientwise using `finsum`, setting a coefficient to zero when its support
is infinite. For a family satisfying `IsCoefficientwiseFinite`, each coefficient is the finite
sum of its nonzero contributions. -/
def sum (F : ι → PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n => ∑ᶠ i, PowerSeries.coeff n (F i)

@[simp]
theorem coeff_sum (F : ι → PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (sum F) = ∑ᶠ i, PowerSeries.coeff n (F i) := by
  rw [sum, PowerSeries.coeff_mk]

/-- Coefficientwise finite support is preserved by an equivalence of index types. -/
theorem isCoefficientwiseFinite_comp_equiv (e : κ ≃ ι) (F : ι → PowerSeries R)
    (hF : IsCoefficientwiseFinite F) :
    IsCoefficientwiseFinite (fun k => F (e k)) :=
  fun n => (hF n).preimage e.injective.injOn

/-- Coefficientwise sums are invariant under an arbitrary equivalence of summand indices. -/
theorem sum_comp_equiv (e : κ ≃ ι) (F : ι → PowerSeries R) :
    sum (fun k => F (e k)) = sum F := by
  apply PowerSeries.ext
  intro n
  simp only [coeff_sum]
  exact finsum_comp_equiv (M := R) e
    (f := fun i => PowerSeries.coeff n (F i))

/-- For a finite index type, the coefficientwise sum is the ordinary finite sum. -/
theorem sum_eq_finset_sum [Fintype ι] (F : ι → PowerSeries R) :
    sum F = ∑ i, F i := by
  apply PowerSeries.ext
  intro n
  rw [coeff_sum, finsum_eq_sum_of_fintype]
  exact (map_sum (PowerSeries.coeff (R := R) n) F Finset.univ).symm

/-- Pointwise equality of summands gives equality of coefficientwise sums. -/
theorem sum_congr {F G : ι → PowerSeries R} (h : ∀ i, F i = G i) :
    sum F = sum G := by
  apply PowerSeries.ext
  intro n
  simp only [coeff_sum]
  exact finsum_congr fun i => by rw [h i]

end

end PowerSeries.LocallyFiniteSum
