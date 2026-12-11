/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.UniversalCoefficients.Filtered.Basic
public import TauCeti.Algebra.MonoidAlgebra.Grading
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

import TauCeti.Algebra.DirectSum.Internal
import TauCeti.Data.Finsupp.Weight
import TauCeti.Algebra.MonoidAlgebra.Basic

import all TauCeti.RepresentationTheory.KLR.UniversalCoefficients.Basic
import all TauCeti.RepresentationTheory.KLR.UniversalCoefficients.Filtered.Basic

/-!
# The grading of universal filtered coefficients

The universal filtered coefficient ring has an integer grading in which leading units have
degree zero and a lower parameter has twice its missing symmetrizer weight. All degrees are
nonnegative. Thus coefficients, rather than only dots and crossings, can supply the degree
needed to make the universal quiver Hecke relations homogeneous.

`AddMonoidAlgebra.gradeBy` supplies the monomial grading of an integer monoid algebra.
`AddMonoidAlgebra.curryAlgEquiv` identifies it with the coefficient ring, and
`DirectSum.IsInternal.map_linearEquiv` transports its internal direct sum. Its
membership criterion and the degrees of the universal parameters make it usable without
unfolding the transport. No finiteness assumption on the colour set is needed.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §3, especially (3.1).
* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.3.3.
-/

public section

noncomputable section

namespace TauCeti.KLR

variable {I : Type*} {A : SymmetrizableDatum I}

namespace FilteredCoefficients

variable (A)

/-- The degree of a coefficient monomial: Laurent exponents of leading units contribute zero. -/
def monomialDegree :
    ((LeadingIndex A →₀ ℤ) × (FilteredLowerIndex A →₀ ℕ)) →+ ℤ :=
  (Finsupp.weight (fun a : FilteredLowerIndex A => (a.val.coefficientDegree : ℤ))).comp
    (AddMonoidHom.snd _ _)

/-- Only lower-variable exponents contribute to the monomial degree. -/
@[simp]
theorem monomialDegree_apply (u : LeadingIndex A →₀ ℤ)
    (v : FilteredLowerIndex A →₀ ℕ) :
    monomialDegree A (u, v) =
      Finsupp.weight (fun a : FilteredLowerIndex A => (a.val.coefficientDegree : ℤ)) v := (rfl)

/-- Every monomial of the filtered coefficient ring has nonnegative degree. -/
theorem monomialDegree_nonneg
    (m : (LeadingIndex A →₀ ℤ) × (FilteredLowerIndex A →₀ ℕ)) :
    0 ≤ monomialDegree A m := by
  rcases m with ⟨u, v⟩
  rw [monomialDegree_apply]
  exact Finsupp.weight_nonneg (fun _ => Int.natCast_nonneg _) v

/-- Homogeneous pieces of the universal filtered ring, with degrees on its lower variables
given by twice their missing symmetrizer weights. -/
def grading (d : ℤ) : Submodule ℤ (FilteredCoefficients A) :=
  (AddMonoidAlgebra.gradeBy ℤ (monomialDegree A) d).map
    (AddMonoidAlgebra.curryAlgEquiv ℤ).toLinearMap

/-- The homogeneous pieces are the transported monomial-degree pieces. -/
theorem grading_def : grading A = fun d =>
    (AddMonoidAlgebra.gradeBy ℤ (monomialDegree A) d).map
      (AddMonoidAlgebra.curryAlgEquiv ℤ).toLinearMap := (rfl)

/-- A coefficient is homogeneous exactly when its uncurried monomials have the prescribed
degree. -/
theorem mem_grading_iff (d : ℤ) (x : FilteredCoefficients A) :
    x ∈ grading A d ↔ ∀ m ∈ ((AddMonoidAlgebra.curryAlgEquiv ℤ).symm x).coeff.support,
      monomialDegree A m = d := by
  rw [grading, Submodule.mem_map_equiv, AddMonoidAlgebra.mem_gradeBy_iff]
  simp only [Set.subset_def, Finset.mem_coe, Set.mem_preimage, Set.mem_singleton_iff,
    AlgEquiv.coe_symm_toLinearEquiv]

/-- Homogeneity can be checked separately on the polynomial coefficient of every leading
Laurent monomial. -/
@[simp]
theorem mem_grading_iff_coeff (d : ℤ) (x : FilteredCoefficients A) :
    x ∈ grading A d ↔ ∀ u, MvPolynomial.IsWeightedHomogeneous
      (fun a : FilteredLowerIndex A => (a.val.coefficientDegree : ℤ)) (x.coeff u) d := by
  rw [mem_grading_iff]
  unfold MvPolynomial.IsWeightedHomogeneous
  constructor
  · intro hx u v hv
    have hm : (u, v) ∈ ((AddMonoidAlgebra.curryAlgEquiv ℤ).symm x).coeff.support := by
      simpa only [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_curryAlgEquiv_symm] using hv
    simpa only [monomialDegree_apply] using hx (u, v) hm
  · intro hx ⟨u, v⟩ hm
    have hv : (x.coeff u).coeff v ≠ 0 := by
      simpa only [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_curryAlgEquiv_symm] using hm
    simpa only [monomialDegree_apply] using hx u hv

instance : SetLike.GradedMonoid (grading A) where
  one_mem := by
    refine ⟨1, SetLike.GradedOne.one_mem, ?_⟩
    simp only [AlgEquiv.toLinearMap_apply, map_one]
  mul_mem := by
    rintro i j x y ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, SetLike.GradedMul.mul_mem ha hb, (AddMonoidAlgebra.curryAlgEquiv ℤ).map_mul a b⟩

/-- The coefficient degree gives an actual direct-sum grading, not just a multiplicative
family of submodules. -/
instance : GradedAlgebra (grading A) := by
  have h := (AddMonoidAlgebra.gradeBy.isInternal (R := ℤ) (monomialDegree A)).map_linearEquiv
    (AddMonoidAlgebra.curryAlgEquiv ℤ).toLinearEquiv
  rw [← grading_def] at h
  exact h.gradedAlgebra

/-- A Laurent monomial times a lower-parameter monomial has the sum of the degrees of its
lower variables, each multiplied by its exponent. -/
theorem single_monomial_mem_grading (u : LeadingIndex A →₀ ℤ)
    (v : FilteredLowerIndex A →₀ ℕ) (z : ℤ) :
    AddMonoidAlgebra.single u (MvPolynomial.monomial v z) ∈
      grading A (Finsupp.weight (fun a : FilteredLowerIndex A =>
        (a.val.coefficientDegree : ℤ)) v) := by
  exact ⟨AddMonoidAlgebra.single (u, v) z,
    by
      -- The mapped-submodule witness is stated using set membership; expose its submodule.
      change AddMonoidAlgebra.single (u, v) z ∈
        AddMonoidAlgebra.gradeBy ℤ (monomialDegree A) _
      rw [← monomialDegree_apply A u v]
      exact AddMonoidAlgebra.single_mem_gradeBy (monomialDegree A) (u, v) z,
    AddMonoidAlgebra.curryAlgEquiv_single (R := ℤ) u v z⟩

/-- Leading units have degree zero. -/
theorem unit_mem_grading (a : LeadingIndex A) :
    (unit A a : FilteredCoefficients A) ∈ grading A 0 := by
  simpa [coe_unit] using
    single_monomial_mem_grading A (Finsupp.single a 1) 0 1

/-- Inverses of leading units have degree zero. -/
theorem unit_inv_mem_grading (a : LeadingIndex A) :
    (↑((unit A a)⁻¹) : FilteredCoefficients A) ∈ grading A 0 := by
  simpa [coe_unit_inv] using
    single_monomial_mem_grading A (Finsupp.single a (-1)) 0 1

/-- Lower parameters have twice their missing weight as degree. -/
theorem lowerVar_mem_grading (a : FilteredLowerIndex A) :
    lowerVar A a ∈ grading A a.val.coefficientDegree := by
  simpa [lowerVar, MvPolynomial.X, Finsupp.weight_single] using
    single_monomial_mem_grading A 0 (Finsupp.single a 1) 1

/-- The universal coefficient ring has no negative-degree part. -/
theorem grading_eq_bot_of_neg {d : ℤ} (hd : d < 0) : grading A d = ⊥ := by
  have h : AddMonoidAlgebra.gradeBy ℤ (monomialDegree A) d = ⊥ :=
    AddMonoidAlgebra.gradeBy_eq_bot ℤ fun m => ne_of_gt (lt_of_lt_of_le hd
      (monomialDegree_nonneg A m))
  simp [grading, h]

end FilteredCoefficients

end TauCeti.KLR
