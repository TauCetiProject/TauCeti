/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Parameters.Universal.Filtered
public import TauCeti.Algebra.Module.GradedModule.Internal
public import TauCeti.Algebra.MonoidAlgebra.Grading
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

import TauCeti.Algebra.MonoidAlgebra.Basic

import all TauCeti.RepresentationTheory.KLR.UniversalCoefficients.Basic
import all TauCeti.RepresentationTheory.KLR.UniversalCoefficients.Filtered.Basic

/-!
# The grading of universal filtered coefficients

The universal filtered coefficient ring has an integer grading in which leading units have
degree zero and a lower parameter has twice its missing symmetrizer weight. All degrees are
nonnegative. Thus coefficients, rather than only dots and crossings, can supply the degree
needed to make the universal quiver Hecke relations homogeneous.

The grading is transported from the monomial grading of an integer monoid algebra. Its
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

namespace LowerIndex

/-- Twice the missing symmetrizer weight of a lower parameter. For filtered indices the
subtraction is exact; on unrestricted indices above the weight bound it is truncated. -/
def coefficientDegree (a : LowerIndex A) : ℕ :=
  Quotient.lift (fun b : LowerSlot A =>
    2 * (A.symmetrizer b.left * edgeDegree A b.left b.right -
      (A.symmetrizer b.left * (b.leftPower : ℕ) +
        A.symmetrizer b.right * (b.rightPower : ℕ)))) (by
    intro a b h
    rcases h with rfl | rfl
    · rfl
    · simp only [LowerSlot.swap_left, LowerSlot.swap_right, LowerSlot.swap_leftPower,
        LowerSlot.swap_rightPower]
      rw [symmetrizer_mul_edgeDegree A a.right a.left, add_comm]) a

/-- The degree formula on an oriented lower-coefficient position. -/
@[simp]
theorem coefficientDegree_lowerIndex (a : LowerSlot A) :
    (lowerIndex A a).coefficientDegree =
      2 * (A.symmetrizer a.left * edgeDegree A a.left a.right -
        (A.symmetrizer a.left * (a.leftPower : ℕ) +
          A.symmetrizer a.right * (a.rightPower : ℕ))) := (rfl)

end LowerIndex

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
  simp only [monomialDegree, AddMonoidHom.coe_comp, Function.comp_apply,
    AddMonoidHom.coe_snd, Finsupp.weight_apply]
  exact Finset.sum_nonneg fun a _ => nsmul_nonneg (Int.natCast_nonneg _) _

/-- Homogeneous pieces of the universal filtered ring, with degrees on its lower variables
given by their missing symmetrizer weights. -/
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
  rfl

/-- Homogeneity can be checked separately on the polynomial coefficient of every leading
Laurent monomial. -/
@[simp]
theorem mem_grading_iff_coeff (d : ℤ) (x : FilteredCoefficients A) :
    x ∈ grading A d ↔ ∀ u, MvPolynomial.IsWeightedHomogeneous
      (fun a : FilteredLowerIndex A => (a.val.coefficientDegree : ℤ)) (x.coeff u) d := by
  rw [mem_grading_iff]
  constructor
  · intro hx u v hv
    have hm : (u, v) ∈ ((AddMonoidAlgebra.curryAlgEquiv ℤ).symm x).coeff.support := by
      simpa only [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_curryAlgEquiv_symm] using hv
    exact hx (u, v) hm
  · intro hx ⟨u, v⟩ hm
    have hv : (x.coeff u).coeff v ≠ 0 := by
      simpa only [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_curryAlgEquiv_symm] using hm
    exact hx u hv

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
  let G := (InternalGrading.ofDecomposition
    (AddMonoidAlgebra.gradeBy ℤ (monomialDegree A))).map
      (AddMonoidAlgebra.curryAlgEquiv ℤ).toLinearEquiv
  have hG : G.piece = grading A := by
    funext d
    rw [InternalGrading.map_piece, InternalGrading.ofDecomposition_piece]
    rw [grading_def]
  exact (hG ▸ G.isInternal).gradedAlgebra

/-- A Laurent monomial times a lower-parameter monomial has the sum of the degrees of its
lower variables. -/
theorem single_monomial_mem_grading (u : LeadingIndex A →₀ ℤ)
    (v : FilteredLowerIndex A →₀ ℕ) (z : ℤ) :
    AddMonoidAlgebra.single u (MvPolynomial.monomial v z) ∈
      grading A (Finsupp.weight (fun a : FilteredLowerIndex A =>
        (a.val.coefficientDegree : ℤ)) v) := by
  exact ⟨AddMonoidAlgebra.single (u, v) z,
    AddMonoidAlgebra.single_mem_gradeBy (monomialDegree A) (u, v) z,
    AddMonoidAlgebra.curryAlgEquiv_single (R := ℤ) u v z⟩

/-- Leading units have degree zero. -/
theorem unit_mem_grading (a : LeadingIndex A) :
    (unit A a : FilteredCoefficients A) ∈ grading A 0 := by
  simpa [unit, project, UniversalCoefficients.coe_unit] using
    single_monomial_mem_grading A (Finsupp.single a 1) 0 1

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

namespace Parameters

/-- The leading parameters of the universal filtered family have degree zero. -/
theorem universalFiltered_t_mem_grading (i j : I) (h : i ≠ j) :
    ((universalFiltered A).t i j h : FilteredCoefficients A) ∈
      FilteredCoefficients.grading A 0 := by
  rw [universalFiltered_t]
  exact FilteredCoefficients.unit_mem_grading A _

/-- The lower parameters have precisely the degrees required to make every term of the
quadratic relation polynomial have its Cartan degree. Parameters above the filtered bound
are zero, so the formula also holds there. -/
theorem universalFiltered_s_mem_grading (i j : I) (h : i ≠ j)
    (p : Fin (edgeDegree A i j)) (q : Fin (edgeDegree A j i)) :
    (universalFiltered A).s i j h p q ∈ FilteredCoefficients.grading A
      (2 * ((A.symmetrizer i * edgeDegree A i j : ℕ) : ℤ) -
        2 * ((A.symmetrizer i * (p : ℕ) + A.symmetrizer j * (q : ℕ) : ℕ) : ℤ)) := by
  classical
  rw [universalFiltered_s]
  split_ifs with hw
  · convert FilteredCoefficients.lowerVar_mem_grading A _ using 1
    simp only [LowerIndex.coefficientDegree_lowerIndex, Fin.val_cast, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_sub hw]
    ring_nf
  · exact Submodule.zero_mem _

end Parameters

end TauCeti.KLR
