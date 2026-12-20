/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Nilpotent.Lemmas
public import TauCeti.RingTheory.Ideal.Quotient.Operations
public import TauCeti.RingTheory.Ideal.ScalarTorsion

/-!
# Points of the torsion-free quotient of an algebra

Let `A` be a commutative algebra over a commutative ring `R`. If `R` is a domain, then the quotient
`A ⧸ scalarTorsionIdeal R A` is the largest torsion-free quotient of `A`. This file describes its
points. The quotient has the same points as `A` in each torsion-free `R`-algebra. If every torsion
element of `A` is nilpotent, then the quotient also has the same points as `A` in each reduced
`R`-algebra, for example in a field in which a prime number is zero.

The hypothesis on the torsion is necessary. For `A = ℤ[x] / (2 * x)` the quotient is `ℤ`, and the
point `x ↦ 1` of `A` in `ZMod 2` does not factor through it.

## Main definitions

* `TauCeti.scalarTorsionQuotientPointsEquiv`: the points in a torsion-free algebra.
* `TauCeti.scalarTorsionQuotientPointsEquivOfReduced`: the points in a reduced algebra, if
  every torsion element is nilpotent.

## Main results

* `AlgHom.scalarTorsionIdeal_le_nilradical_of_ker_le`: every torsion element of `A` is nilpotent if
  `A` has a map to a torsion-free algebra whose kernel consists of nilpotent elements.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, the discussion
  after Proposition VIII.3.7](https://arxiv.org/abs/2102.13459). There `A` is the algebra of
  excursion operators over `ℤ_ℓ`.
-/

public section

namespace TauCeti

section TorsionFree

variable {R A : Type*} (B : Type*) [CommRing R]

variable {B} in
/-- Every scalar-torsion element of `A` is nilpotent if `A` has a map to a torsion-free algebra
whose kernel consists of nilpotent elements. -/
theorem _root_.AlgHom.scalarTorsionIdeal_le_nilradical_of_ker_le [CommSemiring A] [Algebra R A]
    [Semiring B] [Algebra R B] [Module.IsTorsionFree R B] (f : A →ₐ[R] B)
    (hf : RingHom.ker (f : A →+* B) ≤ nilradical A) : scalarTorsionIdeal R A ≤ nilradical A :=
  f.scalarTorsionIdeal_le_ker.trans hf

variable [CommRing A] [Algebra R A] [Semiring B] [Algebra R B] [Module.IsTorsionFree R B]

/-- **Points in a torsion-free algebra.** The quotient of `A` by its scalar torsion has the same
points as `A` in a torsion-free algebra. -/
def scalarTorsionQuotientPointsEquiv :
    (A ⧸ scalarTorsionIdeal R A →ₐ[R] B) ≃ (A →ₐ[R] B) :=
  Ideal.Quotient.algHomEquivOfLeKer R _ AlgHom.scalarTorsionIdeal_le_ker

@[simp]
theorem scalarTorsionQuotientPointsEquiv_apply (g : A ⧸ scalarTorsionIdeal R A →ₐ[R] B) :
    scalarTorsionQuotientPointsEquiv B g = g.comp (Ideal.Quotient.mkₐ R _) :=
  Ideal.Quotient.algHomEquivOfLeKer_apply R _ _ g

@[simp]
theorem scalarTorsionQuotientPointsEquiv_symm_apply_mk (f : A →ₐ[R] B) (x : A) :
    (scalarTorsionQuotientPointsEquiv B).symm f (Ideal.Quotient.mk _ x) = f x :=
  Ideal.Quotient.algHomEquivOfLeKer_symm_apply_mk R _ _ f x

end TorsionFree

section Reduced

variable {R A : Type*} (B : Type*) [CommSemiring R] [CommRing A] [Algebra R A] [Semiring B]
  [Algebra R B] [IsReduced B]

/-- **Points in a reduced algebra.** If every scalar-torsion element of `A` is nilpotent, then the
quotient of `A` by its scalar torsion has the same points as `A` in a reduced algebra. The reduced
algebra may have torsion, for example it may be a field of positive characteristic over `ℤ`. -/
def scalarTorsionQuotientPointsEquivOfReduced (h : scalarTorsionIdeal R A ≤ nilradical A) :
    (A ⧸ scalarTorsionIdeal R A →ₐ[R] B) ≃ (A →ₐ[R] B) :=
  Ideal.Quotient.algHomEquivOfLeKer R _ fun f _ hx ↦
    RingHom.mem_ker.mpr ((mem_nilradical.mp (h hx)).map (f : A →+* B)).eq_zero

@[simp]
theorem scalarTorsionQuotientPointsEquivOfReduced_apply
    (h : scalarTorsionIdeal R A ≤ nilradical A) (g : A ⧸ scalarTorsionIdeal R A →ₐ[R] B) :
    scalarTorsionQuotientPointsEquivOfReduced B h g = g.comp (Ideal.Quotient.mkₐ R _) :=
  Ideal.Quotient.algHomEquivOfLeKer_apply R _ _ g

@[simp]
theorem scalarTorsionQuotientPointsEquivOfReduced_symm_apply_mk
    (h : scalarTorsionIdeal R A ≤ nilradical A) (f : A →ₐ[R] B) (x : A) :
    (scalarTorsionQuotientPointsEquivOfReduced B h).symm f (Ideal.Quotient.mk _ x) = f x :=
  Ideal.Quotient.algHomEquivOfLeKer_symm_apply_mk R _ _ f x

end Reduced

end TauCeti
