/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Nilpotent.Lemmas
public import TauCeti.RingTheory.Ideal.ScalarTorsion

/-!
# Points of the torsion-free quotient of an algebra

Let `A` be an algebra over a domain `R`. The quotient `A ⧸ scalarTorsionIdeal R A` is the largest
torsion-free quotient of `A`. This file describes its points. The quotient has the same points as
`A` in each torsion-free `R`-algebra. If the torsion of `A` is nilpotent, then the quotient also has
the same points as `A` in each reduced `R`-algebra, for example in a field in which a prime number
is zero.

The hypothesis on the torsion is necessary. For `A = ℤ[x] / (2 * x)` the quotient is `ℤ`, and the
point `x ↦ 1` of `A` in `ZMod 2` does not factor through it.

## Main definitions

* `TauCeti.scalarTorsionQuotientPointsEquiv`: the points in a torsion-free algebra.
* `TauCeti.scalarTorsionQuotientPointsEquivOfReduced`: the points in a reduced algebra, if the
  torsion is nilpotent.

## Main results

* `TauCeti.scalarTorsionIdeal_le_ker`: a map to a torsion-free algebra kills the torsion.
* `TauCeti.comap_scalarTorsionIdeal_of_ker_le`: a map with torsion kernel detects the torsion.
* `TauCeti.scalarTorsionIdeal_le_nilradical_of_ker_le`: the torsion is nilpotent if `A` has a map to
  a torsion-free algebra with nilpotent kernel.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, the discussion
  after Proposition VIII.3.7](https://arxiv.org/abs/2102.13459). There `A` is the algebra of
  excursion operators over `ℤ_ℓ`.
-/

public section

open scoped nonZeroDivisors

namespace TauCeti

section Semiring

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]

/-- An algebra map sends scalar torsion to scalar torsion. -/
theorem scalarTorsionIdeal_le_comap (f : A →ₐ[R] B) :
    scalarTorsionIdeal R A ≤ (scalarTorsionIdeal R B).comap f := by
  intro x hx
  obtain ⟨r, hr⟩ := mem_scalarTorsionIdeal.mp hx
  exact mem_scalarTorsionIdeal.mpr
    ⟨r, (map_smul f (r : R) x).symm.trans ((congrArg f hr).trans (map_zero f))⟩

/-- If the kernel of an algebra map is torsion, then an element is torsion exactly when its image
is torsion. -/
theorem comap_scalarTorsionIdeal_of_ker_le (f : A →ₐ[R] B)
    (hf : RingHom.ker (f : A →+* B) ≤ scalarTorsionIdeal R A) :
    (scalarTorsionIdeal R B).comap f = scalarTorsionIdeal R A := by
  refine le_antisymm (fun x hx ↦ ?_) (scalarTorsionIdeal_le_comap f)
  obtain ⟨r, hr⟩ := mem_scalarTorsionIdeal.mp (Ideal.mem_comap.mp hx)
  obtain ⟨s, hs⟩ := mem_scalarTorsionIdeal.mp
    (hf (RingHom.mem_ker.mpr ((map_smul f (r : R) x).trans hr)))
  exact mem_scalarTorsionIdeal.mpr ⟨s * r, (mul_smul (s : R) (r : R) x).trans hs⟩

end Semiring

section TorsionFree

variable {R A : Type*} (B : Type*) [CommRing R] [IsDomain R] [CommRing A] [Algebra R A]
  [Ring B] [Algebra R B]

variable {B} in
/-- An algebra map to a torsion-free algebra kills the scalar torsion. -/
theorem scalarTorsionIdeal_le_ker [Module.IsTorsionFree R B] (f : A →ₐ[R] B) :
    scalarTorsionIdeal R A ≤ RingHom.ker (f : A →+* B) := by
  intro x hx
  obtain ⟨r, hr⟩ := mem_scalarTorsionIdeal.mp (scalarTorsionIdeal_le_comap f hx)
  exact (smul_eq_zero.mp hr).resolve_left (nonZeroDivisors.ne_zero r.property)

variable {B} in
/-- The scalar torsion of `A` is nilpotent if `A` has a map to a torsion-free algebra with nilpotent
kernel. -/
theorem scalarTorsionIdeal_le_nilradical_of_ker_le [Module.IsTorsionFree R B] (f : A →ₐ[R] B)
    (hf : RingHom.ker (f : A →+* B) ≤ nilradical A) : scalarTorsionIdeal R A ≤ nilradical A :=
  (scalarTorsionIdeal_le_ker f).trans hf

/-- **Points in a torsion-free algebra.** The torsion-free quotient of `A` has the same points as
`A` in a torsion-free algebra. -/
def scalarTorsionQuotientPointsEquiv [Module.IsTorsionFree R B] :
    (A ⧸ scalarTorsionIdeal R A →ₐ[R] B) ≃ (A →ₐ[R] B) where
  toFun g := g.comp (Ideal.Quotient.mkₐ R _)
  invFun f := Ideal.Quotient.liftₐ _ f fun _ hx ↦ scalarTorsionIdeal_le_ker f hx
  left_inv _ := Ideal.Quotient.algHom_ext _ (Ideal.Quotient.liftₐ_comp _ _ _)
  right_inv _ := Ideal.Quotient.liftₐ_comp _ _ _

@[simp]
theorem scalarTorsionQuotientPointsEquiv_apply [Module.IsTorsionFree R B]
    (g : A ⧸ scalarTorsionIdeal R A →ₐ[R] B) (x : A) :
    scalarTorsionQuotientPointsEquiv B g x = g (Ideal.Quotient.mk _ x) :=
  (rfl)

@[simp]
theorem scalarTorsionQuotientPointsEquiv_symm_apply_mk [Module.IsTorsionFree R B]
    (f : A →ₐ[R] B) (x : A) :
    (scalarTorsionQuotientPointsEquiv B).symm f (Ideal.Quotient.mk _ x) = f x :=
  (rfl)

end TorsionFree

section Reduced

variable {R A : Type*} (B : Type*) [CommRing R] [CommRing A] [Algebra R A] [Ring B] [Algebra R B]

/-- **Points in a reduced algebra.** If the scalar torsion of `A` is nilpotent, then the
torsion-free quotient of `A` has the same points as `A` in a reduced algebra. The reduced algebra
may have torsion, for example it may be a field of positive characteristic over `ℤ`. -/
def scalarTorsionQuotientPointsEquivOfReduced [IsReduced B]
    (h : scalarTorsionIdeal R A ≤ nilradical A) :
    (A ⧸ scalarTorsionIdeal R A →ₐ[R] B) ≃ (A →ₐ[R] B) where
  toFun g := g.comp (Ideal.Quotient.mkₐ R _)
  invFun f := Ideal.Quotient.liftₐ _ f fun _ hx ↦ ((mem_nilradical.mp (h hx)).map f).eq_zero
  left_inv _ := Ideal.Quotient.algHom_ext _ (Ideal.Quotient.liftₐ_comp _ _ _)
  right_inv _ := Ideal.Quotient.liftₐ_comp _ _ _

@[simp]
theorem scalarTorsionQuotientPointsEquivOfReduced_apply [IsReduced B]
    (h : scalarTorsionIdeal R A ≤ nilradical A) (g : A ⧸ scalarTorsionIdeal R A →ₐ[R] B) (x : A) :
    scalarTorsionQuotientPointsEquivOfReduced B h g x = g (Ideal.Quotient.mk _ x) :=
  (rfl)

@[simp]
theorem scalarTorsionQuotientPointsEquivOfReduced_symm_apply_mk [IsReduced B]
    (h : scalarTorsionIdeal R A ≤ nilradical A) (f : A →ₐ[R] B) (x : A) :
    (scalarTorsionQuotientPointsEquivOfReduced B h).symm f (Ideal.Quotient.mk _ x) = f x :=
  (rfl)

end Reduced

end TauCeti
