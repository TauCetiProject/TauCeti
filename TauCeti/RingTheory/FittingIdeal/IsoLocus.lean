/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IsTensorProduct
public import TauCeti.RingTheory.FittingIdeal.Basic

import TauCeti.LinearAlgebra.Dual.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.RingTheory.FittingIdeal.BaseChange

/-!
# The ideal of the isomorphism locus of a map of finite projective modules

Let `f : M → N` be a linear map between finite projective modules over a commutative ring `R`. The
primes of `R` at which `f` is an isomorphism form an open subset of `Spec R`. This file describes
this open by an ideal whose formation commutes with every base change `R → S`: the scalar extension
`f_S : S ⊗ M → S ⊗ N` is bijective exactly when the ideal extends to the unit ideal of `S`, that is,
when `Spec S → Spec R` factors through the open.

The cokernel of `f` commutes with base change, so its zeroth Fitting ideal describes the locus where
`f` is surjective. The kernel does not commute with base change. Instead, `f_S` is injective with
projective cokernel exactly when its dual is surjective, and duals of finite projective modules do
commute with base change. So the ideal is the product of the zeroth Fitting ideals of the cokernels
of `f` and of its dual.

The set of primes at which a linear map is an isomorphism, without finiteness hypotheses, is
`LinearMap.isoLocus`.

## Main definitions

* `LinearMap.isoIdeal f`: the product of the zeroth Fitting ideals of the cokernels of `f` and of
  its dual.

## Main results

* `LinearMap.bijective_iff_surjective_and_dualMap_surjective`: a map out of a projective module is
  bijective exactly when it and its dual are surjective.
* `LinearMap.isoIdeal_eq_top_iff`, `LinearMap.map_isoIdeal_eq_top_iff`: the ideal, respectively its
  extension to `S`, is the unit ideal exactly when `f`, respectively `f_S`, is bijective.
* `IsBaseChange.bijective_iff_map_isoIdeal_eq_top`: the same criterion for a map `f'` that is the
  base change of `f` for given base changes of `M` and `N`.

## References

* [Stacks Project, Tag 07ZA](https://stacks.math.columbia.edu/tag/07ZA), for the base change of
  Fitting ideals.
-/

public section

open Module TensorProduct

namespace LinearMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- A linear map out of a projective module is bijective exactly when it and its dual are
surjective. -/
theorem bijective_iff_surjective_and_dualMap_surjective [Projective R M]
    (f : M →ₗ[R] N) :
    Function.Bijective f ↔ Function.Surjective f ∧ Function.Surjective f.dualMap := by
  refine ⟨fun h ↦ ⟨h.2, (LinearEquiv.ofBijective f h).dualMap.surjective⟩,
    fun ⟨h, h'⟩ ↦ ⟨(injective_iff_map_eq_zero f).2 fun m hm ↦ ?_, h⟩⟩
  refine (forall_dual_apply_eq_zero_iff R m).1 fun φ ↦ ?_
  obtain ⟨ψ, rfl⟩ := h' φ
  rw [dualMap_apply, hm, map_zero]

section Finite

variable [Module.Finite R M] [Projective R M] [Module.Finite R N] [Projective R N]

/-- The ideal of the **isomorphism locus** of a map `f : M → N` of finite projective modules: the
product of the zeroth Fitting ideals of the cokernels of `f` and of its dual. The scalar extension
of `f` to an algebra `S` is bijective exactly when this ideal extends to the unit ideal of `S`
(`LinearMap.map_isoIdeal_eq_top_iff`). -/
noncomputable def isoIdeal (f : M →ₗ[R] N) : Ideal R :=
  TauCeti.fittingIdeal R (N ⧸ range f) 0 * TauCeti.fittingIdeal R (Dual R M ⧸ range f.dualMap) 0

omit [Projective R N] in
/-- The ideal of the isomorphism locus is the product of the two Fitting ideals of cokernels. -/
theorem isoIdeal_def (f : M →ₗ[R] N) :
    f.isoIdeal = TauCeti.fittingIdeal R (N ⧸ range f) 0 *
      TauCeti.fittingIdeal R (Dual R M ⧸ range f.dualMap) 0 :=
  (rfl)

/-- The scalar extension of a linear map with finite target is surjective exactly when the zeroth
Fitting ideal of its cokernel extends to the unit ideal. -/
theorem baseChange_surjective_iff_fittingIdeal_map_eq_top {M N : Type*} [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] [Module.Finite R N] (f : M →ₗ[R] N)
    (S : Type*) [CommRing S] [Algebra R S] :
    Function.Surjective (f.baseChange S) ↔
      (TauCeti.fittingIdeal R (N ⧸ range f) 0).map (algebraMap R S) = ⊤ := by
  rw [TauCeti.fittingIdeal_zero_map_eq_top_iff,
    (f.cokernelBaseChangeEquiv (S := S)).toEquiv.subsingleton_congr,
    Submodule.Quotient.subsingleton_iff, range_eq_top]

/-- **The isomorphism locus is open.** The scalar extension of a map of finite projective modules to
`S` is bijective exactly when the ideal of its isomorphism locus extends to the unit ideal of
`S`. -/
theorem map_isoIdeal_eq_top_iff (f : M →ₗ[R] N) (S : Type*) [CommRing S] [Algebra R S] :
    f.isoIdeal.map (algebraMap R S) = ⊤ ↔ Function.Bijective (f.baseChange S) := by
  have hdual : Function.Surjective (f.baseChange S).dualMap ↔
      Function.Surjective (f.dualMap.baseChange S) := by
    rw [← range_eq_top, ← range_eq_top, ← f.map_range_baseChange_dualMap_eq,
      ← TauCeti.Module.Dual.baseChangeEvaluationEquiv_toLinearMap]
    exact Submodule.map_eq_top_iff
  rw [bijective_iff_surjective_and_dualMap_surjective, hdual,
    baseChange_surjective_iff_fittingIdeal_map_eq_top,
    baseChange_surjective_iff_fittingIdeal_map_eq_top, isoIdeal_def, Ideal.map_mul,
    ← Ideal.isUnit_iff, IsUnit.mul_iff, Ideal.isUnit_iff, Ideal.isUnit_iff]

omit [Projective R N] in
/-- The ideal of the isomorphism locus is the unit ideal exactly when the map is bijective. -/
@[simp]
theorem isoIdeal_eq_top_iff (f : M →ₗ[R] N) : f.isoIdeal = ⊤ ↔ Function.Bijective f := by
  rw [bijective_iff_surjective_and_dualMap_surjective, isoIdeal_def, ← Ideal.isUnit_iff,
    IsUnit.mul_iff, Ideal.isUnit_iff, Ideal.isUnit_iff, TauCeti.fittingIdeal_zero_eq_top_iff,
    TauCeti.fittingIdeal_zero_eq_top_iff, Submodule.Quotient.subsingleton_iff,
    Submodule.Quotient.subsingleton_iff, range_eq_top, range_eq_top]

end Finite

end LinearMap

/-- Let `f' : M' → N'` be the base change to `S` of a map `f : M → N` of finite projective modules,
for given base changes `i : M → M'` and `j : N → N'` of the modules. Then `f'` is bijective exactly
when the ideal of the isomorphism locus of `f` extends to the unit ideal of `S`. -/
theorem IsBaseChange.bijective_iff_map_isoIdeal_eq_top {R S M N M' N' : Type*} [CommRing R]
    [CommRing S] [Algebra R S] [AddCommGroup M] [Module R M] [Module.Finite R M] [Projective R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N] [Projective R N]
    [AddCommGroup M'] [Module R M'] [Module S M'] [IsScalarTower R S M']
    [AddCommGroup N'] [Module R N'] [Module S N'] [IsScalarTower R S N']
    {i : M →ₗ[R] M'} (hi : IsBaseChange S i) {j : N →ₗ[R] N'} (hj : IsBaseChange S j)
    {f : M →ₗ[R] N} {f' : M' →ₗ[S] N'} (h : ∀ m, f' (i m) = j (f m)) :
    Function.Bijective f' ↔ f.isoIdeal.map (algebraMap R S) = ⊤ := by
  have hcomp : f' ∘ₗ hi.equiv.toLinearMap = hj.equiv.toLinearMap ∘ₗ f.baseChange S := by
    ext m
    simp [IsBaseChange.equiv_tmul, h]
  rw [f.map_isoIdeal_eq_top_iff, ← Function.Bijective.of_comp_iff f' hi.equiv.bijective,
    ← Function.Bijective.of_comp_iff' hj.equiv.bijective]
  exact iff_of_eq (congrArg Function.Bijective (congrArg DFunLike.coe hcomp))
