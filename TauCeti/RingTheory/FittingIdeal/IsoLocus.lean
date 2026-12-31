/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Projective
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.TensorProduct.Finite
public import TauCeti.RingTheory.FittingIdeal.Basic
public import TauCeti.RingTheory.Spectrum.Prime.IsomorphismLocus

import TauCeti.LinearAlgebra.Dual.BaseChange
import TauCeti.LinearAlgebra.Dual.Transpose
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

The set of primes at which `f` is an isomorphism, which is defined without finiteness hypotheses, is
`LinearMap.isoLocus`. Here it is the complement of the zero locus of the ideal.

## Main definitions

* `LinearMap.isoIdeal f`: the product of the zeroth Fitting ideals of the cokernels of `f` and of
  its dual.

## Main results

* `LinearMap.isoIdeal_baseChange`: the ideal commutes with every base change.
* `LinearMap.isoIdeal_eq_top_iff`, `LinearMap.map_isoIdeal_eq_top_iff`: the ideal, respectively its
  extension to `S`, is the unit ideal exactly when `f`, respectively `f_S`, is bijective.
* `IsBaseChange.bijective_iff_map_isoIdeal_eq_top`: the same criterion for a map `f'` that is the
  base change of `f` for given base changes of `M` and `N`.
* `LinearMap.isoLocus_eq_compl_zeroLocus_isoIdeal`: the set `LinearMap.isoLocus` of primes is the
  complement of the zero locus of the ideal.

## References

* [Stacks Project, Tag 07ZA](https://stacks.math.columbia.edu/tag/07ZA), for the base change of
  Fitting ideals.
-/

public section

open Module TensorProduct

namespace LinearMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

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

/-- The ideal of the isomorphism locus commutes with every base change. -/
@[simp]
theorem isoIdeal_baseChange (f : M →ₗ[R] N) (S : Type*) [CommRing S] [Algebra R S] :
    (f.baseChange S).isoIdeal = f.isoIdeal.map (algebraMap R S) := by
  -- The dual of `f_S` is the scalar extension of the dual of `f`, so their cokernels agree.
  have e : (S ⊗[R] Dual R M ⧸ range (f.dualMap.baseChange S)) ≃ₗ[S]
      Dual S (S ⊗[R] M) ⧸ range (f.baseChange S).dualMap :=
    Submodule.Quotient.equiv _ _ TauCeti.Module.Dual.baseChangeEvaluationEquiv <| by
      rw [TauCeti.Module.Dual.baseChangeEvaluationEquiv_toLinearMap,
        map_range_baseChange_dualMap_eq]
  rw [isoIdeal_def, isoIdeal_def, Ideal.map_mul, ← TauCeti.fittingIdeal_baseChange,
    ← TauCeti.fittingIdeal_baseChange,
    TauCeti.fittingIdeal_congr (f.cokernelBaseChangeEquiv (S := S)),
    TauCeti.fittingIdeal_congr ((f.dualMap.cokernelBaseChangeEquiv (S := S)).trans e)]

omit [Projective R N] in
/-- The ideal of the isomorphism locus is the unit ideal exactly when the map is bijective. -/
@[simp]
theorem isoIdeal_eq_top_iff (f : M →ₗ[R] N) : f.isoIdeal = ⊤ ↔ Function.Bijective f := by
  simp only [isoIdeal_def, ← Ideal.isUnit_iff, IsUnit.mul_iff]
  simp only [Ideal.isUnit_iff, TauCeti.fittingIdeal_zero_eq_top_iff,
    Submodule.Quotient.subsingleton_iff, range_eq_top,
    bijective_iff_surjective_and_dualMap_surjective]

/-- **The isomorphism locus is open.** The scalar extension of a map of finite projective modules to
`S` is bijective exactly when the ideal of its isomorphism locus extends to the unit ideal of
`S`. -/
@[simp]
theorem map_isoIdeal_eq_top_iff (f : M →ₗ[R] N) (S : Type*) [CommRing S] [Algebra R S] :
    f.isoIdeal.map (algebraMap R S) = ⊤ ↔ Function.Bijective (f.baseChange S) := by
  rw [← isoIdeal_baseChange, isoIdeal_eq_top_iff]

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

/-- The set of primes at which a map of finite projective modules is an isomorphism is the
complement of the zero locus of the ideal of its isomorphism locus. -/
theorem LinearMap.isoLocus_eq_compl_zeroLocus_isoIdeal {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Projective R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N] [Projective R N] (f : M →ₗ[R] N) :
    f.isoLocus = (PrimeSpectrum.zeroLocus (f.isoIdeal : Set R))ᶜ := by
  ext p
  have hM := LocalizedModule.isBaseChange p.asIdeal.primeCompl M
  have hN := LocalizedModule.isBaseChange p.asIdeal.primeCompl N
  have hmap : f.isoIdeal.map (algebraMap R (Localization p.asIdeal.primeCompl)) ≠ ⊤ ↔
      (f.isoIdeal : Set R) ⊆ p.asIdeal :=
    (IsLocalization.map_algebraMap_ne_top_iff_disjoint p.asIdeal.primeCompl _ _).trans
      Set.disjoint_compl_left_iff_subset
  rw [mem_isoLocus, hM.bijective_iff_map_isoIdeal_eq_top hN (f := f) fun m ↦ by simp,
    Set.mem_compl_iff, PrimeSpectrum.mem_zeroLocus]
  exact not_ne_iff.symm.trans hmap.not
