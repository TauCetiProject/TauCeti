/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import Mathlib.CategoryTheory.ObjectProperty.Kernels
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module

/-!
# Derived complete objects of the module category

For any ideal of a commutative ring, the telescope criterion gives a property of objects
of the module category that is closed under kernels, cokernels and extensions.

## Main results

* `TauCeti.derivedCompleteModules` and `TauCeti.derivedCompleteModules_iff` give the
  object property and its membership criterion.
* `TauCeti.derivedCompleteModules_weakSerre` collects the instances for zero, kernels,
  cokernels and extensions. The property is also invariant under isomorphisms.

## References

* The Stacks Project Authors, *The Stacks Project*, More on Algebra, Lemmas 15.93.1
  and 15.93.6 (1), Tags 091P and 091U.
* The module results `IsDerivedComplete.ker`, `IsDerivedComplete.quotient_range`
  and `IsDerivedComplete.of_exact` in `DerivedComplete.Module`.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti

universe u v

variable {R : Type u} [CommRing R] (I : Ideal R)

/-- The objects of `ModuleCat R` that are derived complete for `I`. -/
def derivedCompleteModules : ObjectProperty (ModuleCat.{v} R) :=
  fun M ↦ IsDerivedComplete I M

/-- Membership means derived completeness of the underlying module. -/
@[simp]
theorem derivedCompleteModules_iff (M : ModuleCat.{v} R) :
    derivedCompleteModules I M ↔ IsDerivedComplete I M :=
  Iff.rfl

/-- Derived completeness is invariant under isomorphisms of modules. -/
instance derivedCompleteModules_isClosedUnderIsomorphisms :
    (derivedCompleteModules.{u, v} I).IsClosedUnderIsomorphisms where
  of_iso e h := (derivedCompleteModules_iff I _).mpr
    (((derivedCompleteModules_iff I _).mp h).of_linearEquiv e.toLinearEquiv)

/-- The zero module is derived complete for every ideal. -/
instance derivedCompleteModules_containsZero :
    (derivedCompleteModules.{u, v} I).ContainsZero where
  exists_zero := by
    let Z := ModuleCat.of R PUnit.{v + 1}
    refine ⟨Z, ModuleCat.isZero_of_subsingleton Z, (derivedCompleteModules_iff I Z).mpr ?_⟩
    exact ((isDerivedComplete_top_iff (R := R) (M := Z)).mpr
      inferInstance).of_le le_top

/-- Kernels of morphisms between derived complete modules are derived complete. -/
instance derivedCompleteModules_isClosedUnderKernels :
    (derivedCompleteModules.{u, v} I).IsClosedUnderKernels where
  kernels_le := by
    rintro _ ⟨f, s, hs, hM, hN⟩
    have h := ((derivedCompleteModules_iff I _).mp hM).ker
      ((derivedCompleteModules_iff I _).mp hN) f.hom
    exact (derivedCompleteModules_iff I _).mpr (h.of_linearEquiv
      ((ModuleCat.kernelIsoKer f).symm ≪≫ limit.isoLimitCone ⟨s, hs⟩).toLinearEquiv)

/-- Cokernels of morphisms between derived complete modules are derived complete. -/
instance derivedCompleteModules_isClosedUnderCokernels :
    (derivedCompleteModules.{u, v} I).IsClosedUnderCokernels where
  cokernels_le := by
    rintro _ ⟨f, s, hs, hM, hN⟩
    have h := ((derivedCompleteModules_iff I _).mp hM).quotient_range
      ((derivedCompleteModules_iff I _).mp hN) f.hom
    exact (derivedCompleteModules_iff I _).mpr (h.of_linearEquiv
      ((ModuleCat.cokernelIsoRangeQuotient f).symm ≪≫
        colimit.isoColimitCocone ⟨s, hs⟩).toLinearEquiv)

/-- In a short exact sequence with derived complete ends, the middle term is derived complete. -/
instance derivedCompleteModules_isClosedUnderExtensions :
    (derivedCompleteModules.{u, v} I).IsClosedUnderExtensions where
  prop_X₂_of_shortExact {S} hS h₁ h₃ := by
    have := hS.mono_f
    have := hS.epi_g
    exact (derivedCompleteModules_iff I _).mpr (IsDerivedComplete.of_exact
      ((ModuleCat.mono_iff_injective S.f).mp inferInstance)
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact)
      ((ModuleCat.epi_iff_surjective S.g).mp inferInstance)
      ((derivedCompleteModules_iff I _).mp h₁) ((derivedCompleteModules_iff I _).mp h₃))

/-- Derived complete modules contain zero and are closed under kernels, cokernels and extensions. -/
theorem derivedCompleteModules_weakSerre :
    (derivedCompleteModules.{u, v} I).ContainsZero ∧
    (derivedCompleteModules.{u, v} I).IsClosedUnderKernels ∧
    (derivedCompleteModules.{u, v} I).IsClosedUnderCokernels ∧
    (derivedCompleteModules.{u, v} I).IsClosedUnderExtensions :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

end TauCeti

