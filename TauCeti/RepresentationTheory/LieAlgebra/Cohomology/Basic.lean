/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ConcreteCategory
public import TauCeti.Algebra.Lie.Cohomology.ChevalleyEilenberg

import Mathlib.Algebra.Category.ModuleCat.Kernels

/-!
# Degree-zero Lie algebra cohomology

Mathlib's `AlternatingMap.constLinearEquivOfIsEmpty` identifies the degree-zero cochains of
the Chevalley–Eilenberg complex with the coefficient module.
The equivalence `TauCeti.LieModule.Cohomology.cohomologyZeroEquiv` identifies its degree-zero
cohomology with the Lie-invariant vectors `LieModule.maxTrivSubmodule`.
-/

public section

open CategoryTheory

namespace TauCeti.LieModule.Cohomology

variable (R L M : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- The categorical degree-zero cycles are the kernel of the first differential. -/
private noncomputable def cyclesZeroIso :
    (cochainComplex R L M).cycles 0 ≅ ModuleCat.of R (LinearMap.ker (d R L M 0)) :=
  Limits.KernelFork.mapIsoOfIsLimit
    ((cochainComplex R L M).cyclesIsKernel 0 1 (by simp))
    (ModuleCat.kernelIsLimit (ModuleCat.ofHom (d R L M 0)))
    (Arrow.isoMk (Iso.refl _) (Iso.refl _) <| by
      rw [cochainComplex_d_succ]
      exact (Category.id_comp _).trans (Category.comp_id _).symm)

/-- Degree-zero Chevalley–Eilenberg cohomology with coefficients in `M` is the submodule of
`M` annihilated by `L`. -/
noncomputable def cohomologyZeroEquiv : cohomology R L M 0 ≃ₗ[R] LieModule.maxTrivSubmodule R L M :=
  let e : M ≃ₗ[R] (L [⋀^Fin 0]→ₗ[R] M) := AlternatingMap.constLinearEquivOfIsEmpty
  ((cochainComplex R L M).isoHomologyπ₀.symm ≪≫ cyclesZeroIso R L M).toLinearEquiv ≪≫ₗ
    e.symm.ofSubmodules (LinearMap.ker (d R L M 0))
      (LieModule.maxTrivSubmodule R L M).toSubmodule (by
        ext m
        rw [Submodule.mem_map_equiv, LinearMap.mem_ker, d_zero_eq_zero_iff]
        exact Iff.rfl)

/-- Under `cohomologyZeroEquiv`, the class of a degree-zero cocycle `z` corresponds to its value
on the empty tuple. -/
@[simp]
theorem coe_cohomologyZeroEquiv_homologyπ (z : (cochainComplex R L M).cycles 0) :
    (cohomologyZeroEquiv R L M ((cochainComplex R L M).homologyπ 0 z) : M) =
      DFunLike.coe (F := L [⋀^Fin 0]→ₗ[R] M) ((cochainComplex R L M).iCycles 0 z) ![] := by
  have hi : (cyclesZeroIso R L M).hom ≫ ModuleCat.ofHom (LinearMap.ker (d R L M 0)).subtype =
      (cochainComplex R L M).iCycles 0 := by
    simp only [cyclesZeroIso, Limits.KernelFork.mapIsoOfIsLimit_hom]
    exact (Limits.KernelFork.mapOfIsLimit_ι _ _ _).trans (Category.comp_id _)
  have hz : ((cyclesZeroIso R L M).hom z : L [⋀^Fin 0]→ₗ[R] M) =
      (cochainComplex R L M).iCycles 0 z :=
    congrArg (fun f : (cochainComplex R L M).cycles 0 ⟶ (cochainComplex R L M).X 0 ↦ f z) hi
  have hπ : (cochainComplex R L M).isoHomologyπ₀.inv
      ((cochainComplex R L M).homologyπ 0 z) = z :=
    (cochainComplex R L M).isoHomologyπ₀.hom_inv_id_apply z
  exact (congrArg (fun w ↦ ((cyclesZeroIso R L M).hom w : L [⋀^Fin 0]→ₗ[R] M) 0) hπ).trans
    (by rw [hz, Subsingleton.elim (0 : Fin 0 → L) ![]])

/-- Under `cohomologyZeroEquiv`, the invariant vector `m` represents the class of `z` exactly
when it is the value of `z` on the empty tuple. -/
@[simp]
theorem cohomologyZeroEquiv_symm_apply_eq_homologyπ_iff
    {m : LieModule.maxTrivSubmodule R L M} (z : (cochainComplex R L M).cycles 0) :
    (cohomologyZeroEquiv R L M).symm m = (cochainComplex R L M).homologyπ 0 z ↔
      (m : M) =
        DFunLike.coe (F := L [⋀^Fin 0]→ₗ[R] M) ((cochainComplex R L M).iCycles 0 z) ![] := by
  rw [LinearEquiv.symm_apply_eq, ← Subtype.coe_inj, coe_cohomologyZeroEquiv_homologyπ]

end TauCeti.LieModule.Cohomology
