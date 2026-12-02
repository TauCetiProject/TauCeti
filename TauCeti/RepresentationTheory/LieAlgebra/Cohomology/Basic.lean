/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.Algebra.Lie.Abelian
public import TauCeti.Algebra.Lie.Cohomology.ChevalleyEilenberg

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

/-- Degree-zero Chevalley–Eilenberg cohomology with coefficients in `M` is the submodule of
`M` annihilated by `L`. -/
noncomputable def cohomologyZeroEquiv : cohomology R L M 0 ≃ₗ[R] LieModule.maxTrivSubmodule R L M :=
  let K := cochainComplex R L M
  let e : M ≃ₗ[R] (L [⋀^Fin 0]→ₗ[R] M) := AlternatingMap.constLinearEquivOfIsEmpty
  let ev : K.cycles 0 →ₗ[R] M := e.symm.toLinearMap ∘ₗ (K.iCycles 0).hom
  have hg : K.d 0 1 = ModuleCat.ofHom (d R L M 0) :=
    cochainComplex_d_succ R L M 0
  have hEval (ω : L [⋀^Fin 0]→ₗ[R] M) : e.symm ω = ω ![] :=
    congrArg ω (Subsingleton.elim _ _)
  have hker (ω : L [⋀^Fin 0]→ₗ[R] M) :
      d R L M 0 ω = 0 ↔ e.symm ω ∈ LieModule.maxTrivSubmodule R L M := by
    rw [hEval, LieModule.mem_maxTrivSubmodule]
    constructor
    · intro h x
      have hx : d R L M 0 ω ![x] = 0 := DFunLike.congr_fun h ![x]
      simpa only [d_zero_apply, Matrix.cons_val_zero] using hx
    · intro h
      ext v
      rw [d_zero_apply, zero_apply]
      exact h (v 0)
  have he (z : K.cycles 0) : ev z ∈ LieModule.maxTrivSubmodule R L M := by
    have hc := K.iCycles_d 0 1
    rw [hg] at hc
    exact (hker _).1 (congrArg (fun f : K.cycles 0 ⟶ K.X 1 ↦ f z) hc)
  let f := ev.codRestrict (LieModule.maxTrivSubmodule R L M).toSubmodule he
  have hf : Function.Bijective f := by
    refine ⟨fun z w h ↦ ?_, fun m ↦ ?_⟩
    · have hι : Function.Injective (K.iCycles 0).hom :=
        (ModuleCat.mono_iff_injective _).1 inferInstance
      exact hι (e.symm.injective (congrArg Subtype.val h))
    · have hm : (m : M) ∈ LieModule.maxTrivSubmodule R L M := m.property
      have ham : d R L M 0 (e (m : M)) = 0 :=
        (hker _).2 (by simpa only [e.symm_apply_apply] using hm)
      have hd : (K.d 0 1) (e (m : M)) = 0 :=
        (congrArg (fun a : K.X 0 ⟶ K.X 1 ↦ a (e (m : M))) hg).trans ham
      let z := K.cyclesMk (e (m : M)) 1 (by simp) hd
      refine ⟨z, Subtype.ext ?_⟩
      have hz : (K.iCycles 0).hom z = e (m : M) :=
        K.i_cyclesMk (e (m : M)) 1 (by simp) hd
      exact (congrArg e.symm hz).trans (e.symm_apply_apply _)
  K.isoHomologyπ₀.symm.toLinearEquiv ≪≫ₗ LinearEquiv.ofBijective f hf

/-- Under `cohomologyZeroEquiv`, the class of a degree-zero cocycle `z` corresponds to its value
on the empty tuple. -/
@[simp]
theorem coe_cohomologyZeroEquiv_homologyπ (z : (cochainComplex R L M).cycles 0) :
    (cohomologyZeroEquiv R L M ((cochainComplex R L M).homologyπ 0 z) : M) =
      DFunLike.coe (F := L [⋀^Fin 0]→ₗ[R] M) ((cochainComplex R L M).iCycles 0 z) ![] := by
  let eval (w : (cochainComplex R L M).cycles 0) : (Fin 0 → L) → M :=
    DFunLike.coe (F := L [⋀^Fin 0]→ₗ[R] M) ((cochainComplex R L M).iCycles 0 w)
  have hπ : (cochainComplex R L M).isoHomologyπ₀.inv
      ((cochainComplex R L M).homologyπ 0 z) = z :=
    (cochainComplex R L M).isoHomologyπ₀.hom_inv_id_apply z
  exact (congrArg (fun w ↦ eval w 0) hπ).trans (congrArg (eval z) (Subsingleton.elim 0 ![]))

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
