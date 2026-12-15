/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.RingTheory.Ideal.Maps

/-!
# Continuous linear maps into rings acting on modules

Let `F : E →L[R] A` be a family of operators on `M` and `I` an ideal of `R` killing `M`.
If the annihilator of `M` in `A` is closed, then `F x` acts by zero for every `x` in the
closure of `I • E`. This permits descent to parameter fibers without a topology on `M`.
This is a closed-annihilator analogue of Tau Ceti's `LinearMap.map_eq_zero_of_mem_ker_smul_top`.
The underlying ideal-multiple results are Mathlib's `Submodule.smul_top_le_comap_smul_top`
and `Submodule.le_annihilator_iff`.
-/

public section

namespace ContinuousLinearMap

/-- A continuous linear map sends the closed span of multiples by an ideal annihilating `M`
into the annihilator of `M` in the target ring, provided that annihilator is closed. -/
theorem apply_mem_annihilator_of_mem_closure_smul_top
    {R A E M : Type*} [Semiring R] [Semiring A] [Module R A]
    [AddCommMonoid E] [Module R E] [TopologicalSpace E] [TopologicalSpace A]
    [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
    (F : E →L[R] A) {I : Ideal R} (hI : I ≤ Module.annihilator R M)
    (hM : IsClosed (Module.annihilator A M : Set A)) {x : E}
    (hx : x ∈ closure ↑(I • (⊤ : Submodule R E))) : F x ∈ Module.annihilator A M := by
  have hMaps : Set.MapsTo F ↑(I • (⊤ : Submodule R E)) ↑(Module.annihilator A M) := by
    intro y hy
    apply Module.mem_annihilator.mpr
    intro m
    have hzero : I • (⊤ : Submodule R M) = ⊥ := by
      rwa [← Submodule.le_annihilator_iff, Submodule.annihilator_top]
    have hm := Submodule.smul_top_le_comap_smul_top I (F.toLinearMap.smulRight m) hy
    simpa only [Submodule.mem_comap, hzero, Submodule.mem_bot, LinearMap.smulRight_apply,
      coe_coe] using hm
  exact hMaps.closure_left F.continuous hM hx

end ContinuousLinearMap
