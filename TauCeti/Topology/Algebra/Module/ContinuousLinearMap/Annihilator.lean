/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.RingTheory.Ideal.Maps
import TauCeti.Algebra.Module.LinearMap.CompHom

/-!
# Continuous linear maps into rings acting on modules

Let `F : E →L[R] A` be a family of operators on `M` and `I` an ideal of `R` killing `M`.
If the annihilator of `M` in `A` is closed, then `F x` acts by zero for every `x` in the
closure of `I • E`. This permits descent to parameter fibers without a topology on `M`.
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
  refine closure_minimal ?_ (hM.preimage F.continuous) hx
  intro y hy
  apply Module.mem_annihilator.mpr
  intro m
  -- The scalar representation acts by evaluation and its kernel is `Module.annihilator R M`.
  let f : E →ₛₗ[Module.toAddMonoidEnd R M] M :=
    { toFun z := F z • m
      map_add' z w := by rw [map_add, add_smul]
      map_smul' r z := by
        rw [map_smul, smul_assoc, AddMonoid.End.smul_def]
        exact (Module.toAddMonoidEnd_apply_apply R M r (F z • m)).symm }
  exact f.map_eq_zero_of_mem_ker_smul_top (Submodule.smul_mono_left hI hy)

end ContinuousLinearMap
