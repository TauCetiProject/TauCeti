/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.SimpleModule.Basic
import TauCeti.LinearAlgebra.Projection.ProdEquiv

/-!
# Criteria for a module to be semisimple

The first two criteria use annihilators. If `I` is a left ideal of a ring `R` such that `R ⧸ I` is
semisimple, then every module killed by `I` is semisimple. If a module `M` over `R` is semisimple
and finitely generated over `Module.End R M`, then every module whose annihilator contains the
annihilator of `M` is semisimple.

The third criterion uses direct sums. Let `M` be a module over a `k`-algebra, with `M`
finite-dimensional over `k`. If `M` is isomorphic to `U × (M ⧸ U)` for every submodule `U`, then
`M` is semisimple.

## Main results

* `IsSemisimpleModule.of_le_annihilator`: if `R ⧸ I` is semisimple for a left ideal `I`, then every
  module killed by `I` is semisimple.
* `IsSemisimpleModule.of_annihilator_le`: if `M` is semisimple and finitely generated over its
  endomorphism ring, then every module annihilated by the annihilator of `M` is semisimple. For
  instance, `M` can be finite-dimensional over a field that acts by endomorphisms.
* `IsSemisimpleModule.of_forall_nonempty_linearEquiv_prod_quotient`: if a finite-dimensional module
  `M` is isomorphic to `U × (M ⧸ U)` for every submodule `U`, then `M` is semisimple.
-/

public section

/-- If `I` is a left ideal such that `R ⧸ I` is semisimple, then every module killed by `I` is
semisimple. -/
theorem IsSemisimpleModule.of_le_annihilator {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (I : Ideal R) [IsSemisimpleModule R (R ⧸ I)] (h : I ≤ Module.annihilator R M) :
    IsSemisimpleModule R M := by
  -- each cyclic submodule is a quotient of `R ⧸ I`, and these submodules generate `M`
  have hle (m : M) : I ≤ LinearMap.ker (LinearMap.toSpanSingleton R M m) :=
    fun _ hr ↦ Module.mem_annihilator.mp (h hr) m
  refine isSemisimpleModule_of_isSemisimpleModule_submodule'
    (p := fun m ↦ LinearMap.range (I.liftQ _ (hle m))) (fun _ ↦ .range _)
    (eq_top_iff.mpr fun m _ ↦ Submodule.mem_iSup_of_mem m ⟨Submodule.Quotient.mk 1, ?_⟩)
  simp

/-- Semisimplicity passes to every module that is killed by the annihilator of a semisimple module
`M`, when `M` is finitely generated over its endomorphism ring. -/
theorem IsSemisimpleModule.of_annihilator_le {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite (Module.End R M) M] [IsSemisimpleModule R M]
    (h : Module.annihilator R M ≤ Module.annihilator R N) : IsSemisimpleModule R N := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := Module.End R M) (M := M)
  let f : R →ₗ[R] (s → M) := LinearMap.pi fun x ↦ LinearMap.toSpanSingleton R M x
  have hf : LinearMap.ker f ≤ Module.annihilator R M := fun r hr ↦ by
    have h0 : Module.toModuleEnd (Module.End R M) M r = 0 :=
      LinearMap.ext_on hs fun x hx ↦ congrFun (LinearMap.mem_ker.mp hr) ⟨x, hx⟩
    exact Module.mem_annihilator.mpr (LinearMap.congr_fun h0)
  have : IsSemisimpleModule R (R ⧸ LinearMap.ker f) :=
    .congr f.quotKerEquivRange
  exact .of_le_annihilator (LinearMap.ker f) (hf.trans h)

/-- A finite-dimensional module is semisimple if it is isomorphic to `U × (M ⧸ U)` for every
submodule `U`. -/
theorem IsSemisimpleModule.of_forall_nonempty_linearEquiv_prod_quotient (k : Type*) {A M : Type*}
    [Field k] [Ring A] [Algebra k A] [AddCommGroup M] [Module k M] [Module A M]
    [IsScalarTower k A M] [FiniteDimensional k M]
    (h : ∀ U : Submodule A M, Nonempty (M ≃ₗ[A] U × (M ⧸ U))) : IsSemisimpleModule A M where
  exists_isCompl U := U.exists_isCompl_of_linearEquiv_prod_quotient k (h U).some
