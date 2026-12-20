/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.SimpleModule.Basic
import TauCeti.Algebra.Module.Equiv.Basic
import TauCeti.LinearAlgebra.Projection.ProdEquiv

/-!
# Two criteria for a module to be semisimple

The first criterion compares annihilators. If a module `M` over a ring `R` is semisimple and
finitely generated over `Module.End R M`, then every module whose annihilator contains the
annihilator of `M` is semisimple.

The second criterion uses direct sums. Let `M` be a module over a `k`-algebra, with `M`
finite-dimensional over `k`. If `M` is isomorphic to `U × (M ⧸ U)` for every submodule `U`, then
`M` is semisimple.

## Main results

* `IsSemisimpleModule.of_annihilator_le`: if `M` is semisimple and finitely generated over its
  endomorphism ring, then every module annihilated by the annihilator of `M` is semisimple. For
  instance, `M` can be finite-dimensional over a field that acts by endomorphisms.
* `IsSemisimpleModule.of_forall_nonempty_linearEquiv_prod_quotient`: if a finite-dimensional module
  `M` is isomorphic to `U × (M ⧸ U)` for every submodule `U`, then `M` is semisimple.
-/

public section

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
  have hle (n : N) : LinearMap.ker f ≤ LinearMap.ker (LinearMap.toSpanSingleton R N n) :=
    fun r hr ↦ Module.mem_annihilator.mp (h (hf hr)) n
  have : IsSemisimpleModule R (R ⧸ LinearMap.ker f) :=
    .congr f.quotKerEquivRange
  refine isSemisimpleModule_of_isSemisimpleModule_submodule'
    (p := fun n ↦ LinearMap.range ((LinearMap.ker f).liftQ _ (hle n)))
    (fun _ ↦ .range _)
    (eq_top_iff.mpr fun n _ ↦ Submodule.mem_iSup_of_mem n ⟨Submodule.Quotient.mk 1, ?_⟩)
  simp

/-- A finite-dimensional module is semisimple if it is isomorphic to `U × (M ⧸ U)` for every
submodule `U`. -/
theorem IsSemisimpleModule.of_forall_nonempty_linearEquiv_prod_quotient (k : Type*) {A M : Type*}
    [Field k] [Ring A] [Algebra k A] [AddCommGroup M] [Module k M] [Module A M]
    [IsScalarTower k A M] [FiniteDimensional k M]
    (h : ∀ U : Submodule A M, Nonempty (M ≃ₗ[A] U × (M ⧸ U))) : IsSemisimpleModule A M where
  exists_isCompl U := U.exists_isCompl_of_linearEquiv_prod_quotient k (h U).some
