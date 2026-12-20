/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import TauCeti.Algebra.Module.Equiv.Basic
import TauCeti.LinearAlgebra.Exact
import TauCeti.LinearAlgebra.LinearMap.Comp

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
* `Submodule.exists_isCompl_of_linearEquiv_prod_quotient`: if a finite-dimensional module `M` is
  isomorphic to `U × (M ⧸ U)` by any isomorphism, then `U` has a complement.
* `IsSemisimpleModule.of_forall_nonempty_linearEquiv_prod_quotient`: if such an isomorphism exists
  for every `U`, then `M` is semisimple.

## References

* T. Miyata, *Note on direct summands of modules*, J. Math. Kyoto Univ. 7 (1967), 65–69, for the
  splitting result in the case of finitely generated modules over a Noetherian algebra.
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
    .of_injective f.quotKerEquivRange.toLinearMap f.quotKerEquivRange.injective
  refine isSemisimpleModule_of_isSemisimpleModule_submodule'
    (p := fun n ↦ LinearMap.range ((LinearMap.ker f).liftQ _ (hle n)))
    (fun n ↦ .of_surjective _ (LinearMap.surjective_rangeRestrict _))
    (eq_top_iff.mpr fun n _ ↦ Submodule.mem_iSup_of_mem n ⟨Submodule.Quotient.mk 1, ?_⟩)
  simp

/-- A submodule `U` of a finite-dimensional module `M` has a complement as soon as `M` is
isomorphic to `U × (M ⧸ U)`. The isomorphism need not be compatible with the inclusion of `U` and
the projection to `M ⧸ U`. -/
theorem Submodule.exists_isCompl_of_linearEquiv_prod_quotient (k : Type*) {A M : Type*} [Field k]
    [Ring A] [Algebra k A] [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    [FiniteDimensional k M] (U : Submodule A M) (e : M ≃ₗ[A] U × (M ⧸ U)) :
    ∃ C : Submodule A M, IsCompl U C := by
  -- Counting dimensions, every endomorphism of `M ⧸ U` lifts to a map `M ⧸ U → M`.
  let Q := M ⧸ U
  have : Module.Finite k Q := .quotient k U
  have : Module.Finite k U := .of_injective (U.subtype.restrictScalars k) U.subtype_injective
  let i : (Q →ₗ[A] U) →ₗ[k] (Q →ₗ[A] M) := LinearMap.compRight k U.subtype
  let p : (Q →ₗ[A] M) →ₗ[k] (Q →ₗ[A] Q) := LinearMap.compRight k U.mkQ
  have hker : LinearMap.ker p ≤ LinearMap.range i :=
    ((LinearMap.exact_subtype_mkQ U).compRight_of_injective (T := k) Q
      U.subtype_injective).linearMap_ker_eq.le
  have h1 : Module.finrank k ((Q →ₗ[A] U) × (Q →ₗ[A] Q)) = Module.finrank k (Q →ₗ[A] M) :=
    ((LinearMap.prodEquiv k).trans (LinearEquiv.homCongrRight k (S := Q) e.symm)).finrank_eq
  have h2 := p.finrank_range_add_finrank_ker
  have h3 := (Submodule.finrank_mono hker).trans i.finrank_range_le
  rw [Module.finrank_prod] at h1
  have htop : LinearMap.range p = ⊤ := Submodule.eq_top_of_finrank_eq
    (le_antisymm (Submodule.finrank_le _) (by omega))
  obtain ⟨s, hs⟩ := LinearMap.range_eq_top.mp htop LinearMap.id
  have hs' : Function.LeftInverse U.mkQ s := fun q ↦ by
    simpa only [p, LinearMap.compRight_apply, LinearMap.comp_apply, LinearMap.id_apply] using
      LinearMap.congr_fun hs q
  have hc := (LinearMap.isCompl_range_ker_of_leftInverse (f := s) (g := U.mkQ) hs').symm
  rw [Submodule.ker_mkQ] at hc
  exact ⟨LinearMap.range s, hc⟩

/-- A finite-dimensional module is semisimple if it is isomorphic to `U × (M ⧸ U)` for every
submodule `U`. -/
theorem IsSemisimpleModule.of_forall_nonempty_linearEquiv_prod_quotient (k : Type*) {A M : Type*}
    [Field k] [Ring A] [Algebra k A] [AddCommGroup M] [Module k M] [Module A M]
    [IsScalarTower k A M] [FiniteDimensional k M]
    (h : ∀ U : Submodule A M, Nonempty (M ≃ₗ[A] U × (M ⧸ U))) : IsSemisimpleModule A M where
  exists_isCompl U := U.exists_isCompl_of_linearEquiv_prod_quotient k (h U).some
