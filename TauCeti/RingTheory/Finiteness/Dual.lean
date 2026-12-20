/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Noetherian.Defs
public import TauCeti.LinearAlgebra.Dual.DoubleDual

import TauCeti.LinearAlgebra.Dual.Submodule

/-!
# Linear-functional criterion for finite generation over a Noetherian domain

Let `R` be a Noetherian integral domain with fraction field `K` and let `V` be a finite-dimensional
`K`-vector space. An `R`-submodule `N ⊆ V` is finitely generated if and only if its algebraic dual
`Module.Dual R N` separates nonzero elements of `N`, equivalently the canonical evaluation map
`Module.Dual.eval R N` into the double dual is injective ([bosch-guntzer-remmert], §4.1,
Proposition 4).

The submodule statements are `Submodule.fg_iff_forall_exists_dual_submodule_ne_zero` (in
`TauCeti.LinearAlgebra.Dual.Submodule`) rewritten through
`TauCeti.Module.Dual.injective_eval_iff`; this file adds the forms for modules embedding into
`V` and for integral closures.

In particular, the integral closure `C` of a Noetherian domain `R` in a module-finite `K`-algebra
`L` is a finite `R`-module if and only if `Module.Dual.eval R C` is injective.

## Main results

* `Submodule.fg_of_forall_exists_dual_ne_zero`: over a Noetherian domain `R` with fraction field
  `K`, an `R`-submodule of a finite-dimensional `K`-vector space whose `R`-dual separates points is
  finitely generated.
* `Submodule.fg_iff_injective_dual_eval` and `Submodule.finite_iff_injective_dual_eval`: the
  resulting equivalence for submodules.
* `LinearMap.finite_iff_injective_dual_eval_of_injective` and
  `Module.Finite.of_injective_of_forall_exists_dual_ne_zero`: the corresponding statements for an
  `R`-module admitting an injective `R`-linear map into a finite-dimensional `K`-vector space.
* `TauCeti.IsIntegralClosure.finite_iff_injective_dual_eval`: characterization of finiteness of an
  integral closure in a module-finite `K`-algebra.

## References

* [Bosch, Güntzer, Remmert, *Non-Archimedean Analysis*][bosch-guntzer-remmert], §4.1, Proposition 4.
-/

public section

section Noetherian

variable {R : Type*} [CommRing R] [IsNoetherianRing R] (K : Type*) [Field K]
  [Algebra R K] [IsFractionRing R K] {V : Type*} [AddCommGroup V] [Module K V] [Module R V]
  [IsScalarTower R K V] [FiniteDimensional K V]
include K

/-- **Linear-functional finiteness criterion** ([bosch-guntzer-remmert], §4.1, Proposition 4).
Let `R` be a Noetherian domain with fraction field `K` and `V` a finite-dimensional `K`-vector
space. An `R`-submodule `N ⊆ V` whose `R`-linear dual separates nonzero elements is finitely
generated. -/
theorem Submodule.fg_of_forall_exists_dual_ne_zero {N : Submodule R V}
    (hsep : ∀ x : N, x ≠ 0 → ∃ φ : Module.Dual R N, φ x ≠ 0) : N.FG :=
  (Submodule.fg_iff_forall_exists_dual_submodule_ne_zero K N).mpr hsep

/-- Over a Noetherian domain `R` with fraction field `K`, an `R`-submodule `N` of a
finite-dimensional `K`-vector space is finitely generated if and only if `Module.Dual.eval R N` is
injective. -/
theorem Submodule.fg_iff_injective_dual_eval {N : Submodule R V} :
    N.FG ↔ Function.Injective (Module.Dual.eval R N) :=
  (Submodule.fg_iff_forall_exists_dual_submodule_ne_zero K N).trans
    TauCeti.Module.Dual.injective_eval_iff.symm

/-- Over a Noetherian domain `R` with fraction field `K`, an `R`-submodule `N` of a
finite-dimensional `K`-vector space is a finite `R`-module if and only if `Module.Dual.eval R N` is
injective. -/
theorem Submodule.finite_iff_injective_dual_eval {N : Submodule R V} :
    Module.Finite R N ↔ Function.Injective (Module.Dual.eval R N) := by
  rw [Module.Finite.iff_fg, Submodule.fg_iff_injective_dual_eval K]

/-- For an `R`-module `M` admitting an injective `R`-linear map into a finite-dimensional vector
space over `K = Frac(R)` (`R` a Noetherian domain), `M` is finite over `R` if and only if
`Module.Dual.eval R M` is injective. -/
theorem LinearMap.finite_iff_injective_dual_eval_of_injective {M : Type*} [AddCommGroup M]
    [Module R M] {f : M →ₗ[R] V} (hf : Function.Injective f) :
    Module.Finite R M ↔ Function.Injective (Module.Dual.eval R M) := by
  let e : M ≃ₗ[R] LinearMap.range f := LinearEquiv.ofInjective f hf
  rw [Module.Finite.equiv_iff e, Submodule.finite_iff_injective_dual_eval K,
    TauCeti.Module.Dual.injective_eval_iff, TauCeti.Module.Dual.injective_eval_iff]
  exact ⟨fun h x hx ↦ let ⟨φ, hφ⟩ := h (e x) ((map_ne_zero_iff e e.injective).mpr hx)
      ⟨φ.comp e.toLinearMap, hφ⟩,
    fun h y hy ↦ let ⟨φ, hφ⟩ := h (e.symm y) ((map_ne_zero_iff e.symm e.symm.injective).mpr hy)
      ⟨φ.comp e.symm.toLinearMap, hφ⟩⟩

/-- If `M` embeds `R`-linearly into a finite-dimensional vector space over `K = Frac(R)` (`R` a
Noetherian domain) and `Module.Dual R M` separates nonzero points of `M`, then `M` is a finite
`R`-module ([bosch-guntzer-remmert], §4.1, Proposition 4). -/
theorem Module.Finite.of_injective_of_forall_exists_dual_ne_zero {M : Type*} [AddCommGroup M]
    [Module R M] {f : M →ₗ[R] V} (hf : Function.Injective f)
    (hsep : ∀ x : M, x ≠ 0 → ∃ φ : Module.Dual R M, φ x ≠ 0) :
    Module.Finite R M :=
  (f.finite_iff_injective_dual_eval_of_injective K hf).mpr
    (TauCeti.Module.Dual.injective_eval_iff.mpr hsep)

end Noetherian

namespace TauCeti.IsIntegralClosure

/-- Let `R` be a Noetherian domain with fraction field `K`, `L` a module-finite `K`-algebra, and
`C` an integral closure of `R` in `L`. Then `C` is a finite `R`-module if and only if
`Module.Dual.eval R C` is injective. -/
theorem finite_iff_injective_dual_eval (R : Type*) (K : Type*) (L : Type*) (C : Type*)
    [CommRing R] [IsNoetherianRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    [CommRing L] [Algebra R L] [Algebra K L] [IsScalarTower R K L] [Module.Finite K L]
    [CommRing C] [Algebra R C] [Algebra C L] [IsScalarTower R C L] [IsIntegralClosure C R L] :
    Module.Finite R C ↔ Function.Injective (Module.Dual.eval R C) :=
  (IsScalarTower.toAlgHom R C L).toLinearMap.finite_iff_injective_dual_eval_of_injective K
    (IsIntegralClosure.algebraMap_injective C R L)

end TauCeti.IsIntegralClosure
