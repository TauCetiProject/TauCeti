/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Lattice
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import TauCeti.RingTheory.LaurentSeries.Module.ScalarAction
import TauCeti.Topology.Algebra.Module.Finite

/-!
# The standard topology of a module over Laurent series

Let `R` be a ring. The submodules `Xᵃ R⟦X⟧` form a basis of neighbourhoods of zero for a ring
topology on `R⸨X⸩`, `TauCeti.LaurentSeries.latticeTopology R`, in which `R` is discrete. The
*standard topology* of an `R⸨X⸩`-module `M` is the module topology for this topology on `R⸨X⸩`: the
finest one for which addition and scalar multiplication are continuous. Every linear map between
modules with their standard topologies is continuous, and the standard topology of a finitely
generated module is the quotient topology for every presentation by a finite free module. If `M` is
also projective, then its standard topology is the coarsest one for which all linear maps `M → R⸨X⸩`
are continuous.

Over a field `K` the topology on `K⸨X⸩` agrees with the valuation topology, and the standard
topology is Mathlib's module topology `IsModuleTopology K⸨X⸩ M`.

## Main definitions

* `TauCeti.IsLaurentModuleTopology R M`: the topology of the `R⸨X⸩`-module `M` is the standard one.

## Main results

* `TauCeti.IsLaurentModuleTopology.continuous_of_linearMap`: linear maps are continuous.
* `TauCeti.IsLaurentModuleTopology.isOpenQuotientMap_of_surjective`,
  `TauCeti.IsLaurentModuleTopology.of_isQuotientMap`: the standard topology as a quotient topology.
* `TauCeti.isLaurentModuleTopology_iff_eq_iInf`: the characterization by linear functionals.
* `TauCeti.IsLaurentModuleTopology.linearMapEquiv`: the `R⸨X⸩`-linear maps from a module with the
  standard topology to a Hausdorff topological `R⸨X⸩`-module are the continuous `R`-linear maps
  which commute with multiplication by `X`.

## References

* V. Drinfeld, *Infinite-dimensional vector bundles in algebraic geometry: an introduction*,
  §3.2.2.
-/

public section

open Filter HahnModule Topology
open scoped LaurentSeries

namespace TauCeti

section ModuleTopology

open TauCeti.LaurentSeries

variable (R M : Type*) [Ring R] [AddCommGroup M] [Module R⸨X⸩ M]

/-- The topology of the `R⸨X⸩`-module `M` is the *standard topology*: the module topology, where the
submodules `Xᵃ R⟦X⟧` form a basis of neighbourhoods of zero in `R⸨X⸩`. -/
def IsLaurentModuleTopology [TopologicalSpace M] : Prop :=
  letI := latticeTopology R
  IsModuleTopology R⸨X⸩ M

variable {R M}

theorem isLaurentModuleTopology_iff [TopologicalSpace M] :
    IsLaurentModuleTopology R M ↔
      letI := latticeTopology R
      IsModuleTopology R⸨X⸩ M :=
  Iff.rfl

/-- Over a field, the standard topology is the module topology for the valuation topology on
`K⸨X⸩`. -/
theorem isLaurentModuleTopology_iff_isModuleTopology {K V : Type*} [Field K] [AddCommGroup V]
    [Module K⸨X⸩ V] [TopologicalSpace V] :
    IsLaurentModuleTopology K V ↔ IsModuleTopology K⸨X⸩ V := by
  rw [isLaurentModuleTopology_iff, latticeTopology_eq]

namespace IsLaurentModuleTopology

variable [TopologicalSpace M]

/-- The action of `R⸨X⸩` is jointly continuous for the standard topology. -/
theorem continuous_smul (h : IsLaurentModuleTopology R M) :
    Continuous fun p : HahnModule ℤ R R × M ↦ (HahnModule.of R).symm p.1 • p.2 :=
  letI := latticeTopology R
  haveI := isLaurentModuleTopology_iff.mp h
  continuousSMul_latticeTopology_iff.mp inferInstance

/-- A module with the standard topology is a topological additive group. -/
theorem isTopologicalAddGroup (h : IsLaurentModuleTopology R M) : IsTopologicalAddGroup M :=
  letI := latticeTopology R
  haveI := isLaurentModuleTopology_iff.mp h
  haveI := isTopologicalRing_latticeTopology R
  IsModuleTopology.isTopologicalAddGroup R⸨X⸩ M

/-- Linear maps from a module with the standard topology to any topological `R⸨X⸩`-module are
continuous. -/
theorem continuous_of_linearMap (h : IsLaurentModuleTopology R M) {N : Type*} [AddCommGroup N]
    [Module R⸨X⸩ N] [TopologicalSpace N] [ContinuousAdd N]
    (hN : Continuous fun p : HahnModule ℤ R R × N ↦ (HahnModule.of R).symm p.1 • p.2)
    (f : M →ₗ[R⸨X⸩] N) : Continuous f :=
  letI := latticeTopology R
  haveI := isLaurentModuleTopology_iff.mp h
  haveI := continuousSMul_latticeTopology_iff.mpr hN
  IsModuleTopology.continuous_of_linearMap f

/-- A surjective linear map between modules with their standard topologies is an open quotient map.
So the standard topology is the quotient topology for every presentation. -/
theorem isOpenQuotientMap_of_surjective (hM : IsLaurentModuleTopology R M) {N : Type*}
    [AddCommGroup N] [Module R⸨X⸩ N] [TopologicalSpace N] (hN : IsLaurentModuleTopology R N)
    {f : M →ₗ[R⸨X⸩] N} (hf : Function.Surjective f) : IsOpenQuotientMap f :=
  letI := latticeTopology R
  haveI := isLaurentModuleTopology_iff.mp hM
  haveI := isLaurentModuleTopology_iff.mp hN
  haveI := isTopologicalRing_latticeTopology R
  IsModuleTopology.isOpenQuotientMap_of_surjective hf

/-- If a linear map from a module with the standard topology is a quotient map, then its target has
the standard topology. -/
theorem of_isQuotientMap (hM : IsLaurentModuleTopology R M) {N : Type*} [AddCommGroup N]
    [Module R⸨X⸩ N] [TopologicalSpace N] {f : M →ₗ[R⸨X⸩] N} (hf : IsQuotientMap f) :
    IsLaurentModuleTopology R N :=
  letI := latticeTopology R
  haveI := isLaurentModuleTopology_iff.mp hM
  haveI := isTopologicalRing_latticeTopology R
  isLaurentModuleTopology_iff.mpr
    ⟨hf.eq_coinduced.trans (ModuleTopology.eq_coinduced_of_surjective hf.surjective).symm⟩

section Morphisms

variable [Module R M] [IsScalarTower R R⸨X⸩ M] {N : Type*} [AddCommGroup N] [Module R N]
  [Module R⸨X⸩ N] [IsScalarTower R R⸨X⸩ N] [TopologicalSpace N] [ContinuousAdd N]
  [T2Space N]

/-- From an `R⸨X⸩`-module with the standard topology to a Hausdorff topological `R⸨X⸩`-module, the
`R⸨X⸩`-linear maps are the continuous `R`-linear maps which commute with multiplication by `X`. If
the target has the standard topology too, then the continuity hypotheses on it are
`TauCeti.IsLaurentModuleTopology.isTopologicalAddGroup` and
`TauCeti.IsLaurentModuleTopology.continuous_smul`. If moreover `R` is commutative and the target is
finite and projective, then it is Hausdorff, by `TauCeti.IsLaurentModuleTopology.isTate` and
`TauCeti.IsTate.t2Space`. -/
noncomputable def linearMapEquiv (hM : IsLaurentModuleTopology R M)
    (hN : Continuous fun p : HahnModule ℤ R R × N ↦ (HahnModule.of R).symm p.1 • p.2) :
    (M →ₗ[R⸨X⸩] N) ≃ {g : M →L[R] N //
      ∀ m, g ((HahnSeries.single 1 1 : R⸨X⸩) • m) = (HahnSeries.single 1 1 : R⸨X⸩) • g m} where
  toFun f := ⟨⟨f.restrictScalars R, hM.continuous_of_linearMap hN f⟩, fun m ↦ f.map_smul _ m⟩
  invFun g :=
    { toFun := g.val
      map_add' := map_add g.val
      map_smul' := g.val.map_laurentSeries_smul (fun m ↦ hM.continuous_smul.comp (.prodMk_left m))
        (fun x ↦ hN.comp (.prodMk_left x)) g.property }
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem linearMapEquiv_apply_apply (hM : IsLaurentModuleTopology R M)
    (hN : Continuous fun p : HahnModule ℤ R R × N ↦ (HahnModule.of R).symm p.1 • p.2)
    (f : M →ₗ[R⸨X⸩] N) (m : M) :
    (hM.linearMapEquiv hN f).val m = f m := by
  rfl

@[simp]
theorem linearMapEquiv_symm_apply (hM : IsLaurentModuleTopology R M)
    (hN : Continuous fun p : HahnModule ℤ R R × N ↦ (HahnModule.of R).symm p.1 • p.2)
    (g : {g : M →L[R] N //
      ∀ m, g ((HahnSeries.single 1 1 : R⸨X⸩) • m) = (HahnSeries.single 1 1 : R⸨X⸩) • g m})
    (m : M) :
    (hM.linearMapEquiv hN).symm g m = g.val m := by
  rfl

end Morphisms

end IsLaurentModuleTopology

/-- **The standard topology of a finite projective module.** It is the coarsest topology for which
all linear maps `M → R⸨X⸩` are continuous, where the submodules `Xᵃ R⟦X⟧` form a basis of
neighbourhoods of zero in `R⸨X⸩`. -/
theorem isLaurentModuleTopology_iff_eq_iInf [Module.Finite R⸨X⸩ M] [Module.Projective R⸨X⸩ M]
    [t : TopologicalSpace M] :
    IsLaurentModuleTopology R M ↔
      t = ⨅ φ : Module.Dual R⸨X⸩ M, (latticeTopology R).induced φ := by
  let _ := latticeTopology R
  have := isTopologicalRing_latticeTopology R
  have h := moduleTopology_eq_iInf_induced_dual R⸨X⸩ M
  exact isLaurentModuleTopology_iff.trans
    ⟨fun ht ↦ ht.eq_moduleTopology'.trans h, fun ht ↦ ⟨ht.trans h.symm⟩⟩

end ModuleTopology

end TauCeti
