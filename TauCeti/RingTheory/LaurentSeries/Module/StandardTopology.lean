/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Lattice
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# The standard topology of a module over Laurent series

Let `R` be a ring. The submodules `Xᵃ R⟦X⟧` form a basis of neighbourhoods of zero for a ring
topology on `R⸨X⸩`, in which `R` is discrete. The *standard topology* of an `R⸨X⸩`-module `M` is the
module topology for this topology on `R⸨X⸩`: the finest one for which addition and scalar
multiplication are continuous. Every linear map between modules with their standard topologies is
continuous, and the standard topology of a finitely generated module is the quotient topology for
every presentation by a finite free module. If `M` is also projective, then its standard topology is
the coarsest one for which all linear maps `M → R⸨X⸩` are continuous.

Over a field `K` the topology on `K⸨X⸩` agrees with the valuation topology, and the standard
topology is Mathlib's module topology `IsModuleTopology K⸨X⸩ M`.

## Main definitions

* `TauCeti.LaurentSeries.latticeTopology R`: the topology on `R⸨X⸩`.
* `TauCeti.IsLaurentModuleTopology R M`: the topology of the `R⸨X⸩`-module `M` is the standard one.

## Main results

* `TauCeti.LaurentSeries.continuousSMul_latticeTopology_iff`: joint continuity of an action of
  `R⸨X⸩` in terms of the topology of `HahnModule ℤ R R`.
* `TauCeti.LaurentSeries.latticeTopology_eq`: comparison with the valuation topology over a field.
* `TauCeti.IsLaurentModuleTopology.continuous_of_linearMap`: linear maps are continuous.
* `TauCeti.IsLaurentModuleTopology.isOpenQuotientMap_of_surjective`,
  `TauCeti.IsLaurentModuleTopology.of_isQuotientMap`: the standard topology as a quotient topology.
* `TauCeti.isLaurentModuleTopology_iff_eq_iInf`: the characterization by linear functionals.

## References

* V. Drinfeld, *Infinite-dimensional vector bundles in algebraic geometry: an introduction*,
  §3.2.2.
-/

public section

open Filter HahnModule Topology
open scoped LaurentSeries

namespace TauCeti

namespace LaurentSeries

section Ring

variable (R : Type*) [Ring R]

/-- The topology on `R⸨X⸩` for which the submodules `Xᵃ R⟦X⟧` form a basis of neighbourhoods of
zero. The coefficient ring carries no topology. This is not an instance, because for a field `R` the
type `R⸨X⸩` already carries the valuation topology, which is equal to this one by
`TauCeti.LaurentSeries.latticeTopology_eq`. -/
@[instance_reducible]
noncomputable def latticeTopology : TopologicalSpace R⸨X⸩ :=
  .induced (HahnModule.of R) inferInstance

/-- The identification of `R⸨X⸩` with `HahnModule ℤ R R` is a homeomorphism. -/
theorem isHomeomorph_of :
    letI := latticeTopology R
    IsHomeomorph (HahnModule.of R : R⸨X⸩ → HahnModule ℤ R R) :=
  letI := latticeTopology R
  (HahnModule.of R).isHomeomorph_iff_isInducing.mpr ⟨rfl⟩

/-- The submodules `Xᵃ R⟦X⟧` form a basis of neighbourhoods of zero in `R⸨X⸩`. -/
theorem hasBasis_nhds_zero_latticeTopology :
    letI := latticeTopology R
    (𝓝 (0 : R⸨X⸩)).HasBasis (fun _ : ℤ ↦ True) (fun a ↦ (lattice R R a : Set R⸨X⸩)) := by
  let _ := latticeTopology R
  rw [(isHomeomorph_of R).isInducing.nhds_eq_comap, of_zero]
  refine ((HahnModule.hasBasis_nhds_zero_lattice R R).comap _).congr (fun _ ↦ .rfl) fun a _ ↦ ?_
  ext f
  exact HahnModule.of_mem_lattice_iff R R

variable {R} in
/-- An action of `R⸨X⸩` on a topological space is jointly continuous, for the topology on `R⸨X⸩` in
which the submodules `Xᵃ R⟦X⟧` form a basis of neighbourhoods of zero, exactly when it is so after
the identification of `R⸨X⸩` with `HahnModule ℤ R R`. -/
theorem continuousSMul_latticeTopology_iff {M : Type*} [SMul R⸨X⸩ M] [TopologicalSpace M] :
    letI := latticeTopology R
    ContinuousSMul R⸨X⸩ M ↔
      Continuous fun p : HahnModule ℤ R R × M ↦ (HahnModule.of R).symm p.1 • p.2 := by
  let _ := latticeTopology R
  let e := (isHomeomorph_of R).homeomorph.prodCongr (.refl M)
  rw [← e.comp_continuous_iff']
  exact ⟨fun h ↦ h.continuous_smul.congr fun p ↦ by simp [e], fun h ↦ ⟨h.congr fun p ↦ by simp [e]⟩⟩

/-- The submodules `Xᵃ R⟦X⟧` define a ring topology on `R⸨X⸩`. -/
theorem isTopologicalRing_latticeTopology :
    letI := latticeTopology R
    IsTopologicalRing R⸨X⸩ := by
  let _ := latticeTopology R
  have hof := isHomeomorph_of R
  have hcoe : ⇑(HahnModule.ofLinearEquiv R (Γ := ℤ) (V := R)) = HahnModule.of R :=
    funext HahnModule.ofLinearEquiv_apply
  have : IsTopologicalAddGroup R⸨X⸩ :=
    IsInducing.isTopologicalAddGroup (HahnModule.ofLinearEquiv R) (hcoe ▸ hof.isInducing)
  have : ContinuousMul R⸨X⸩ := ⟨hof.isInducing.continuous_iff.mpr <|
    (HahnModule.continuous_of_symm_smul.comp (hof.continuous.prodMap hof.continuous)).congr
      fun p ↦ (HahnModule.of R).symm.injective (by simp [HahnSeries.of_symm_smul_of_eq_mul])⟩
  exact {}

end Ring

/-- Over a field, the topology with basis `Xᵃ K⟦X⟧` is the valuation topology. -/
theorem latticeTopology_eq (K : Type*) [Field K] :
    latticeTopology K = (inferInstance : TopologicalSpace K⸨X⸩) :=
  IsTopologicalAddGroup.ext
    (@IsTopologicalRing.isTopologicalAddGroup _ _ (latticeTopology K)
      (isTopologicalRing_latticeTopology K)) inferInstance
    ((hasBasis_nhds_zero_latticeTopology K).eq_of_same_basis hasBasis_nhds_zero_lattice)

end LaurentSeries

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
  haveI : IsModuleTopology R⸨X⸩ M := h
  continuousSMul_latticeTopology_iff.mp inferInstance

/-- A module with the standard topology is a topological additive group. -/
theorem isTopologicalAddGroup (h : IsLaurentModuleTopology R M) : IsTopologicalAddGroup M :=
  letI := latticeTopology R
  haveI : IsModuleTopology R⸨X⸩ M := h
  haveI := isTopologicalRing_latticeTopology R
  IsModuleTopology.isTopologicalAddGroup R⸨X⸩ M

/-- Linear maps from a module with the standard topology to any topological `R⸨X⸩`-module are
continuous. -/
theorem continuous_of_linearMap (h : IsLaurentModuleTopology R M) {N : Type*} [AddCommGroup N]
    [Module R⸨X⸩ N] [TopologicalSpace N] [ContinuousAdd N]
    (hN : Continuous fun p : HahnModule ℤ R R × N ↦ (HahnModule.of R).symm p.1 • p.2)
    (f : M →ₗ[R⸨X⸩] N) : Continuous f :=
  letI := latticeTopology R
  haveI : IsModuleTopology R⸨X⸩ M := h
  haveI := continuousSMul_latticeTopology_iff.mpr hN
  IsModuleTopology.continuous_of_linearMap f

/-- A surjective linear map between modules with their standard topologies is an open quotient map.
So the standard topology is the quotient topology for every presentation. -/
theorem isOpenQuotientMap_of_surjective (hM : IsLaurentModuleTopology R M) {N : Type*}
    [AddCommGroup N] [Module R⸨X⸩ N] [TopologicalSpace N] (hN : IsLaurentModuleTopology R N)
    {f : M →ₗ[R⸨X⸩] N} (hf : Function.Surjective f) : IsOpenQuotientMap f :=
  letI := latticeTopology R
  haveI : IsModuleTopology R⸨X⸩ M := hM
  haveI : IsModuleTopology R⸨X⸩ N := hN
  haveI := isTopologicalRing_latticeTopology R
  IsModuleTopology.isOpenQuotientMap_of_surjective hf

/-- If a linear map from a module with the standard topology is a quotient map, then its target has
the standard topology. -/
theorem of_isQuotientMap (hM : IsLaurentModuleTopology R M) {N : Type*} [AddCommGroup N]
    [Module R⸨X⸩ N] [TopologicalSpace N] {f : M →ₗ[R⸨X⸩] N} (hf : IsQuotientMap f) :
    IsLaurentModuleTopology R N :=
  letI := latticeTopology R
  haveI : IsModuleTopology R⸨X⸩ M := hM
  haveI := isTopologicalRing_latticeTopology R
  ⟨hf.eq_coinduced.trans (ModuleTopology.eq_coinduced_of_surjective hf.surjective).symm⟩

end IsLaurentModuleTopology

/-- **The standard topology of a finite projective module.** It is the coarsest topology for which
all linear maps `M → R⸨X⸩` are continuous, where the submodules `Xᵃ R⟦X⟧` form a basis of
neighbourhoods of zero in `R⸨X⸩`. -/
theorem isLaurentModuleTopology_iff_eq_iInf {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R⸨X⸩ M] [Module.Finite R⸨X⸩ M] [Module.Projective R⸨X⸩ M] [t : TopologicalSpace M] :
    IsLaurentModuleTopology R M ↔
      t = ⨅ φ : Module.Dual R⸨X⸩ M, (latticeTopology R).induced φ := by
  let _ := latticeTopology R
  have := isTopologicalRing_latticeTopology R
  suffices moduleTopology R⸨X⸩ M = ⨅ φ : Module.Dual R⸨X⸩ M, (latticeTopology R).induced φ by
    exact ⟨fun h ↦ h.eq_moduleTopology'.trans this, fun h ↦ ⟨h.trans this.symm⟩⟩
  refine le_antisymm (le_iInf fun φ ↦ ?_) ?_
  · let _ := moduleTopology R⸨X⸩ M
    have : IsModuleTopology R⸨X⸩ M := ⟨rfl⟩
    exact (IsModuleTopology.continuous_of_linearMap φ).le_induced
  · refine continuous_id_iff_le.mp ?_
    let _ : TopologicalSpace M := moduleTopology R⸨X⸩ M
    have : IsModuleTopology R⸨X⸩ M := ⟨rfl⟩
    exact (@IsModuleTopology.continuous_iff_forall_dual R⸨X⸩ M M _ _ _ _ _ _ _ _ _
      (⨅ φ : Module.Dual R⸨X⸩ M, (latticeTopology R).induced φ) id).mpr fun φ ↦
      continuous_iInf_dom continuous_induced_dom

end ModuleTopology

end TauCeti
