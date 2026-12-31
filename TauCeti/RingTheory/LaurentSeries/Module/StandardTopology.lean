/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Lattice
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import TauCeti.Algebra.Group.Action.Pow
import TauCeti.RingTheory.LaurentSeries.Basic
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
* `ContinuousLinearMap.map_laurentSeries_smul`: continuous `R`-linear maps to a Hausdorff module
  which commute with multiplication by `X` are `R⸨X⸩`-linear.
* `TauCeti.IsLaurentModuleTopology.linearMapEquiv`: the `R⸨X⸩`-linear maps between modules with the
  standard topology are the continuous `R`-linear maps which commute with multiplication by `X`.

## References

* V. Drinfeld, *Infinite-dimensional vector bundles in algebraic geometry: an introduction*,
  §3.2.2.
-/

public section

open Filter HahnModule Topology
open scoped LaurentSeries

/-- A continuous `R`-linear map to a Hausdorff module which commutes with multiplication by `X` is
`R⸨X⸩`-linear, if the actions of `R⸨X⸩` on the two modules are continuous in the Laurent series. -/
theorem ContinuousLinearMap.map_laurentSeries_smul {R M N : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [Module R⸨X⸩ M] [IsScalarTower R R⸨X⸩ M] [TopologicalSpace M] [AddCommGroup N]
    [Module R N] [Module R⸨X⸩ N] [IsScalarTower R R⸨X⸩ N] [TopologicalSpace N] [T2Space N]
    (g : M →L[R] N)
    (hM : ∀ m : M, Continuous fun f : HahnModule ℤ R R ↦ (HahnModule.of R).symm f • m)
    (hN : ∀ x : N, Continuous fun f : HahnModule ℤ R R ↦ (HahnModule.of R).symm f • x)
    (hg : ∀ m, g ((HahnSeries.single 1 1 : R⸨X⸩) • m) = (HahnSeries.single 1 1 : R⸨X⸩) • g m)
    (f : R⸨X⸩) (m : M) : g (f • m) = f • g m := by
  -- Both sides are continuous in `f`, so it suffices to treat the monomials.
  let u : R⸨X⸩ˣ := TauCeti.LaurentSeries.unitX
  have hu (m : M) : g (u • m) = u • g m := by simpa [u, Units.smul_def] using hg m
  let φ : HahnModule ℤ R R →L[R] N :=
    { toLinearMap := g.toLinearMap ∘ₗ (LinearMap.toSpanSingleton R⸨X⸩ M m).restrictScalars R ∘ₗ
        (HahnModule.ofLinearEquiv R).symm.toLinearMap
      cont := (g.continuous.comp (hM m)).congr fun x ↦ by simp }
  let ψ : HahnModule ℤ R R →L[R] N :=
    { toLinearMap := (LinearMap.toSpanSingleton R⸨X⸩ N (g m)).restrictScalars R ∘ₗ
        (HahnModule.ofLinearEquiv R).symm.toLinearMap
      cont := (hN (g m)).congr fun x ↦ by simp }
  suffices φ = ψ by simpa [φ, ψ] using congr($this (HahnModule.of R f))
  refine TauCeti.HahnModule.continuousLinearMap_ext_single fun n a ↦ ?_
  have ha : (HahnSeries.single n a : R⸨X⸩) = a • ((u ^ n : R⸨X⸩ˣ) : R⸨X⸩) := by
    ext k
    simp [u, HahnSeries.coeff_single]
  have := TauCeti.apply_zpow_smul hu n m
  simp only [Units.smul_def] at this
  simp [φ, ψ, ha, this]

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
theorem isHomeomorph_hahnModuleOf :
    letI := latticeTopology R
    IsHomeomorph (HahnModule.of R : R⸨X⸩ → HahnModule ℤ R R) :=
  letI := latticeTopology R
  (HahnModule.of R).isHomeomorph_iff_isInducing.mpr ⟨rfl⟩

/-- The submodules `Xᵃ R⟦X⟧` form a basis of neighbourhoods of zero in `R⸨X⸩`. -/
theorem hasBasis_nhds_zero_latticeTopology :
    letI := latticeTopology R
    (𝓝 (0 : R⸨X⸩)).HasBasis (fun _ : ℤ ↦ True) (fun a ↦ (lattice R R a : Set R⸨X⸩)) := by
  let _ := latticeTopology R
  rw [(isHomeomorph_hahnModuleOf R).isInducing.nhds_eq_comap, of_zero]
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
  let e := (isHomeomorph_hahnModuleOf R).homeomorph.prodCongr (.refl M)
  rw [← e.comp_continuous_iff']
  exact ⟨fun h ↦ h.continuous_smul.congr fun p ↦ by simp [e], fun h ↦ ⟨h.congr fun p ↦ by simp [e]⟩⟩

/-- The submodules `Xᵃ R⟦X⟧` define a ring topology on `R⸨X⸩`. -/
theorem isTopologicalRing_latticeTopology :
    letI := latticeTopology R
    IsTopologicalRing R⸨X⸩ := by
  let _ := latticeTopology R
  have hof := isHomeomorph_hahnModuleOf R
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
  [Module R⸨X⸩ N] [IsScalarTower R R⸨X⸩ N] [TopologicalSpace N] [T2Space N]

/-- Between `R⸨X⸩`-modules with the standard topology, the `R⸨X⸩`-linear maps are the continuous
`R`-linear maps which commute with multiplication by `X`. The target is assumed to be Hausdorff. If
`R` is commutative and the target is finite and projective, then this is automatic, by
`TauCeti.IsLaurentModuleTopology.isTate` and `TauCeti.IsTate.t2Space`. -/
noncomputable def linearMapEquiv (hM : IsLaurentModuleTopology R M)
    (hN : IsLaurentModuleTopology R N) :
    (M →ₗ[R⸨X⸩] N) ≃ {g : M →L[R] N //
      ∀ m, g ((HahnSeries.single 1 1 : R⸨X⸩) • m) = (HahnSeries.single 1 1 : R⸨X⸩) • g m} where
  toFun f := ⟨⟨f.restrictScalars R, by
    have := hN.isTopologicalAddGroup
    exact hM.continuous_of_linearMap hN.continuous_smul f⟩, fun m ↦ f.map_smul _ m⟩
  invFun g :=
    { toFun := g.val
      map_add' := map_add g.val
      map_smul' := g.val.map_laurentSeries_smul (fun m ↦ hM.continuous_smul.comp (.prodMk_left m))
        (fun x ↦ hN.continuous_smul.comp (.prodMk_left x)) g.property }
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem linearMapEquiv_apply_apply (hM : IsLaurentModuleTopology R M)
    (hN : IsLaurentModuleTopology R N) (f : M →ₗ[R⸨X⸩] N) (m : M) :
    (hM.linearMapEquiv hN f).val m = f m := by
  rfl

@[simp]
theorem linearMapEquiv_symm_apply (hM : IsLaurentModuleTopology R M)
    (hN : IsLaurentModuleTopology R N) (g : {g : M →L[R] N //
      ∀ m, g ((HahnSeries.single 1 1 : R⸨X⸩) • m) = (HahnSeries.single 1 1 : R⸨X⸩) • g m}) (m : M) :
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
  suffices moduleTopology R⸨X⸩ M = ⨅ φ : Module.Dual R⸨X⸩ M, (latticeTopology R).induced φ by
    exact isLaurentModuleTopology_iff.trans
      ⟨fun h ↦ h.eq_moduleTopology'.trans this, fun h ↦ ⟨h.trans this.symm⟩⟩
  let _ := moduleTopology R⸨X⸩ M
  have : IsModuleTopology R⸨X⸩ M := ⟨rfl⟩
  -- The inequality below is stated for maps out of another space, so that `M` has one topology.
  have key {X : Type _} [tX : TopologicalSpace X] (f : X → M)
      (hf : ∀ φ : Module.Dual R⸨X⸩ M, Continuous fun x ↦ φ (f x)) :
      tX ≤ (moduleTopology R⸨X⸩ M).induced f :=
    continuous_iff_le_induced.mp ((IsModuleTopology.continuous_iff_forall_dual R⸨X⸩).mpr hf)
  refine le_antisymm (le_iInf fun φ ↦ (IsModuleTopology.continuous_of_linearMap φ).le_induced) ?_
  exact (key (tX := ⨅ φ : Module.Dual R⸨X⸩ M, (latticeTopology R).induced φ) id fun φ ↦
    continuous_iInf_dom continuous_induced_dom).trans_eq induced_id

end ModuleTopology

end TauCeti
