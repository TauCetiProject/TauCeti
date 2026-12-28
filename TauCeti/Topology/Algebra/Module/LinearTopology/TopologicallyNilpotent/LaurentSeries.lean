/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Module.Lattice
public import TauCeti.Topology.Algebra.Module.LinearTopology.TopologicallyNilpotent.PowerSeries
import TauCeti.Algebra.Module.LocalizedModule.Away.Basic
import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Topology.Algebra.Nonarchimedean.LinearTopology

/-!
# The Laurent series action of a topologically nilpotent automorphism

Let `R` be a commutative ring and `M` a complete Hausdorff linearly topologized `R`-module. If the
topologically nilpotent endomorphism `T` of `M` is bijective, then the action of `R⟦X⟧` on `M` with
`X` acting by `T` extends to an action of `R⸨X⸩`, since `R⸨X⸩` is the localization of `R⟦X⟧` at the
powers of `X`. We show that this action is continuous if `T` is also open, and that `T` is a
topologically nilpotent automorphism exactly when `M` has a continuous `R⸨X⸩`-module structure,
extending that of `R`, for which `X` acts by `T`. Such a structure is unique.

The topology on `R⸨X⸩` is the one for which the submodules `Xᵃ R⟦X⟧` form a basis of neighbourhoods
of zero. It is an instance on `HahnModule ℤ R R`, and the statements about continuity use the
identification `HahnModule.of R` of `R⸨X⸩` with this module.

## Main definitions

* `ContinuousLinearMap.IsTopologicallyNilpotent.laurentSeriesModule`: the `R⸨X⸩`-module structure
  on `M` for which `X` acts by `T`.

## Main results

* `ContinuousLinearMap.IsTopologicallyNilpotent.coe_smul_laurentSeriesModule`: this structure
  extends the action of `R⟦X⟧`.
* `ContinuousLinearMap.IsTopologicallyNilpotent.continuous_smul_laurentSeriesModule`: it is
  continuous if `T` is open.
* `ContinuousLinearMap.IsTopologicallyNilpotent.map_smul_laurentSeriesModule`: continuous
  linear maps which intertwine two such endomorphisms are `R⸨X⸩`-linear.
* `ContinuousLinearMap.isTopologicallyNilpotent_and_isUnit_iff_existsUnique_module`: the
  characterization of topologically nilpotent automorphisms by continuous `R⸨X⸩`-module structures.

## References

* V. Drinfeld, *Infinite-dimensional vector bundles in algebraic geometry: an introduction*,
  §3, for Tate modules.
-/

public section

open Filter Topology PowerSeries
open scoped PowerSeries.WithPiTopology LaurentSeries

namespace Continuous

variable {R M : Type*} [Ring R] [AddCommMonoid M] [Module R M] [TopologicalSpace M]
  [Module R⸨X⸩ M] {T : M →L[R] M}

/-- If `X` acts by `T` in a continuous `R⸨X⸩`-module structure, then `T` is topologically
nilpotent. -/
theorem isTopologicallyNilpotent_laurentSeries_smul
    (hc : Continuous fun p : HahnModule ℤ R R × M ↦ (HahnModule.of R).symm p.1 • p.2)
    (h : ∀ m : M, (HahnSeries.single 1 1 : R⸨X⸩) • m = T m) : T.IsTopologicallyNilpotent := by
  let _ : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  let _ : Module R⟦X⟧ M := Module.compHom M (HahnSeries.ofPowerSeries ℤ R)
  have := hc.continuousSMul_compHom_ofPowerSeries
  -- By definition `Module.compHom` lets `p` act by its image in `R⸨X⸩`.
  have hsmul (p : R⟦X⟧) (m : M) : p • m = (p : R⸨X⸩) • m := rfl
  exact ContinuousLinearMap.isTopologicallyNilpotent_of_continuousSMul fun m ↦ by
    rw [hsmul, HahnSeries.ofPowerSeries_X, h]

end Continuous

namespace ContinuousLinearMap

/-- If `X` acts by `T` in an `R⸨X⸩`-module structure for which every Laurent series acts
continuously, then `T` is a topological automorphism. -/
theorem isUnit_of_continuousConstSMul_laurentSeries {R M : Type*} [Ring R] [AddCommMonoid M]
    [Module R M] [TopologicalSpace M] [Module R⸨X⸩ M] [ContinuousConstSMul R⸨X⸩ M] {T : M →L[R] M}
    (h : ∀ m : M, (HahnSeries.single 1 1 : R⸨X⸩) • m = T m) : IsUnit T := by
  refine isInvertible_iff_isUnit.mp (isInvertible_iff_isHomeomorph.mpr ?_)
  simpa [h] using (TauCeti.LaurentSeries.unitX (R := R)).isUnit.isHomeomorph_smul (α := M)

namespace IsTopologicallyNilpotent

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [UniformSpace M]
  [IsUniformAddGroup M] [IsLinearTopology R M] [CompleteSpace M] [T2Space M] {T : M →L[R] M}

private theorem bijective_X_smul (hT : T.IsTopologicallyNilpotent) (hb : Function.Bijective T) :
    letI := hT.powerSeriesModule
    Function.Bijective fun m : M ↦ (X : R⟦X⟧) • m := by
  let _ := hT.powerSeriesModule
  simpa using hb

/-- The `R⸨X⸩`-module structure on a complete Hausdorff linearly topologized module for which `X`
acts by the topologically nilpotent bijective endomorphism `T`. -/
@[instance_reducible]
noncomputable def laurentSeriesModule (hT : T.IsTopologicallyNilpotent)
    (hb : Function.Bijective T) : Module R⸨X⸩ M :=
  letI := hT.powerSeriesModule
  (hT.bijective_X_smul hb).localizationAwayModule R⸨X⸩

/-- The `R⸨X⸩`-module structure given by `T` extends the `R⟦X⟧`-module structure given by `T`. -/
theorem isScalarTower_powerSeriesModule_laurentSeriesModule (hT : T.IsTopologicallyNilpotent)
    (hb : Function.Bijective T) :
    letI := hT.powerSeriesModule
    letI := hT.laurentSeriesModule hb
    IsScalarTower R⟦X⟧ R⸨X⸩ M :=
  letI := hT.powerSeriesModule
  (hT.bijective_X_smul hb).isScalarTower_localizationAwayModule R⸨X⸩

/-- In the `R⸨X⸩`-module structure given by `T`, a power series acts by
`ContinuousLinearMap.IsTopologicallyNilpotent.aeval`. -/
theorem coe_smul_laurentSeriesModule (hT : T.IsTopologicallyNilpotent) (hb : Function.Bijective T)
    (p : R⟦X⟧) (m : M) :
    letI := hT.laurentSeriesModule hb
    (p : R⸨X⸩) • m = hT.aeval p m := by
  let _ := hT.powerSeriesModule
  let _ := hT.laurentSeriesModule hb
  have := hT.isScalarTower_powerSeriesModule_laurentSeriesModule hb
  rw [← LaurentSeries.coe_algebraMap, algebraMap_smul, hT.powerSeriesModule_smul_def]

/-- The variable `X` acts by `T`. -/
@[simp]
theorem single_one_smul_laurentSeriesModule (hT : T.IsTopologicallyNilpotent)
    (hb : Function.Bijective T) (m : M) :
    letI := hT.laurentSeriesModule hb
    (HahnSeries.single 1 1 : R⸨X⸩) • m = T m := by
  simpa using hT.coe_smul_laurentSeriesModule hb X m

/-- The inverse `X⁻¹` of the variable acts by the inverse of `T`. -/
@[simp]
theorem apply_single_neg_one_smul_laurentSeriesModule (hT : T.IsTopologicallyNilpotent)
    (hb : Function.Bijective T) (m : M) :
    letI := hT.laurentSeriesModule hb
    T ((HahnSeries.single (-1) 1 : R⸨X⸩) • m) = m := by
  let _ := hT.laurentSeriesModule hb
  rw [← hT.single_one_smul_laurentSeriesModule hb, smul_smul]
  simp [HahnSeries.single_mul_single]

/-- The inverse `X⁻¹` of the variable cancels `T`. -/
@[simp]
theorem single_neg_one_smul_apply_laurentSeriesModule (hT : T.IsTopologicallyNilpotent)
    (hb : Function.Bijective T) (m : M) :
    letI := hT.laurentSeriesModule hb
    (HahnSeries.single (-1) 1 : R⸨X⸩) • T m = m :=
  hb.injective (hT.apply_single_neg_one_smul_laurentSeriesModule hb (T m))

/-- The `R⸨X⸩`-module structure given by `T` extends the `R`-module structure. -/
theorem isScalarTower_laurentSeriesModule (hT : T.IsTopologicallyNilpotent)
    (hb : Function.Bijective T) :
    letI := hT.laurentSeriesModule hb
    IsScalarTower R R⸨X⸩ M :=
  letI := hT.powerSeriesModule
  letI := hT.laurentSeriesModule hb
  haveI := hT.isScalarTower_powerSeriesModule
  haveI := hT.isScalarTower_powerSeriesModule_laurentSeriesModule hb
  .to₁₃₄ R R⟦X⟧ R⸨X⸩ M

/-- In the `R⸨X⸩`-module structure given by `T`, a constant Laurent series acts by the corresponding
scalar. It is written `HahnSeries.single 0 a`, the `simp` normal form of `HahnSeries.C a`. -/
@[simp]
theorem single_zero_smul_laurentSeriesModule (hT : T.IsTopologicallyNilpotent)
    (hb : Function.Bijective T) (a : R) (m : M) :
    letI := hT.laurentSeriesModule hb
    (HahnSeries.single 0 a : R⸨X⸩) • m = a • m := by
  simpa using hT.coe_smul_laurentSeriesModule hb (C a) m

/-- A continuous linear map which intertwines two bijective topologically nilpotent endomorphisms is
linear for the two actions of Laurent series. -/
theorem map_smul_laurentSeriesModule {N : Type*} [AddCommGroup N] [Module R N] [UniformSpace N]
    [IsUniformAddGroup N] [IsLinearTopology R N] [CompleteSpace N] [T2Space N] {S : N →L[R] N}
    (hT : T.IsTopologicallyNilpotent) (hb : Function.Bijective T) (hS : S.IsTopologicallyNilpotent)
    (hb' : Function.Bijective S) (f : M →L[R] N) (h : ∀ m, f (T m) = S (f m)) (r : R⸨X⸩) (m : M) :
    letI := hT.laurentSeriesModule hb
    letI := hS.laurentSeriesModule hb'
    f (r • m) = r • f m := by
  let _ := hT.powerSeriesModule
  let _ := hS.powerSeriesModule
  let _ := hT.laurentSeriesModule hb
  let _ := hS.laurentSeriesModule hb'
  have := hT.isScalarTower_powerSeriesModule_laurentSeriesModule hb
  have := hS.isScalarTower_powerSeriesModule_laurentSeriesModule hb'
  let g : M →ₗ[R⟦X⟧] N :=
    { f with
      map_smul' p m := by
        simpa [hT.powerSeriesModule_smul_def, hS.powerSeriesModule_smul_def] using
          hT.map_aeval_apply hS f h p m }
  exact (g.extendScalarsOfIsLocalization (.powers X) R⸨X⸩).map_smul r m

/-- If `T` is open, that is, a topological automorphism, then every Laurent series acts continuously
in the `R⸨X⸩`-module structure given by `T`. -/
theorem continuous_const_smul_laurentSeriesModule (hT : T.IsTopologicallyNilpotent)
    (hb : Function.Bijective T) (ho : IsOpenMap T) (g : R⸨X⸩) :
    letI := hT.laurentSeriesModule hb
    Continuous fun m : M ↦ g • m := by
  let _ := hT.laurentSeriesModule hb
  let _ : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  have := IsLinearTopology.continuousSMul_of_discreteTopology R M
  -- The series `g` is `X⁻ⁿ p` for some power series `p`, and `X⁻¹` acts by the inverse of `T`.
  obtain ⟨n, p, hp⟩ : ∃ (n : ℕ) (p : R⟦X⟧), HahnSeries.single (-n : ℤ) 1 * (p : R⸨X⸩) = g := by
    refine ⟨(-g.order).toNat, TauCeti.LaurentSeries.mem_lattice_iff_exists.mp ?_⟩
    exact TauCeti.LaurentSeries.mem_lattice_iff.mpr fun k hk ↦
      HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  have hinv : Continuous fun m : M ↦ (HahnSeries.single (-1) 1 : R⸨X⸩) • m :=
    (IsHomeomorph.mk T.continuous ho hb).isInducing.continuous_iff.mpr <|
      continuous_id.congr fun m ↦ (hT.apply_single_neg_one_smul_laurentSeriesModule hb m).symm
  have hn : (HahnSeries.single (-n : ℤ) 1 : R⸨X⸩) = HahnSeries.single (-1) 1 ^ n := by simp
  refine ((hinv.iterate n).comp
    (hT.continuous_aeval.comp (.prodMk_right p))).congr fun m ↦ ?_
  simp [← hn, ← hT.coe_smul_laurentSeriesModule hb, smul_smul, hp]

/-- If `T` is open, that is, a topological automorphism, then the `R⸨X⸩`-module structure given by
`T` is continuous, for the topology on `R⸨X⸩` in which the submodules `Xᵃ R⟦X⟧` form a basis of
neighbourhoods of zero. -/
theorem continuous_smul_laurentSeriesModule (hT : T.IsTopologicallyNilpotent)
    (hb : Function.Bijective T) (ho : IsOpenMap T) :
    letI := hT.laurentSeriesModule hb
    Continuous fun p : HahnModule ℤ R R × M ↦ (HahnModule.of R).symm p.1 • p.2 := by
  let _ := hT.laurentSeriesModule hb
  let _ : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  have hlattice := TauCeti.HahnModule.lattice_mem_nhds_zero R R
  refine (continuous_of_continuousAt_zero₂ (G := HahnModule ℤ R R) (H := M)
    ((smulAddHom R⸨X⸩ M).comp (HahnModule.ofLinearEquiv R).symm.toLinearMap.toAddMonoidHom)
    ?_ ?_ ?_).congr fun p ↦ by simp
  · -- Near zero only power series matter, and these are equicontinuous.
    intro U hU
    replace hU : U ∈ 𝓝 (0 : M) := by simpa using hU
    rw [nhds_prod_eq]
    refine mem_map.mpr ?_
    filter_upwards [prod_mem_prod (hlattice 0)
      (hT.eventually_forall_aeval_apply_mem hU)] with ⟨f, m⟩ ⟨hf, hm⟩
    obtain ⟨p, hp⟩ := TauCeti.LaurentSeries.mem_lattice_zero_iff.mp
      ((TauCeti.HahnModule.of_symm_mem_lattice_iff R R).mpr hf)
    simpa [← hp, hT.coe_smul_laurentSeriesModule hb] using hm p
  · exact fun f ↦ ((hT.continuous_const_smul_laurentSeriesModule hb ho
      ((HahnModule.of R).symm f)).congr fun _ ↦ by simp).continuousAt
  · -- For fixed `m`, the series in `Xⁿ R⟦X⟧` send `m` into `R⟦X⟧ • Tⁿ m`, and `Tⁿ m → 0`.
    intro m U hU
    replace hU : U ∈ 𝓝 (0 : M) := by simpa using hU
    obtain ⟨n, hn⟩ := ((hT.tendsto_pow_apply m).eventually
      (hT.eventually_forall_aeval_apply_mem hU)).exists
    refine mem_map.mpr ?_
    filter_upwards [hlattice n] with f hf
    obtain ⟨p, hp⟩ := TauCeti.LaurentSeries.mem_lattice_iff_exists.mp
      ((TauCeti.HahnModule.of_symm_mem_lattice_iff R R).mpr hf)
    have hpow : hT.aeval (X ^ n) m = (T ^ n) m := by
      simp [← ContinuousLinearMap.toLinearMap_pow]
    have hfm : (HahnModule.of R).symm f • m = hT.aeval p ((T ^ n) m) := by
      rw [← hpow, ← mul_apply_eq_comp, ← map_mul, ← hT.coe_smul_laurentSeriesModule hb, ← hp,
        mul_comm]
      simp
    simpa [hfm] using hn p

/-- In every `R⸨X⸩`-module structure which extends the `R`-module structure, for which `X` acts by
`T` and for which `f • m` is continuous in `f` for every `m`, a power series acts by
`ContinuousLinearMap.IsTopologicallyNilpotent.aeval`. -/
theorem coe_smul_eq_aeval_apply (hT : T.IsTopologicallyNilpotent) [Module R⸨X⸩ M]
    [IsScalarTower R R⸨X⸩ M]
    (hc : ∀ m : M, Continuous fun f : HahnModule ℤ R R ↦ (HahnModule.of R).symm f • m)
    (h : ∀ m : M, (HahnSeries.single 1 1 : R⸨X⸩) • m = T m) (p : R⟦X⟧) (m : M) :
    (p : R⸨X⸩) • m = hT.aeval p m := by
  let _ : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  have hφ := hT.eq_aeval
    (φ := (Algebra.lsmul R R M).comp (IsScalarTower.toAlgHom R R⟦X⟧ R⸨X⸩))
    (fun m ↦ ((hc m).comp HahnModule.isEmbedding_of_coe_powerSeries.continuous).congr fun p ↦ by
      simp)
    (LinearMap.ext fun m ↦ by simp [h])
  simpa using congr($hφ p m)

/-- Every `R⸨X⸩`-module structure which extends the `R`-module structure, for which `X` acts by the
bijective endomorphism `T` and for which `f • m` is continuous in `f` for every `m`, is equal to
`ContinuousLinearMap.IsTopologicallyNilpotent.laurentSeriesModule`. The latter is continuous if `T`
is open, by `ContinuousLinearMap.IsTopologicallyNilpotent.continuous_smul_laurentSeriesModule`. -/
theorem eq_laurentSeriesModule (hT : T.IsTopologicallyNilpotent) (hb : Function.Bijective T)
    [inst : Module R⸨X⸩ M] [IsScalarTower R R⸨X⸩ M]
    (hc : ∀ m : M, Continuous fun f : HahnModule ℤ R R ↦ (HahnModule.of R).symm f • m)
    (h : ∀ m : M, (HahnSeries.single 1 1 : R⸨X⸩) • m = T m) :
    inst = hT.laurentSeriesModule hb := by
  -- Two actions of `R⸨X⸩` which agree on power series are equal.
  have := TauCeti.LaurentSeries.ringHom_ext (f := @Module.toAddMonoidEnd R⸨X⸩ M _ _ inst)
    (g := @Module.toAddMonoidEnd R⸨X⸩ M _ _ (hT.laurentSeriesModule hb)) fun p ↦ by
      ext m
      exact (hT.coe_smul_eq_aeval_apply hc h p m).trans
        (hT.coe_smul_laurentSeriesModule hb p m).symm
  exact Module.ext' _ _ fun f m ↦ congr($this f m)

end IsTopologicallyNilpotent

section Iff

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [UniformSpace M]
  [IsUniformAddGroup M] [IsLinearTopology R M] [CompleteSpace M] [T2Space M] {T : M →L[R] M}

/-- **Topologically nilpotent automorphisms and Laurent series.** Let `M` be a complete Hausdorff
linearly topologized `R`-module. A continuous endomorphism `T` of `M` is a topologically nilpotent
topological automorphism exactly when there is a unique continuous `R⸨X⸩`-module structure on `M`,
extending the `R`-module structure, for which `X` acts by `T`. Here the submodules `Xᵃ R⟦X⟧` form a
basis of neighbourhoods of zero in `R⸨X⸩`. -/
theorem isTopologicallyNilpotent_and_isUnit_iff_existsUnique_module :
    T.IsTopologicallyNilpotent ∧ IsUnit T ↔ ∃! _ : Module R⸨X⸩ M,
      IsScalarTower R R⸨X⸩ M ∧
      (Continuous fun p : HahnModule ℤ R R × M ↦ (HahnModule.of R).symm p.1 • p.2) ∧
      ∀ m : M, (HahnSeries.single 1 1 : R⸨X⸩) • m = T m := by
  refine ⟨fun ⟨hT, hu⟩ ↦ ?_, fun ⟨_, ⟨_, hc, h⟩, _⟩ ↦ ?_⟩
  · have hb := (isHomeomorph_of_isUnit hu).bijective
    have ho := (isHomeomorph_of_isUnit hu).isOpenMap
    exact ⟨hT.laurentSeriesModule hb, ⟨hT.isScalarTower_laurentSeriesModule hb,
      hT.continuous_smul_laurentSeriesModule hb ho, hT.single_one_smul_laurentSeriesModule hb⟩,
      fun _ ⟨_, hc, h⟩ ↦ hT.eq_laurentSeriesModule hb (fun _ ↦ hc.comp (.prodMk_left _)) h⟩
  · have : ContinuousConstSMul R⸨X⸩ M := ⟨fun f ↦ hc.comp (.prodMk_right (HahnModule.of R f))⟩
    exact ⟨hc.isTopologicallyNilpotent_laurentSeries_smul h,
      isUnit_of_continuousConstSMul_laurentSeries h⟩

end Iff

end ContinuousLinearMap
