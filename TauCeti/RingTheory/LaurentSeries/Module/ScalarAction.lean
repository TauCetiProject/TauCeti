/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Lattice
import TauCeti.Algebra.Group.Action.Pow
import TauCeti.RingTheory.LaurentSeries.Basic

/-!
# Continuous actions of Laurent series

Let `V` be a module over a commutative ring `R`. Multiplication by a Laurent series is a continuous
`R`-linear endomorphism of `V((t)) = HahnModule ℤ R V`, for the topology in which the lattices form
a basis of neighbourhoods of zero. This gives a ring homomorphism from `R((t))` to the continuous
endomorphisms of `V((t))`, and the monomials `tⁿ` act by topological automorphisms.

For an arbitrary module over `R((t))` with a topology we show that each Laurent series acts
continuously if the action is jointly continuous, and that continuous `R`-linear maps to a Hausdorff
module which commute with `t` are `R((t))`-linear, if `f • m` is continuous in the Laurent series
`f` for every `m`. For these two results the ring `R` need not be commutative.

## Main definitions

* `HahnModule.smulCLM R V`: the action of `R((t))` on `V((t))` by continuous endomorphisms.

## Main results

* `HahnModule.isUnit_smulCLM_single`: the monomials `tⁿ` act by topological automorphisms.
* `Continuous.continuousConstSMul_laurentSeries`: in a jointly continuous action each Laurent series
  acts continuously.
* `ContinuousLinearMap.map_laurentSeries_smul`: continuous `R`-linear maps which commute with `t`
  are `R((t))`-linear, if the actions are continuous in the Laurent series and the target is
  Hausdorff.
-/

public section

open scoped LaurentSeries

namespace HahnModule

variable (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V]

/-- The action of Laurent series on `V((t)) = HahnModule ℤ R V` by continuous endomorphisms. -/
noncomputable def smulCLM : R⸨X⸩ →+* (HahnModule ℤ R V →L[R] HahnModule ℤ R V) :=
  letI : IsScalarTower R⸨X⸩ (HahnModule ℤ R V →L[R] HahnModule ℤ R V)
    (HahnModule ℤ R V →L[R] HahnModule ℤ R V) := ⟨fun _ _ _ ↦ by ext1; simp⟩
  RingHom.smulOneHom

variable {R V}

@[simp]
theorem smulCLM_apply (f : R⸨X⸩) (g : HahnModule ℤ R V) : smulCLM R V f g = f • g :=
  (rfl)

/-- Multiplication by `tⁿ` on `V((t))` is a topological automorphism, for every integer `n`. -/
@[simp]
theorem isUnit_smulCLM_single (n : ℤ) : IsUnit (smulCLM R V (HahnSeries.single n 1)) := by
  rw [← TauCeti.LaurentSeries.val_unitX_zpow]
  exact (Units.isUnit _).map _

/-- Multiplication by `tⁿ` on `V((t))` is bijective, for every integer `n`. -/
theorem bijective_smulCLM_single (n : ℤ) :
    Function.Bijective (smulCLM R V (HahnSeries.single n 1)) :=
  (ContinuousLinearMap.isHomeomorph_of_isUnit (isUnit_smulCLM_single n)).bijective

end HahnModule

/-- In a jointly continuous action of `R⸨X⸩` on a topological space, each Laurent series acts
continuously. The topology on `R⸨X⸩` is that of `HahnModule ℤ R R`. -/
theorem Continuous.continuousConstSMul_laurentSeries {R M : Type*} [Ring R] [TopologicalSpace M]
    [SMul R⸨X⸩ M]
    (hc : Continuous fun p : HahnModule ℤ R R × M ↦ (HahnModule.of R).symm p.1 • p.2) :
    ContinuousConstSMul R⸨X⸩ M :=
  ⟨fun f ↦ (hc.comp (.prodMk_right (HahnModule.of R f))).congr fun _ ↦ by simp⟩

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
