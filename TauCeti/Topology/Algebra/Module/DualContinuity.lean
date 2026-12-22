/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Monoid
public import TauCeti.LinearAlgebra.Dual.FiniteProjective

import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Continuity through linear forms

Let `W` be a finite projective module over a semiring `K` with a topology, `W` carrying no
topology. A map `v : X → W` from a topological space can still be called continuous through its
linear forms: every composite `x ↦ f (v x)` with `f : Module.Dual K W` is continuous. Then every
`K`-linear map `μ : W → L` into a `K`-module with a topology in which addition is continuous and
every map `a ↦ a • b` (`b : L`) is continuous on `K` gives a continuous composite
`x ↦ μ (v x)`. Indeed, by the dual basis lemma (`TauCeti.exists_sum_dual_smul_eq`), `μ (v x)` is
a finite sum `∑ j, φⱼ (v x) • μ (bⱼ)` with linear forms `φⱼ` and constants `μ (bⱼ) ∈ L`.

For a representation `π` of a monoid with a topology on `W`, applied to the orbit `g ↦ π g w`, this
says that continuity of the matrix coefficients `g ↦ f (π g w)` gives continuity of the
`L`-valued coefficients `g ↦ μ (π g w)`.

Over a field whose points are closed, the preimage of every subspace under a map `v : X → W`
that is continuous through its linear forms is closed, for `W` of any dimension: it is cut out by
the equations `f (v x) = 0` for the linear forms `f` annihilating the subspace.

## Main results

* `LinearMap.continuous_comp_of_forall_dual`: a map into a finite projective module that is
  continuous through every linear form stays continuous after any linear map into a module with
  continuous addition and continuous scalar multiplication in the scalar.
* `Submodule.isClosed_preimage_of_forall_dual`: the preimage of a subspace under a map that is
  continuous through every linear form is closed.
-/

public section

/-- On a finite projective `K`-module `W`, if every composite `x ↦ f (v x)` of `v : X → W` with a
linear form `f : Module.Dual K W` is continuous, then so is `x ↦ μ (v x)` for every `K`-linear map
`μ : W → L` into a `K`-module with continuous addition in which every map `a ↦ a • b` is
continuous. -/
theorem LinearMap.continuous_comp_of_forall_dual {K W L X : Type*} [Semiring K]
    [TopologicalSpace K] [AddCommMonoid W] [Module K W] [Module.Projective K W]
    [Module.Finite K W] [AddCommMonoid L] [Module K L] [TopologicalSpace L] [ContinuousAdd L]
    [TopologicalSpace X] (hsmul : ∀ b : L, Continuous fun a : K => a • b) (μ : W →ₗ[K] L)
    {v : X → W} (hv : ∀ f : Module.Dual K W, Continuous fun x => f (v x)) :
    Continuous fun x => μ (v x) := by
  obtain ⟨n, b, φ, hb⟩ := TauCeti.exists_sum_dual_smul_eq (R := K) (M := W)
  have h : ∀ x, μ (v x) = ∑ j, φ j (v x) • μ (b j) := fun x => by
    conv_lhs => rw [← hb (v x)]
    simp only [map_sum, map_smul]
  simp only [h]
  exact continuous_finsetSum _ fun j _ => (hsmul (μ (b j))).comp (hv (φ j))

/-- Over a field `K` with a topology in which points are closed, if every composite
`x ↦ f (v x)` of `v : X → W` with a linear form `f : Module.Dual K W` is continuous, then the
preimage under `v` of every subspace `U` of `W` is closed: it is cut out by the equations
`f (v x) = 0` for the linear forms `f` annihilating `U`. -/
theorem Submodule.isClosed_preimage_of_forall_dual {K W X : Type*} [Field K] [TopologicalSpace K]
    [T1Space K] [AddCommGroup W] [Module K W] [TopologicalSpace X] (U : Submodule K W)
    {v : X → W} (hv : ∀ f : Module.Dual K W, Continuous fun x => f (v x)) :
    IsClosed (v ⁻¹' U) := by
  have h : v ⁻¹' U = ⋂ f ∈ U.dualAnnihilator, (fun x => f (v x)) ⁻¹' {0} := by
    ext x
    simp only [Set.mem_preimage, SetLike.mem_coe, Set.mem_iInter, Set.mem_singleton_iff]
    exact (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U (v x)).symm
  rw [h]
  exact isClosed_biInter fun f _ => isClosed_singleton.preimage (hv f)
