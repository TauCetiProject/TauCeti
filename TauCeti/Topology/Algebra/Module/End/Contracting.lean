/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Algebra.Order.Field.Basic
public import TauCeti.LinearAlgebra.Eigenspace.EigenPart.Nonpositive
import TauCeti.LinearAlgebra.End.Basic

/-!
# Contracting vectors of a linear endomorphism

The vectors whose forward iterates tend to zero form a submodule.
Over a linearly ordered field with its order topology, suppose `G` is a left inverse of `F`.
In a `T₁` topological vector space, the only vector of the nonpositive
weight space of `F` that contracts under `G` is zero. This statement does
not require a basis of eigenvectors.
-/

public section

open Filter
open scoped Topology

namespace Module.End

section Semiring

variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V] [TopologicalSpace V]
  [ContinuousAdd V] [ContinuousConstSMul R V]

/-- The submodule of vectors whose iterates under `F` tend to zero. -/
def contractingSubmodule (F : Module.End R V) : Submodule R V where
  carrier := {x | Tendsto (fun n ↦ F^[n] x) atTop (𝓝 0)}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, ← pow_apply_eq_iterate, map_zero, tendsto_const_nhds]
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq, ← pow_apply_eq_iterate, map_add] at hx hy ⊢
    simpa only [add_zero] using hx.add hy
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq, ← pow_apply_eq_iterate, map_smul] at hx ⊢
    simpa only [smul_zero] using hx.const_smul c

@[simp] theorem mem_contractingSubmodule {F : Module.End R V} {x : V} :
    x ∈ F.contractingSubmodule ↔ Tendsto (fun n ↦ F^[n] x) atTop (𝓝 0) :=
  Iff.rfl

end Semiring

/-- A left inverse of `F` contracts no nonzero vector of the nonpositive weight space
of `F`. -/
theorem disjoint_nonpositiveWeightSpace_contractingSubmodule_of_mul_eq_one
    {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [TopologicalSpace K] [OrderTopology K] [AddCommGroup V] [Module K V]
    [TopologicalSpace V] [ContinuousAdd V] [ContinuousSMul K V] [T1Space V]
    {F G : Module.End K V} (h : G * F = 1) :
    Disjoint F.nonpositiveWeightSpace G.contractingSubmodule := by
  have hi : Function.LeftInverse G F := fun x ↦ by
    simpa only [mul_apply_eq_comp, one_apply_eq_self] using DFunLike.congr_fun h x
  have hs : F.nonpositiveWeightSpace ≤ ⨆ r : K, F.eigenspace r :=
    nonpositiveWeightSpace_le_iff.mpr fun r _ ↦ le_iSup _ r
  rw [disjoint_iff_inf_le]
  refine le_of_forall_mem_eigenspace (inf_le_left.trans hs) ?_ ?_
  · intro x hx
    refine ⟨F.mem_invtSubmodule_iff_forall_mem_of_mem.mp
      F.nonpositiveWeightSpace_mem_invtSubmodule x hx.1, ?_⟩
    refine (mem_contractingSubmodule (F := G) (x := F x)).mpr ?_
    refine (tendsto_add_atTop_iff_nat 1).mp ?_
    simpa only [Function.iterate_succ_apply, hi x] using mem_contractingSubmodule.mp hx.2
  intro r x hx he
  rw [Submodule.mem_bot]
  by_cases hr : 0 < r ∧ r ≤ 1
  · have heq (n : ℕ) : r ^ n • G^[n] x = x := by
      simpa only [← pow_apply_eq_iterate, pow_apply_of_eq_smul (mem_eigenspace_iff.mp he),
        map_smul] using hi.iterate n x
    by_contra hx0
    obtain ⟨W, hW, D, hD, hWD⟩ := mem_nhds_prod_iff.mp <|
      continuous_smul.tendsto' ((0 : K), (0 : V)) 0 (zero_smul _ _)
        (compl_singleton_mem_nhds (Ne.symm hx0))
    obtain ⟨c, hc, hcW⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (nhdsWithin_le_nhds hW)
    have hg := (mem_contractingSubmodule.mp hx.2).const_smul_zero c⁻¹
    obtain ⟨n, hn⟩ := (hg.eventually (eventually_mem_set.mpr hD)).exists
    have hw : r ^ n * c ∈ W := hcW ⟨mul_nonneg (pow_nonneg hr.1.le n) hc.le,
      mul_le_of_le_one_left hc.le (pow_le_one₀ hr.1.le hr.2)⟩
    have hne : (r ^ n * c) • (c⁻¹ • G^[n] x) ≠ x := hWD (Set.mk_mem_prod hw hn)
    exact hne (by rw [mul_smul, smul_inv_smul₀ hc.ne', heq])
  · have hx' := hx.1
    rw [nonpositiveWeightSpace_def] at hx'
    exact eq_zero_of_mem_eigenPart_of_mem_eigenspace hx' he hr

end Module.End
