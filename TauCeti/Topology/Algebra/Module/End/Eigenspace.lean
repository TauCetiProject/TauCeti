/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import TauCeti.Topology.Sets.OuterInnerLimit
import Mathlib.LinearAlgebra.Finsupp.Span
import TauCeti.LinearAlgebra.End.Basic

/-!
# Invariance of subspaces under a map with nonnegative eigenvalues

Suppose each vector of a subspace `D` is a finite sum of eigenvectors with nonnegative
eigenvalues. If the inner limit of the images of `D` under successive powers of `F` lies
in `D`, then `F` maps `D` into itself.

For each such sum, divide the iterates by powers of the largest positive eigenvalue.
All terms with smaller eigenvalues tend to zero. Thus the leading component belongs to
`D`. Subtract that component and repeat. A component of weight zero maps to zero.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §10. The application
  uses the Lie algebras of the stabilizers of component measures.
-/

public section

open Filter Module Module.End
open scoped Topology

namespace LinearMap

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [Archimedean 𝕜]
  [TopologicalSpace 𝕜] [OrderTopology 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousSMul 𝕜 E] {F : Module.End 𝕜 E}

/-- The iterates divided by powers of `a` tend to zero on the sum of eigenspaces
whose eigenvalues have absolute value less than `|a|`. -/
theorem tendsto_inv_pow_smul_pow_apply_of_mem_iSup_eigenspace
    {a : 𝕜} {x : E} (hx : x ∈ ⨆ r ∈ {r : 𝕜 | |r| < |a|}, F.eigenspace r) :
    Tendsto (fun n : ℕ ↦ (a ^ n)⁻¹ • (F ^ n) x) atTop (𝓝 0) := by
  rw [iSup_subtype'] at hx
  refine Submodule.iSup_induction _ (motive := fun y ↦
    Tendsto (fun n : ℕ ↦ (a ^ n)⁻¹ • (F ^ n) y) atTop (𝓝 0)) hx ?_ ?_ ?_
  · intro r y hy
    have hr : |r.val| < |a| := r.property
    have ha : 0 < |a| := lt_of_le_of_lt (abs_nonneg _) hr
    have ht : Tendsto (fun n : ℕ ↦ (r.val / a) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_iff.mpr (by rw [abs_div, div_lt_one ha]; exact hr)
    simpa only [Module.End.pow_apply_of_eq_smul (mem_eigenspace_iff.mp hy), smul_smul,
      div_pow, div_eq_inv_mul, mul_pow, inv_pow, zero_smul] using ht.smul_const y
  · simp only [map_zero, smul_zero]; exact tendsto_const_nhds
  · intro y z hy hz
    simpa only [map_add, smul_add, add_zero] using hy.add hz

/-- Suppose `D` lies in the sum of the nonnegative eigenspaces. If the inner limit of
the images of `D` under the powers of `F` lies in `D`, then `F` maps `D` into itself. -/
theorem mapsTo_of_le_iSup_eigenspace_of_innerLimit_subset {D : Submodule 𝕜 E}
    (hs : D ≤ ⨆ r : 𝕜, ⨆ (_ : 0 ≤ r), F.eigenspace r)
    (h : TauCeti.innerLimit atTop (fun n : ℕ ↦ (D.map (F ^ n) : Set E)) ⊆ D) :
    Set.MapsTo F (D : Set E) D := by
  classical
  rw [iSup_subtype'] at hs
  intro x hx
  obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.mp (hs hx)
  induction s using Finset.induction_on_max generalizing x with
  | empty =>
    simp only [Finset.notMem_empty, iSup_false, iSup_bot, Submodule.mem_bot] at hs
    rw [hs, map_zero]; exact D.zero_mem
  | insert a s hlt ih =>
    rw [Finset.iSup_insert, Submodule.mem_sup] at hs
    obtain ⟨y, hy, z, hz, rfl⟩ := hs
    by_cases ha : 0 < a.val
    · have hsub : (⨆ r ∈ s, F.eigenspace r.val) ≤
          ⨆ r ∈ {r : 𝕜 | |r| < |a.val|}, F.eigenspace r :=
        iSup₂_le fun r hr ↦ le_iSup₂_of_le r.val
          (by simpa only [Set.mem_ofPred_eq, abs_of_nonneg r.property, abs_of_pos ha] using
            (Subtype.coe_lt_coe.mpr (hlt r hr))) le_rfl
      have hz' := hsub hz
      have hd : y ∈ D := by
        refine h (TauCeti.mem_innerLimit_of_tendsto
          (u := fun n ↦ (a.val ^ n)⁻¹ • (F ^ n) (y + z)) (Eventually.of_forall fun n ↦
            (D.map (F ^ n)).smul_mem _ (Submodule.mem_map_of_mem hx)) ?_)
        simp only [map_add, smul_add, Module.End.pow_apply_of_eq_smul
          (mem_eigenspace_iff.mp hy), inv_smul_smul₀ (pow_ne_zero _ ha.ne')]
        simpa only [add_zero] using
          (tendsto_inv_pow_smul_pow_apply_of_mem_iSup_eigenspace hz').const_add y
      rw [map_add, mem_eigenspace_iff.mp hy]
      exact D.add_mem (D.smul_mem _ hd) (ih (by simpa using D.sub_mem hx hd) hz)
    · have he : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun r hr ↦
        ha (lt_of_le_of_lt r.property (Subtype.coe_lt_coe.mpr (hlt r hr)))
      simp [he] at hz
      have h0 := le_antisymm (not_lt.mp ha) a.property
      simp [hz, mem_eigenspace_iff.mp hy, h0]

end LinearMap
