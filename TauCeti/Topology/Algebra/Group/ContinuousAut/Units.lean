/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.Group.Units
public import TauCeti.Algebra.Algebra.Unipotent
public import TauCeti.Topology.Algebra.Group.ContinuousAut.ContractingSubgroup
public import TauCeti.Topology.Algebra.Module.End.Contracting
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Contraction groups of units

Suppose geometric series converge in the algebra for ratios of norm less than one.
A unit contracts under conjugation by `s` if and only if its displacement from one
contracts under the corresponding linear map. In finite dimension over a complete
nontrivially normed field, the contracting vectors form a closed subspace.
Thus the contraction group is closed even when conjugation by `s` is not diagonalizable.
-/

public section

open ContinuousMulEquiv (contractingSubgroup mem_contractingSubgroup)
open Filter
open scoped Topology

namespace TauCeti.ContinuousAut

variable {E : Type*} [NormedRing E]

/-- Suppose geometric series converge for ratios of norm less than one. A unit belongs
to the contraction group of conjugation by `s` if and only if its displacement from
one is a contracting vector. -/
theorem mem_contractingSubgroup_conj_iff {𝕜 : Type*} [NormedField 𝕜]
    [NormedAlgebra 𝕜 E] [HasSummableGeomSeries E] {s g : Eˣ} :
    g ∈ contractingSubgroup (conj s) ↔
      (g : E) - 1 ∈ (Units.conjLinear 𝕜 s).contractingSubmodule := by
  have he (n : ℕ) : (Units.conjLinear 𝕜 s)^[n] ((g : E) - 1) =
      ((conj s)^[n] g : E) - 1 := by
    rw [← pow_apply_eq_iterate, ← map_pow, map_sub, iterate_conj]
    simp only [Units.conjLinear_apply, Units.inv_eq_val_inv, Units.val_mul, mul_one,
      Units.mul_inv]
  rw [mem_contractingSubgroup, Units.isOpenEmbedding_val.isEmbedding.tendsto_nhds_iff,
    ← tendsto_sub_nhds_zero_iff, Module.End.mem_contractingSubmodule]
  simp only [Function.comp_apply, Units.val_one, he]

/-- In a finite-dimensional normed algebra over a complete nontrivially normed field,
the contraction group of conjugation by any unit `s` is closed. -/
theorem isClosed_contractingSubgroup_conj (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [NormedAlgebra 𝕜 E] [FiniteDimensional 𝕜 E] (s : Eˣ) :
    IsClosed (contractingSubgroup (conj s) : Set Eˣ) := by
  have := FiniteDimensional.completeSpace 𝕜 E
  have he : (contractingSubgroup (conj s) : Set Eˣ) =
      (fun g : Eˣ ↦ (g : E) - 1) ⁻¹'
        ((Units.conjLinear 𝕜 s).contractingSubmodule : Set E) :=
    Set.ext fun _ ↦ mem_contractingSubgroup_conj_iff (𝕜 := 𝕜)
  rw [he]
  exact (Units.conjLinear 𝕜 s).contractingSubmodule.isClosed_of_finiteDimensional.preimage
    (Units.continuous_val.sub continuous_const)

end TauCeti.ContinuousAut
