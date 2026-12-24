/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Position.Group
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# Topology of the flag-lowering and position subgroups

Let `v : Matrix n (Fin (d + 1)) K` be a matrix over a topological division ring `K`. To equip the
position group with a right-invariant Radon measure and integrate matrix coefficients over it,
this file proves that the flag-lowering subgroup `TauCeti.flagLoweringSubgroup v` is closed in
`GL n K` when `K` is Hausdorff (`TauCeti.isClosed_flagLoweringSubgroup`), and hence the position
group `TauCeti.positionGroup J v` is closed in `Matrix.unitaryGroupOf J`
(`TauCeti.isClosed_positionGroup`).

Over a topological field, it also proves that the superdiagonal sum `TauCeti.positionSum` is
continuous on `TauCeti.positionGroup J v` (`TauCeti.continuous_positionSum`). For a unitary position
`hP : TauCeti.IsUnitaryPosition J J' d v i₀` with Hermitian nonsingular forms `J` and `J'`
(`hJ`, `hJu`, `hJ'`, `hJ'u`), the induced group homomorphism
`hP.inducedHom hJ hJu hJ' hJ'u : positionGroup J v →* Matrix.unitaryGroupOf J'` is continuous
(`TauCeti.IsUnitaryPosition.continuous_inducedHom`).

## Main results

* `TauCeti.isClosed_flagLoweringSubgroup`: `flagLoweringSubgroup v` is closed in `GL n K`.
* `TauCeti.isClosed_positionGroup`: `positionGroup J v` is closed in `Matrix.unitaryGroupOf J`.
* `TauCeti.continuous_positionSum`: `positionSum` is continuous on `positionGroup J v`.
* `TauCeti.IsUnitaryPosition.continuous_inducedHom`: `hP.inducedHom hJ hJu hJ' hJ'u` is continuous.

## Provenance

* <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0, Copyright 2026 Anthropic, PBC): `TauCeti.isClosed_positionGroup` is adapted from
  `New.DiscreteSeries.isClosed_positionGroup`
  (`src/New/Appendix/DiscreteSeries/PositionGroup.lean`),
  generalized from `ℂ` and `IsPosition` to any Hausdorff topological division ring and
  arbitrary `v`, with the companion `isClosed_flagLoweringSubgroup`, `continuous_positionSum`, and
  `IsUnitaryPosition.continuous_inducedHom`.
-/

public section

open Matrix

namespace TauCeti

section DivisionRing

variable {K : Type*} [DivisionRing K] [TopologicalSpace K] [IsTopologicalRing K]
  {n : Type*} [Fintype n] [DecidableEq n] {d : ℕ} {v : Matrix n (Fin (d + 1)) K}

/-- Over a Hausdorff topological division ring `K`, `flagLoweringSubgroup v` is a closed subgroup of
`GL n K` for any matrix `v : Matrix n (Fin (d + 1)) K`. -/
theorem isClosed_flagLoweringSubgroup [T2Space K] :
    IsClosed (flagLoweringSubgroup v : Set (GL n K)) := by
  let S (b : Fin (d + 1)) : Submodule Kᵐᵒᵖ (n → K) :=
    Submodule.span Kᵐᵒᵖ
      (Set.range fun a : {a : Fin d // a.val < b.val} ↦ v.col a.val.castSucc)
  have h_eq : (flagLoweringSubgroup v : Set (GL n K)) =
      ⋂ b : Fin (d + 1), {g : GL n K | (((g : Matrix n n K) - 1) * v).col b ∈ S b} := by
    ext g
    simpa only [SetLike.mem_coe, mem_flagLoweringSubgroup_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      using exists_lowersFlag_iff_col_mem_span (v := v) (Y := (g : Matrix n n K) - 1)
  rw [h_eq]
  refine isClosed_iInter fun b ↦ ?_
  exact (S b).isClosed_of_isModuleTopology.preimage (by fun_prop)

/-- Over a Hausdorff topological division ring `K` with involution, `positionGroup J v` is a closed
subgroup of `Matrix.unitaryGroupOf J` for any matrix `v : Matrix n (Fin (d + 1)) K`. -/
theorem isClosed_positionGroup [StarRing K] [T2Space K] {J : Matrix n n K} :
    IsClosed (positionGroup J v : Set (unitaryGroupOf J)) := by
  have h_eq : (positionGroup J v : Set (unitaryGroupOf J)) =
      Subtype.val ⁻¹' (flagLoweringSubgroup v : Set (GL n K)) :=
    Set.ext fun g ↦ by simp
  rw [h_eq]
  exact (isClosed_flagLoweringSubgroup (v := v)).preimage continuous_subtypeVal

end DivisionRing

section Field

variable {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K] [StarRing K]
  {n : Type*} [Fintype n] [DecidableEq n] {d : ℕ} {v : Matrix n (Fin (d + 1)) K}
  {J : Matrix n n K}

/-- Over a topological field `K` with involution, `positionSum` is continuous on `positionGroup J v`
for any matrix `v : Matrix n (Fin (d + 1)) K`. -/
@[fun_prop]
theorem continuous_positionSum : Continuous (positionSum (J := J) (v := v)) := by
  obtain ⟨ψ, c, h⟩ := exists_positionSum_eq_linearMap_add J v
  have hψ : Continuous ψ := IsModuleTopology.continuous_of_linearMap ψ
  rw [funext h]
  fun_prop

/-- For a unitary position `(v, i₀)` with Hermitian nonsingular forms `J` and `J'` over a
topological field `K` with involution, the induced homomorphism
`hP.inducedHom hJ hJu hJ' hJ'u : positionGroup J v →* Matrix.unitaryGroupOf J'` is continuous. -/
@[fun_prop]
theorem IsUnitaryPosition.continuous_inducedHom {m : Type*} [Fintype m] [DecidableEq m]
    {J' : Matrix m m K} {i₀ : Matrix n m K}
    (hP : IsUnitaryPosition J J' d v i₀) (hJ : J.IsHermitian) (hJu : IsUnit J.det)
    (hJ' : J'.IsHermitian) (hJ'u : IsUnit J'.det) :
    Continuous (hP.inducedHom hJ hJu hJ' hJ'u) := by
  refine Continuous.subtype_mk (Continuous.of_coeHom_comp
    (f := (unitaryGroupOf J').subtype.comp (hP.inducedHom hJ hJu hJ' hJ'u)) ?_) _
  have hval : Continuous (fun g : positionGroup J v ↦ ((g.val : GL n K) : Matrix n n K)) :=
    (unitaryGroupOf.continuous_val (A := J)).comp continuous_subtypeVal
  exact (((continuous_const (y := formAdjoint J' J i₀)).matrix_mul hval).matrix_mul
    (continuous_const (y := i₀))).congr fun g ↦ (hP.coe_inducedHom hJ hJu hJ' hJ'u g).symm

end Field

end TauCeti
