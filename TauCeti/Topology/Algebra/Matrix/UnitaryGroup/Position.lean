/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Position.Group
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# Topology of the flag-lowering and position subgroups

Let `v : Matrix n (Fin (d + 1)) K` be a matrix over a topological field `K`. To equip the
position group with a right-invariant Radon measure and integrate matrix coefficients over it,
this file proves that the flag-lowering subgroup `TauCeti.flagLoweringSubgroup v` is closed in
`GL n K` when `K` is Hausdorff (`TauCeti.isClosed_flagLoweringSubgroup`), and hence the position
group `TauCeti.positionGroup J v` is closed in `Matrix.unitaryGroupOf J`
(`TauCeti.isClosed_positionGroup`).

When the first `d` columns `(v.submatrix id Fin.castSucc).col` are linearly independent, it also
proves that the superdiagonal sum `TauCeti.positionSum` is continuous on `TauCeti.positionGroup J v`
(`LinearIndependent.continuous_positionSum`). For a unitary position
`hP : TauCeti.IsUnitaryPosition J J' d v i₀` with Hermitian nonsingular forms `J` and `J'`
(`hJ`, `hJu`, `hJ'`, `hJ'u`), the induced group homomorphism
`hP.inducedHom hJ hJu hJ' hJ'u : positionGroup J v →* Matrix.unitaryGroupOf J'` is continuous
(`TauCeti.IsUnitaryPosition.continuous_inducedHom`).

## Main results

* `TauCeti.isClosed_flagLoweringSubgroup`: `flagLoweringSubgroup v` is closed in `GL n K`.
* `TauCeti.isClosed_positionGroup`: `positionGroup J v` is closed in `Matrix.unitaryGroupOf J`.
* `LinearIndependent.continuous_positionSum`: `positionSum` is continuous on `positionGroup J v`.
* `TauCeti.IsUnitaryPosition.continuous_inducedHom`: `hP.inducedHom hJ hJu hJ' hJ'u` is continuous.

## Provenance

* <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0, Copyright 2026 Anthropic, PBC): `TauCeti.isClosed_positionGroup` is adapted from
  `New.DiscreteSeries.isClosed_positionGroup`
  (`src/New/Appendix/DiscreteSeries/PositionGroup.lean`),
  generalized from `ℂ` and `IsPosition` to any Hausdorff topological field and arbitrary `v`, with
  the companion `isClosed_flagLoweringSubgroup`, `LinearIndependent.continuous_positionSum`, and
  `IsUnitaryPosition.continuous_inducedHom`.
-/

public section

open Matrix

namespace TauCeti

variable {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
  {n : Type*} [Fintype n] [DecidableEq n] {d : ℕ} {v : Matrix n (Fin (d + 1)) K}

/-- Over a Hausdorff topological field `K`, `flagLoweringSubgroup v` is a closed subgroup of
`GL n K` for any matrix `v : Matrix n (Fin (d + 1)) K`. -/
theorem isClosed_flagLoweringSubgroup [T2Space K] :
    IsClosed (flagLoweringSubgroup v : Set (GL n K)) := by
  let S (b : Fin (d + 1)) : Submodule K (n → K) :=
    Submodule.span K (Set.range fun a : {a : Fin d // a.val < b.val} ↦ v.col a.val.castSucc)
  have h_eq : (flagLoweringSubgroup v : Set (GL n K)) =
      ⋂ b : Fin (d + 1), {g : GL n K | (((g : Matrix n n K) - 1) * v).col b ∈ S b} := by
    ext g
    simpa only [SetLike.mem_coe, mem_flagLoweringSubgroup_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      using exists_lowersFlag_iff_col_mem_span (v := v) (Y := (g : Matrix n n K) - 1)
  rw [h_eq]
  refine isClosed_iInter fun b ↦ ?_
  exact (S b).isClosed_of_isModuleTopology.preimage (by fun_prop)

/-- Over a Hausdorff topological field `K` with involution, `positionGroup J v` is a closed
subgroup of `Matrix.unitaryGroupOf J` for any matrix `v : Matrix n (Fin (d + 1)) K`. -/
theorem isClosed_positionGroup [StarRing K] [T2Space K] {J : Matrix n n K} :
    IsClosed (positionGroup J v : Set (unitaryGroupOf J)) := by
  have h_eq : (positionGroup J v : Set (unitaryGroupOf J)) =
      Subtype.val ⁻¹' (flagLoweringSubgroup v : Set (GL n K)) :=
    Set.ext fun g ↦ by simp
  rw [h_eq]
  exact (isClosed_flagLoweringSubgroup (v := v)).preimage continuous_subtypeVal

/-- For a unitary position `(v, i₀)` with Hermitian nonsingular forms `J` and `J'` over a
topological field `K` with involution, the induced homomorphism
`hP.inducedHom hJ hJu hJ' hJ'u : positionGroup J v →* Matrix.unitaryGroupOf J'` is continuous. -/
@[fun_prop]
theorem IsUnitaryPosition.continuous_inducedHom [StarRing K] {m : Type*} [Fintype m] [DecidableEq m]
    {J : Matrix n n K} {J' : Matrix m m K} {i₀ : Matrix n m K}
    (hP : IsUnitaryPosition J J' d v i₀) (hJ : J.IsHermitian) (hJu : IsUnit J.det)
    (hJ' : J'.IsHermitian) (hJ'u : IsUnit J'.det) :
    Continuous (hP.inducedHom hJ hJu hJ' hJ'u) := by
  refine Continuous.subtype_mk (Continuous.of_coeHom_comp
    (f := (unitaryGroupOf J').subtype.comp (hP.inducedHom hJ hJu hJ' hJ'u)) ?_) _
  have hval : Continuous (fun g : positionGroup J v ↦ ((g.val : GL n K) : Matrix n n K)) :=
    (unitaryGroupOf.continuous_val (A := J)).comp continuous_subtypeVal
  exact (((continuous_const (y := formAdjoint J' J i₀)).matrix_mul hval).matrix_mul
    (continuous_const (y := i₀))).congr fun g ↦ (hP.coe_inducedHom hJ hJu hJ' hJ'u g).symm

end TauCeti

/-- When the first `d` columns of `v` are linearly independent over a topological field `K` with
involution, `positionSum` is continuous on `positionGroup J v`. -/
@[fun_prop]
theorem LinearIndependent.continuous_positionSum {K : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [StarRing K] {n : Type*} [Fintype n] [DecidableEq n] {d : ℕ}
    {v : Matrix n (Fin (d + 1)) K} {J : Matrix n n K}
    (hv : LinearIndependent K (v.submatrix id Fin.castSucc).col) :
    Continuous (TauCeti.positionSum (J := J) (v := v)) := by
  obtain ⟨Z, hZ⟩ := Matrix.exists_mul_eq_one_of_linearIndependent_col hv
  have h_eq : TauCeti.positionSum (J := J) (v := v) = fun g : TauCeti.positionGroup J v ↦
      ∑ a : Fin d, (Z * ((((g.val : GL n K) : Matrix n n K) - 1) * v) :
        Matrix (Fin d) (Fin (d + 1)) K) a a.succ := by
    funext g
    obtain ⟨N, -, hN, hσ⟩ := TauCeti.lowersFlag_iff.mp (TauCeti.lowersFlag_positionSum g)
    have hN_eq : N = Z * ((((g.val : GL n K) : Matrix n n K) - 1) * v) := by
      simp only [hN, ← Matrix.mul_assoc Z, hZ, Matrix.one_mul]
    rw [← hσ, hN_eq]
  rw [h_eq]
  fun_prop
