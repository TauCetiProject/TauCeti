/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Idempotents
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Algebra.MulAction
public import TauCeti.Algebra.Algebra.IdempotentCut
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Algebra.Module.Basic

/-!
# Recovering a unit from its cuts along orthogonal idempotents

Let `A` be a topological algebra over a commutative topological ring `R`, and let `e i` be
orthogonal idempotents of `R` whose sum converges to `1`. A unit `x` of `A` is the limit of the
finite products of its cuts `e i • x + (1 - e i) • 1` (`IsIdempotentElem.cut`). Hence a closed
subgroup of `Aˣ` containing every cut of `x` contains `x`
(`OrthogonalIdempotents.mem_of_forall_unitsMap_cut_mem`).

To show that such a subgroup contains the cuts of `x`, one can work one factor at a time: if it is
the closure of the commutator subgroup, `IsIdempotentElem.unitsMap_cut_mem_commutator` applies.

## Main results

* `OrthogonalIdempotents.mem_of_forall_unitsMap_cut_mem`: a closed subgroup of units containing
  all the cuts of a unit contains that unit.
-/

public section

open Filter Topology

namespace OrthogonalIdempotents

variable {ι R A : Type*} [CommRing R] [TopologicalSpace R] [Ring A] [TopologicalSpace A]
  [ContinuousAdd A] [Algebra R A] [ContinuousSMul R A] {e : ι → R}

/-- **A unit is determined by its cuts, up to closure.** Let `e i` be orthogonal idempotents of `R`
with sum `1`. A closed subgroup of `Aˣ` that contains the cut of `x` along every `e i` contains
`x`. -/
theorem mem_of_forall_unitsMap_cut_mem (he : OrthogonalIdempotents e) (h1 : HasSum e 1)
    {H : Subgroup Aˣ} (hH : IsClosed (H : Set Aˣ)) {x : Aˣ}
    (hx : ∀ i, Units.map (he.idem i).cut x ∈ H) : x ∈ H := by
  classical
  have hS (S : Finset ι) : Units.map (he.isIdempotentElem_sum (s := S)).cut x ∈ H := by
    induction S using Finset.induction_on with
    | empty =>
      convert H.one_mem
      ext
      simp
    | insert i S hi ih =>
      convert H.mul_mem (hx i) ih using 1
      ext
      rw [Units.val_mul, Units.coe_map, Units.coe_map, Units.coe_map,
        (he.idem i).cut_mul_cut_of_mul_eq_zero _ (he.mul_sum_of_notMem hi)]
      simp only [IsIdempotentElem.cut_apply, Finset.sum_insert hi]
  have : ContinuousNeg A := .of_continuousConstSMul R A
  have : IsTopologicalAddGroup A := {}
  have hlim (y : A) :
      Tendsto (fun S : Finset ι ↦ (he.isIdempotentElem_sum (s := S)).cut y) atTop (𝓝 y) := by
    have h : Tendsto (fun S : Finset ι ↦ ∑ i ∈ S, e i) atTop (𝓝 1) := by
      rwa [HasSum, SummationFilter.unconditional_filter] at h1
    have := (h.smul_const y).add ((tendsto_const_nhds (x := (1 : A))).sub (h.smul_const (1 : A)))
    simpa [sub_smul] using this
  have hxt : Tendsto (fun S : Finset ι ↦ Units.map (he.isIdempotentElem_sum (s := S)).cut x)
      atTop (𝓝 x) := by
    refine Units.isInducing_embedProduct.tendsto_nhds_iff.mpr ?_
    simp only [Function.comp_def, Units.embedProduct_apply, Units.coe_map, Units.coe_map_inv]
    exact (hlim x).prodMk_nhds ((MulOpposite.continuous_op.tendsto _).comp (hlim ↑x⁻¹))
  exact hH.mem_of_tendsto hxt (.of_forall hS)

end OrthogonalIdempotents
