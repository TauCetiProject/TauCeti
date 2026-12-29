/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.RingTheory.Idempotents
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Algebra.MulAction
public import TauCeti.Algebra.Algebra.IdempotentCut
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Algebra.Module.Basic

/-!
# Recovering a unit from its cuts along orthogonal idempotents

Let `A` be a topological algebra over a commutative topological ring `R`, and let `e i` be
orthogonal idempotents of `R` whose sum converges to `1`. A unit `x` of `A` is the limit of the
finite products of its cuts `e i • x + (1 - e i) • 1` (`IsIdempotentElem.cut`). Hence a closed
subgroup of `Aˣ` containing every cut of `x` contains `x`
(`OrthogonalIdempotents.mem_of_forall_unitsMap_cut_mem`).

The cuts themselves are controlled one factor at a time. If `f : A →+* B` is surjective and `e`
kills its kernel, then the cut of `x` along `e` is a product of commutators in `Aˣ` as soon as
`f x` is one in `Bˣ` (`IsIdempotentElem.unitsMap_cut_mem_commutator`). Together, for a restricted
product of rings, they place a unit whose components are products of commutators in the closure of
the commutator subgroup.

## Main results

* `IsIdempotentElem.unitsMap_cut_mem_commutator`: commutators lift along a surjection to cuts.
* `IsIdempotentElem.cut_mul_cut_of_mul_eq_zero`: cuts along orthogonal idempotents multiply to the
  cut along the sum.
* `OrthogonalIdempotents.mem_of_forall_unitsMap_cut_mem`: a closed subgroup of units containing
  all the cuts of a unit contains that unit.
-/

public section

open Filter Topology

namespace IsIdempotentElem

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] {e : R}

/-- **Lifting commutators to a cut.** Let `f : A →+* B` be a surjective ring homomorphism whose
kernel is killed by the idempotent `e`. If the image of a unit `x` lies in the commutator subgroup
of `Bˣ`, then the cut of `x` along `e` lies in the commutator subgroup of `Aˣ`. -/
theorem unitsMap_cut_mem_commutator (he : IsIdempotentElem e) (f : A →+* B)
    (hf : Function.Surjective f) (hker : ∀ x, f x = 0 → e • x = 0) {x : Aˣ}
    (hx : Units.map (f : A →* B) x ∈ commutator Bˣ) :
    Units.map he.cut x ∈ commutator Aˣ := by
  have hcut {y z : A} (h : f y = f z) : he.cut y = he.cut z :=
    he.cut_eq_cut_iff.mpr <| sub_eq_zero.mp <| by
      rw [← smul_sub]
      exact hker _ (by rw [map_sub, h, sub_self])
  -- Since the cut only depends on the image under `f`, it factors through a homomorphism `B →* A`.
  let g : B →* A :=
    { toFun := fun b ↦ he.cut (Function.surjInv hf b)
      map_one' := (hcut (by simp [Function.surjInv_eq])).trans (map_one he.cut)
      map_mul' := fun b c ↦ (hcut (by simp [Function.surjInv_eq])).trans (map_mul he.cut _ _) }
  have hg : Units.map g (Units.map (f : A →* B) x) = Units.map he.cut x :=
    Units.ext (hcut (Function.surjInv_eq hf _))
  rw [← hg]
  have := Subgroup.mem_map_of_mem (Units.map g) hx
  rw [map_commutator_eq] at this
  exact Subgroup.commutator_mono le_top le_top this

/-- The product of the cuts along two orthogonal idempotents is the cut along their sum. -/
theorem cut_mul_cut_of_mul_eq_zero {e' : R} (he : IsIdempotentElem e) (he' : IsIdempotentElem e')
    (h : e * e' = 0) (x : A) :
    he.cut x * he'.cut x = (he.add he' (by rw [mul_comm e' e, h, add_zero])).cut x := by
  simp only [cut_apply, mul_add, add_mul, smul_mul_smul_comm, mul_one, one_mul, h, zero_smul]
  rw [show e * (1 - e') = e by linear_combination -h,
    show (1 - e) * e' = e' by linear_combination -h,
    show (1 - e) * (1 - e') = 1 - (e + e') by linear_combination h]
  module

end IsIdempotentElem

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
      have h0 : e i * ∑ j ∈ S, e j = 0 := by
        rw [Finset.mul_sum]
        exact Finset.sum_eq_zero fun j hj ↦ he.ortho (ne_of_mem_of_not_mem hj hi).symm
      rw [Units.val_mul, Units.coe_map, Units.coe_map, Units.coe_map,
        (he.idem i).cut_mul_cut_of_mul_eq_zero _ h0]
      simp only [IsIdempotentElem.cut_apply, Finset.sum_insert hi]
  have : ContinuousNeg A := .of_continuousConstSMul R A
  have : IsTopologicalAddGroup A := {}
  have hlim (y : A) :
      Tendsto (fun S : Finset ι ↦ (he.isIdempotentElem_sum (s := S)).cut y) atTop (𝓝 y) := by
    have h : Tendsto (fun S : Finset ι ↦ ∑ i ∈ S, e i) atTop (𝓝 1) := h1
    have := (h.smul_const y).add ((tendsto_const_nhds (x := (1 : A))).sub (h.smul_const (1 : A)))
    simpa [sub_smul] using this
  have hxt : Tendsto (fun S : Finset ι ↦ Units.map (he.isIdempotentElem_sum (s := S)).cut x)
      atTop (𝓝 x) :=
    Units.isInducing_embedProduct.tendsto_nhds_iff.mpr <|
      (hlim x).prodMk_nhds ((MulOpposite.continuous_op.tendsto _).comp (hlim ↑x⁻¹))
  exact hH.mem_of_tendsto hxt (.of_forall hS)

end OrthogonalIdempotents
