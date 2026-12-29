/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Update
public import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
import TauCeti.Data.Finset.Update
import TauCeti.Topology.Algebra.RestrictedProduct.Box
import TauCeti.Topology.Algebra.RestrictedProduct.ContinuousRng

/-!
# Overwriting finitely many coordinates of a point of a restricted product

Overwriting the coordinates of a point of `Πʳ i, [R i, A i]` at a finite set `S` of indices by
arbitrary elements of the factors gives another point of the restricted product. For a fixed point
this is a continuous section of the restriction of coordinates to `S`, for arbitrary reference sets
`A i`. It preserves the set of points whose coordinates outside `S` lie in the reference sets, which
is clopen when the reference sets outside `S` are.

## Main definitions

* `RestrictedProduct.updateFinset x S y`: the point with the coordinates of `y` in `S` and those of
  `x` outside `S`, that is `Function.updateFinset` for restricted products.

## Main results

* `RestrictedProduct.continuous_updateFinset`: the point `updateFinset x S y` depends continuously
  on `y`.
* `RestrictedProduct.isClopen_forall_imp_mem`: the points whose coordinates at a given set of
  indices lie in the reference sets form a clopen set, if these reference sets are clopen.
-/

public section

open Filter Set
open scoped RestrictedProduct

namespace RestrictedProduct

variable {ι : Type*} {R : ι → Type*} {A : ∀ i, Set (R i)}

section Update

variable [DecidableEq ι]

/-- The point of a restricted product with the coordinates of `y` in the finite set `S` and the
coordinates of `x` outside `S`. -/
def updateFinset (x : Πʳ i, [R i, A i]) (S : Finset ι) (y : ∀ i : S, R i) : Πʳ i, [R i, A i] :=
  ⟨Function.updateFinset x S y, (x.eventually.and S.eventually_cofinite_notMem).mono fun i hi ↦ by
    rw [Function.updateFinset_apply_of_notMem hi.2]
    exact hi.1⟩

/-- The coordinates of `updateFinset x S y` are given by `Function.updateFinset`. -/
theorem coe_updateFinset (x : Πʳ i, [R i, A i]) (S : Finset ι) (y : ∀ i : S, R i) :
    ⇑(updateFinset x S y) = Function.updateFinset x S y :=
  (rfl)

/-- In `S`, the coordinates of `updateFinset x S y` are those of `y`. -/
@[simp]
theorem updateFinset_apply_of_mem (x : Πʳ i, [R i, A i]) {S : Finset ι} (y : ∀ i : S, R i) {i : ι}
    (hi : i ∈ S) : updateFinset x S y i = y ⟨i, hi⟩ := by
  rw [coe_updateFinset, Function.updateFinset_apply_of_mem hi]

/-- Outside `S`, the coordinates of `updateFinset x S y` are those of `x`. -/
@[simp]
theorem updateFinset_apply_of_notMem (x : Πʳ i, [R i, A i]) {S : Finset ι} (y : ∀ i : S, R i)
    {i : ι} (hi : i ∉ S) : updateFinset x S y i = x i := by
  rw [coe_updateFinset, Function.updateFinset_apply_of_notMem hi]

/-- The restriction of `updateFinset x S y` to `S` is `y`. -/
@[simp]
theorem restrict_updateFinset (x : Πʳ i, [R i, A i]) (S : Finset ι) (y : ∀ i : S, R i) :
    S.restrict (updateFinset x S y) = y := by
  rw [coe_updateFinset, Function.restrict_updateFinset]

/-- Overwriting the coordinates of `x` in `S` by themselves gives `x`. -/
@[simp]
theorem updateFinset_restrict (x : Πʳ i, [R i, A i]) (S : Finset ι) :
    updateFinset x S (S.restrict x) = x :=
  DFunLike.coe_injective <| by rw [coe_updateFinset, Function.updateFinset_restrict]

/-- The point `updateFinset x S y` depends continuously on `y`. -/
@[fun_prop]
theorem continuous_updateFinset [∀ i, TopologicalSpace (R i)] (x : Πʳ i, [R i, A i])
    (S : Finset ι) : Continuous (updateFinset x S) := by
  -- All values lie in the principal stage of the indices outside `S` at which `x` is integral.
  refine (TauCeti.continuous_restrictedProduct_iff_of_forall_mem (T := {i | x i ∈ A i ∧ i ∉ S})
    (le_principal_iff.2 (x.eventually.and S.eventually_cofinite_notMem)) fun y i hi ↦ by
      rw [updateFinset_apply_of_notMem x y hi.2]
      exact hi.1).2 (continuous_pi fun i ↦ ?_)
  by_cases hi : i ∈ S
  · simpa only [updateFinset_apply_of_mem x _ hi] using continuous_apply _
  · simpa only [updateFinset_apply_of_notMem x _ hi] using continuous_const

end Update

/-- If the reference sets `A i` are clopen for all `i` satisfying `p`, the points `x` with
`x i ∈ A i` for all such `i` form a clopen subset of the restricted product. -/
theorem isClopen_forall_imp_mem [∀ i, TopologicalSpace (R i)] {p : ι → Prop}
    (hA : ∀ i, p i → IsClopen (A i)) :
    IsClopen {x : Πʳ i, [R i, A i] | ∀ i, p i → x i ∈ A i} := by
  classical
  have h : {x : Πʳ i, [R i, A i] | ∀ i, p i → x i ∈ A i} =
      box fun i ↦ if p i then A i else univ := by
    ext x
    rw [mem_box]
    refine forall_congr' fun i ↦ ?_
    by_cases hi : p i <;> simp [hi]
  have hC (i) : IsClopen (if p i then A i else univ) := by
    split_ifs with hi
    exacts [hA i hi, isClopen_univ]
  rw [h]
  exact ⟨isClosed_box fun i ↦ (hC i).isClosed, isOpen_box (fun i ↦ (hC i).isOpen)
    (.of_forall fun i ↦ by split_ifs <;> simp)⟩

end RestrictedProduct
