/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.RestrictedProduct.Basic

/-!
# The restricted product of a family of products of two groups

A restricted product of groups `G i × K i` with respect to subgroups `U i × V i` is the product of
the restricted products of the `G i` with respect to the `U i` and of the `K i` with respect to the
`V i`, for any filter. For the cofinite filter, the subgroup of integral points splits accordingly.
For instance, when the points of a group over every `ℚ_p` split as a product `G p × K p`, compatibly
with the integral points, so do its points over the finite adeles.

The subgroups are given as elements of `Subgroup (G i)`, as in `TauCeti.integralSubgroup`, so that
the coordinate lemmas are found by `simp`. For a family `U i : S i` in any `SubgroupClass`, apply
the results to `Subgroup.ofClass (U i)`. Everything here is also stated for additive groups
(`TauCeti.addRestrictedProductProd`, …).

For a finite family of restricted products over the same index type, see
`TauCeti.piRestrictedProduct`. For a restricted product over a sum of two index types, see
`TauCeti.restrictedProductSum`.

## Main definitions

* `TauCeti.restrictedProductProd`: the isomorphism.

## Main results

* `TauCeti.restrictedProductProd_mem_prod_integralSubgroup_iff`: it carries the integral points to
  the product of the integral points.

## References

* A. Weil, *Basic Number Theory*, Chapter IV, §1.
-/

public section

open scoped RestrictedProduct

namespace TauCeti

variable {ι : Type*} {G K : ι → Type*} [∀ i, Group (G i)] [∀ i, Group (K i)]
  {𝓕 : Filter ι} (U : ∀ i, Subgroup (G i)) (V : ∀ i, Subgroup (K i))

/-- **The restricted product of the `G i × K i` with respect to the `U i × V i` is the product of
the two restricted products**, by separating the components of each coordinate. -/
@[to_additive addRestrictedProductProd /-- **The additive restricted product of the `G i × K i`
with respect to the `U i × V i` is the product of the two additive restricted products**, by
separating the components of each coordinate. -/]
def restrictedProductProd :
    (Πʳ i, [G i × K i, ((U i).prod (V i) : Set (G i × K i))]_[𝓕]) ≃*
      (Πʳ i, [G i, (U i : Set (G i))]_[𝓕]) × Πʳ i, [K i, (V i : Set (K i))]_[𝓕] where
  toFun x := (⟨fun i ↦ (x i).1, x.eventually.mono fun _ h ↦ (Subgroup.mem_prod.mp h).1⟩,
    ⟨fun i ↦ (x i).2, x.eventually.mono fun _ h ↦ (Subgroup.mem_prod.mp h).2⟩)
  invFun y := ⟨fun i ↦ (y.1 i, y.2 i), (y.1.eventually.and y.2.eventually).mono fun _ h ↦
    Subgroup.mem_prod.mpr h⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- The first components of the coordinates. -/
@[to_additive (attr := simp) addRestrictedProductProd_apply_fst
  /-- The first components of the coordinates. -/]
theorem restrictedProductProd_apply_fst
    (x : Πʳ i, [G i × K i, ((U i).prod (V i) : Set (G i × K i))]_[𝓕]) (i : ι) :
    (restrictedProductProd U V x).1 i = (x i).1 :=
  (rfl)

/-- The second components of the coordinates. -/
@[to_additive (attr := simp) addRestrictedProductProd_apply_snd
  /-- The second components of the coordinates. -/]
theorem restrictedProductProd_apply_snd
    (x : Πʳ i, [G i × K i, ((U i).prod (V i) : Set (G i × K i))]_[𝓕]) (i : ι) :
    (restrictedProductProd U V x).2 i = (x i).2 :=
  (rfl)

/-- The coordinates of the element with given components. -/
@[to_additive (attr := simp) addRestrictedProductProd_symm_apply
  /-- The coordinates of the element with given components. -/]
theorem restrictedProductProd_symm_apply
    (y : (Πʳ i, [G i, (U i : Set (G i))]_[𝓕]) × Πʳ i, [K i, (V i : Set (K i))]_[𝓕]) (i : ι) :
    (restrictedProductProd U V).symm y i = (y.1 i, y.2 i) :=
  (rfl)

/-- `restrictedProductProd` carries the integral points to the product of the integral points. -/
@[to_additive (attr := simp) addRestrictedProductProd_mem_prod_integralAddSubgroup_iff
  /-- `addRestrictedProductProd` carries the integral points to the product of the integral
  points. -/]
theorem restrictedProductProd_mem_prod_integralSubgroup_iff
    (x : Πʳ i, [G i × K i, ((U i).prod (V i) : Set (G i × K i))]) :
    restrictedProductProd U V x ∈ (integralSubgroup U).prod (integralSubgroup V) ↔
      x ∈ integralSubgroup fun i ↦ (U i).prod (V i) := by
  simp only [Subgroup.mem_prod, mem_integralSubgroup, restrictedProductProd_apply_fst,
    restrictedProductProd_apply_snd, forall_and]

/-- An element supported at one index has its components supported there. -/
@[to_additive (attr := simp) addRestrictedProductProd_single
  /-- An element supported at one index has its components supported there. -/]
theorem restrictedProductProd_mulSingle [DecidableEq ι] (i : ι) (g : G i × K i) :
    restrictedProductProd U V (RestrictedProduct.mulSingle (fun i ↦ (U i).prod (V i)) i g) =
      (RestrictedProduct.mulSingle U i g.1, RestrictedProduct.mulSingle V i g.2) := by
  refine Prod.ext (RestrictedProduct.ext _ _ fun j ↦ ?_) (RestrictedProduct.ext _ _ fun j ↦ ?_) <;>
  · obtain rfl | hj := eq_or_ne j i
    · simp
    · simp [Pi.mulSingle_eq_of_ne hj]

end TauCeti
