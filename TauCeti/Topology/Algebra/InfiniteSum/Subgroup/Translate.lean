/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Group

/-!
# Sums over the translates of a point by a subgroup

The translates of a point `x` of a commutative group by a subgroup `H` are written `h • x` when they
are read as the orbit of `x`, and `x / h` in a periodization. The two families differ by the
substitution `h ↦ h⁻¹`, so a function has the same product over both of them. In additive notation,
the sums of `f (h +ᵥ x)` and of `f (x - h)` agree.

## Main results

* `Subgroup.hasProd_smul_iff_hasProd_div`, `AddSubgroup.hasSum_vadd_iff_hasSum_sub`.
-/

public section

/-- The translates `h • x` of a point by a subgroup are the quotients `x / h` in another order, so a
function has the same product over both families. -/
@[to_additive /-- The translates `h +ᵥ x` of a point by an additive subgroup are the differences
`x - h` in another order, so a function has the same sum over both families. -/]
theorem Subgroup.hasProd_smul_iff_hasProd_div {G α : Type*} [CommGroup G] [CommMonoid α]
    [TopologicalSpace α] {H : Subgroup G} {f : G → α} {x : G} {a : α} :
    HasProd (fun h : H ↦ f (h • x)) a ↔ HasProd (fun h : H ↦ f (x / h)) a := by
  rw [← (Equiv.inv H).hasProd_iff]
  simp only [Function.comp_def, Equiv.inv_apply, Subgroup.smul_def, Subgroup.coe_inv, smul_eq_mul,
    inv_mul_eq_div]
