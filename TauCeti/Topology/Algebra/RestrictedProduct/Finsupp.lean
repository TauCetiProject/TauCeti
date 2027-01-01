/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Finsupp
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Topology.Algebra.RestrictedProduct.Basic

/-!
# Restricted products and finitely supported functions

For a constant family of groups with trivial reference subgroups, the cofinite restriction
requires precisely that only finitely many coordinates differ from the identity.
`RestrictedProduct.addEquivFinsupp` expresses this identification in additive notation.
-/

public section

open Filter
open scoped RestrictedProduct

namespace RestrictedProduct

variable (ι H : Type*) [Group H]

/-- The restricted power of a group relative to the trivial subgroup, written as finitely
supported functions in additive notation. -/
noncomputable def addEquivFinsupp :
    Additive (Πʳ _ : ι, [H, (⊥ : Subgroup H)]) ≃+ (ι →₀ Additive H) where
  toFun f := Finsupp.ofSupportFinite (fun i ↦ Additive.ofMul (f.toMul i))
    (mem_cofinite.mp (f.toMul.eventually.mono fun _ hi ↦ Subgroup.mem_bot.mp hi))
  invFun f := Additive.ofMul (RestrictedProduct.mk (fun i ↦ (f i).toMul)
    (mem_cofinite.mpr (f.support.finite_toSet.subset fun {_} hi ↦
      Finsupp.mem_support_iff.mpr fun h ↦
        hi (Subgroup.mem_bot.mpr (congrArg Additive.toMul h)))))
  left_inv _ := Additive.toMul.injective (DFunLike.ext _ _ fun _ ↦ rfl)
  right_inv _ := Finsupp.ext fun _ ↦ rfl
  map_add' _ _ := Finsupp.ext fun _ ↦ rfl

/-- The finitely supported function records each coordinate in additive notation. -/
@[simp]
theorem addEquivFinsupp_apply_apply
    (f : Additive (Πʳ _ : ι, [H, (⊥ : Subgroup H)])) (i : ι) :
    (addEquivFinsupp ι H f i).toMul = f.toMul i :=
  -- Finsupp.ofSupportFinite retains the given coordinate function.
  (rfl)

/-- The inverse equivalence reads each coordinate in multiplicative notation. -/
@[simp]
theorem addEquivFinsupp_symm_apply_apply (f : ι →₀ Additive H) (i : ι) :
    ((addEquivFinsupp ι H).symm f).toMul i = (f i).toMul :=
  -- RestrictedProduct.mk retains the given coordinate function.
  (rfl)

end RestrictedProduct
