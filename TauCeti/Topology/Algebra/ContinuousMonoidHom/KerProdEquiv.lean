/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Basic

/-!
# Splitting a topological group along a continuous central section

Let `f : G →ₜ* H` be a continuous homomorphism of topological groups, and let `s : H →ₜ* G` be a
continuous homomorphic right inverse of `f` with values in the centre of `G`. Then `G` is isomorphic
as a topological group to the product of the kernel of `f` with `H`: an element `x` corresponds to
its kernel part `x · s(f x)⁻¹` and its image `f x`, with inverse `(k, t) ↦ k · s(t)`. The condition
on the values of `s` is automatic when `G` is commutative.

The kernel is given as any subgroup `N` with the same members as `f.ker`, so that a kernel with
its own name can be used directly.

## Main definitions

* `ContinuousMulEquiv.kerProdOfRightInverseOfCentral` and
  `ContinuousAddEquiv.kerProdOfRightInverseOfCentral`: the splitting `G ≃ₜ* N × H` determined by a
  central section `s`.
* `ContinuousMulEquiv.kerProdOfRightInverse` and `ContinuousAddEquiv.kerProdOfRightInverse`: the
  splitting for a commutative group `G`.

## References

* N. Bourbaki, *General Topology*, Chapters 1–4, Springer (1989), Chapter III (Topological
  groups), § 6 (Products and direct sums).
-/

public section

namespace ContinuousMulEquiv

section Central

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [IsTopologicalGroup G] (f : G →ₜ* H) (s : H →ₜ* G) (hs : Function.RightInverse s f)
  (hc : ∀ h, s h ∈ Subgroup.center G) {N : Subgroup G} (hN : ∀ x, x ∈ N ↔ f x = 1)

/-- **Splitting along a continuous central section.** For a continuous homomorphism `f : G →ₜ* H`
of topological groups with a continuous homomorphic right inverse `s` whose values are central in
`G`, the map `x ↦ (x · s(f x)⁻¹, f x)` is an isomorphism of topological groups `G ≃ₜ* N × H`, where
`N` is the kernel of `f`. -/
@[to_additive kerProdOfRightInverseOfCentral /-- **Splitting along a continuous central section.**
For a continuous homomorphism `f : G →ₜ+ H` of topological additive groups with a continuous
homomorphic right inverse `s` whose values are central in `G`, the map `x ↦ (x - s(f x), f x)` is an
isomorphism of topological additive groups `G ≃ₜ+ N × H`, where `N` is the kernel of `f`. -/]
def kerProdOfRightInverseOfCentral : G ≃ₜ* N × H where
  -- Keep this membership proof a short term: a `simp`-generated proof term here makes the
  -- `simp` call in `map_mul'` below time out while comparing terms.
  toFun x := (⟨x * (s (f x))⁻¹,
    (hN _).mpr <| (map_mul_inv f x _).trans <| mul_inv_eq_one.mpr (hs (f x)).symm⟩, f x)
  invFun p := p.1 * s p.2
  left_inv x := by simp
  right_inv p := by ext <;> simp [(hN p.1).mp p.1.property, hs p.2]
  map_mul' x y := by
    refine Prod.ext (Subtype.ext ?_) (map_mul f x y)
    calc x * y * (s (f (x * y)))⁻¹ = x * (y * (s (f y))⁻¹ * (s (f x))⁻¹) := by
          rw [map_mul, map_mul, mul_inv_rev, mul_assoc, mul_assoc]
      _ = x * (s (f x))⁻¹ * (y * (s (f y))⁻¹) := by
          rw [Subgroup.mem_center_iff.1 (inv_mem (hc (f x))) (y * (s (f y))⁻¹), mul_assoc]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The kernel component of the splitting is `x · s(f x)⁻¹`. -/
@[to_additive (attr := simp) coe_kerProdOfRightInverseOfCentral_apply_fst /-- The kernel component
of the splitting is `x - s(f x)`. -/]
theorem coe_kerProdOfRightInverseOfCentral_apply_fst (x : G) :
    ((kerProdOfRightInverseOfCentral f s hs hc hN x).1 : G) = x * (s (f x))⁻¹ :=
  (rfl)

/-- The second component of the splitting is `f`. -/
@[to_additive (attr := simp) kerProdOfRightInverseOfCentral_apply_snd /-- The second component of
the splitting is `f`. -/]
theorem kerProdOfRightInverseOfCentral_apply_snd (x : G) :
    (kerProdOfRightInverseOfCentral f s hs hc hN x).2 = f x :=
  (rfl)

/-- The inverse of the splitting multiplies a kernel element by the section. -/
@[to_additive (attr := simp) kerProdOfRightInverseOfCentral_symm_apply /-- The inverse of the
splitting adds a kernel element to the section. -/]
theorem kerProdOfRightInverseOfCentral_symm_apply (p : N × H) :
    (kerProdOfRightInverseOfCentral f s hs hc hN).symm p = p.1 * s p.2 :=
  (rfl)

end Central

variable {G H : Type*} [CommGroup G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [IsTopologicalGroup G] (f : G →ₜ* H) (s : H →ₜ* G) (hs : Function.RightInverse s f)
  {N : Subgroup G} (hN : ∀ x, x ∈ N ↔ f x = 1)

/-- **Splitting along a continuous section.** For a continuous homomorphism `f : G →ₜ* H` of a
commutative topological group with a continuous homomorphic right inverse `s`, the map
`x ↦ (x · s(f x)⁻¹, f x)` is an isomorphism of topological groups `G ≃ₜ* N × H`, where `N` is the
kernel of `f`. -/
@[to_additive kerProdOfRightInverse /-- **Splitting along a continuous section.** For a
continuous homomorphism `f : G →ₜ+ H` of a commutative topological additive group with a
continuous homomorphic right inverse `s`, the map `x ↦ (x - s(f x), f x)` is an isomorphism of
topological additive groups `G ≃ₜ+ N × H`, where `N` is the kernel of `f`. -/]
def kerProdOfRightInverse : G ≃ₜ* N × H :=
  kerProdOfRightInverseOfCentral f s hs
    (fun h ↦ Subgroup.mem_center_iff.2 fun g ↦ mul_comm g (s h)) hN

/-- The kernel component of the splitting is `x · s(f x)⁻¹`. -/
@[to_additive (attr := simp) coe_kerProdOfRightInverse_apply_fst /-- The kernel component of the
splitting is `x - s(f x)`. -/]
theorem coe_kerProdOfRightInverse_apply_fst (x : G) :
    ((kerProdOfRightInverse f s hs hN x).1 : G) = x * (s (f x))⁻¹ :=
  (rfl)

/-- The second component of the splitting is `f`. -/
@[to_additive (attr := simp) kerProdOfRightInverse_apply_snd /-- The second component of the
splitting is `f`. -/]
theorem kerProdOfRightInverse_apply_snd (x : G) : (kerProdOfRightInverse f s hs hN x).2 = f x :=
  (rfl)

/-- The inverse of the splitting multiplies a kernel element by the section. -/
@[to_additive (attr := simp) kerProdOfRightInverse_symm_apply /-- The inverse of the splitting
adds a kernel element to the section. -/]
theorem kerProdOfRightInverse_symm_apply (p : N × H) :
    (kerProdOfRightInverse f s hs hN).symm p = p.1 * s p.2 :=
  (rfl)

end ContinuousMulEquiv
