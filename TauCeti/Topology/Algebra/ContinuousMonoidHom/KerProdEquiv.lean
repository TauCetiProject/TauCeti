/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Homeomorph.Quotient
public import TauCeti.Algebra.Group.Subgroup.SplitKernel

/-!
# Splitting a topological group along a continuous section

Let `f : G →ₜ* H` be a continuous homomorphism of topological groups, and let `s : H →ₜ* G` be a
continuous homomorphic right inverse of `f` whose values commute with the kernel of `f`. Then `G` is
isomorphic as a topological group to the product of the kernel of `f` with `H`: an element `x`
corresponds to its kernel part `x · s(f x)⁻¹` and its image `f x`, with inverse
`(k, t) ↦ k · s(t)`. The condition on `s` holds when its values are central, and is automatic when
`G` is commutative. The isomorphism of abstract groups is `MonoidHom.mulEquivKerProdOfRightInverse`.

The kernel is given as any subgroup `N` with the same members as `f.ker`, so that a kernel with
its own name can be used directly.

## Main definitions

* `ContinuousMulEquiv.kerProdOfRightInverseOfCommute` and
  `ContinuousAddEquiv.kerProdOfRightInverseOfCommute`: the splitting `G ≃ₜ* N × H` determined by a
  section `s` which commutes with the kernel.
* `ContinuousMulEquiv.kerProdOfRightInverse` and `ContinuousAddEquiv.kerProdOfRightInverse`: the
  splitting for a commutative group `G`.
* `ContinuousMonoidHom.quotientRangeHomeomorphOfRightInverse` and
  `ContinuousAddMonoidHom.quotientRangeHomeomorphOfRightInverse`: the homeomorphism `G ⧸ A ≃ₜ N`,
  where `A` is the image of `s`. Here the values of `s` need not commute with the kernel.

## References

* N. Bourbaki, *General Topology*, Chapters 1–4, Springer (1989), Chapter III (Topological
  groups), § 6 (Products and direct sums).
-/

public section

namespace ContinuousMulEquiv

section Commute

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [IsTopologicalGroup G] (f : G →ₜ* H) (s : H →ₜ* G) (hs : Function.RightInverse s f)
  {N : Subgroup G} (hc : ∀ (x : N) h, Commute (s h) (x : G)) (hN : ∀ x, x ∈ N ↔ f x = 1)

/-- **Splitting along a continuous section which commutes with the kernel.** For a continuous
homomorphism `f : G →ₜ* H` of topological groups with a continuous homomorphic right inverse `s`
whose values commute with the kernel `N` of `f`, the map `x ↦ (x · s(f x)⁻¹, f x)` is an isomorphism
of topological groups `G ≃ₜ* N × H`. It is `MonoidHom.mulEquivKerProdOfRightInverse` as an
isomorphism of groups. -/
@[to_additive kerProdOfRightInverseOfCommute /-- **Splitting along a continuous section which
commutes with the kernel.** For a continuous homomorphism `f : G →ₜ+ H` of topological additive
groups with a continuous homomorphic right inverse `s` whose values commute with the kernel `N` of
`f`, the map `x ↦ (x - s(f x), f x)` is an isomorphism of topological additive groups
`G ≃ₜ+ N × H`. It is `AddMonoidHom.addEquivKerProdOfRightInverse` as an isomorphism of additive
groups. -/]
def kerProdOfRightInverseOfCommute : G ≃ₜ* N × H where
  -- `MulEquiv.subgroupCongr` changes only the membership proof, and the coercions `(f : G →* H)`
  -- and `(s : H →* G)` do not change the functions. So by definition the components of this map and
  -- of its inverse are those of `MonoidHom.mulEquivKerProdOfRightInverse`. The continuity proofs
  -- and the evaluation lemmas below use this.
  toMulEquiv :=
    ((f : G →* H).mulEquivKerProdOfRightInverse (s : H →* G) hs
      fun x ↦ hc ⟨x, (hN x).2 x.property⟩).trans <|
        (MulEquiv.subgroupCongr (Subgroup.ext fun x ↦ (hN x).symm)).prodCongr (.refl H)
  continuous_toFun := by
    refine (continuous_induced_rng.2 ?_).prodMk ?_
    · exact (by fun_prop : Continuous fun x ↦ x * (s (f x))⁻¹).congr fun x ↦
        ((f : G →* H).coe_mulEquivKerProdOfRightInverse_fst (s : H →* G) hs _ x).symm
    · exact f.continuous.congr fun x ↦
        ((f : G →* H).mulEquivKerProdOfRightInverse_snd (s : H →* G) hs _ x).symm
  continuous_invFun :=
    (by fun_prop : Continuous fun p : N × H ↦ (p.1 : G) * s p.2).congr fun p ↦
      ((f : G →* H).mulEquivKerProdOfRightInverse_symm_apply (s : H →* G) hs _
        (⟨p.1, (hN p.1).1 p.1.property⟩, p.2)).symm

/-- The kernel component of the splitting is `x · s(f x)⁻¹`. -/
@[to_additive (attr := simp) coe_kerProdOfRightInverseOfCommute_apply_fst /-- The kernel component
of the splitting is `x - s(f x)`. -/]
theorem coe_kerProdOfRightInverseOfCommute_apply_fst (x : G) :
    ((kerProdOfRightInverseOfCommute f s hs hc hN x).1 : G) = x * (s (f x))⁻¹ :=
  (f : G →* H).coe_mulEquivKerProdOfRightInverse_fst (s : H →* G) hs _ x

/-- The second component of the splitting is `f`. -/
@[to_additive (attr := simp) kerProdOfRightInverseOfCommute_apply_snd /-- The second component of
the splitting is `f`. -/]
theorem kerProdOfRightInverseOfCommute_apply_snd (x : G) :
    (kerProdOfRightInverseOfCommute f s hs hc hN x).2 = f x :=
  (f : G →* H).mulEquivKerProdOfRightInverse_snd (s : H →* G) hs _ x

/-- The inverse of the splitting multiplies a kernel element by the section. -/
@[to_additive (attr := simp) kerProdOfRightInverseOfCommute_symm_apply /-- The inverse of the
splitting adds a kernel element to the section. -/]
theorem kerProdOfRightInverseOfCommute_symm_apply (p : N × H) :
    (kerProdOfRightInverseOfCommute f s hs hc hN).symm p = p.1 * s p.2 :=
  (f : G →* H).mulEquivKerProdOfRightInverse_symm_apply (s : H →* G) hs _
    (⟨p.1, (hN p.1).1 p.1.property⟩, p.2)

end Commute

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
  kerProdOfRightInverseOfCommute f s hs (fun _ _ ↦ Commute.all _ _) hN

/-- The kernel component of the splitting is `x · s(f x)⁻¹`. -/
@[to_additive (attr := simp) coe_kerProdOfRightInverse_apply_fst /-- The kernel component of the
splitting is `x - s(f x)`. -/]
theorem coe_kerProdOfRightInverse_apply_fst (x : G) :
    ((kerProdOfRightInverse f s hs hN x).1 : G) = x * (s (f x))⁻¹ :=
  coe_kerProdOfRightInverseOfCommute_apply_fst f s hs _ hN x

/-- The second component of the splitting is `f`. -/
@[to_additive (attr := simp) kerProdOfRightInverse_apply_snd /-- The second component of the
splitting is `f`. -/]
theorem kerProdOfRightInverse_apply_snd (x : G) : (kerProdOfRightInverse f s hs hN x).2 = f x :=
  kerProdOfRightInverseOfCommute_apply_snd f s hs _ hN x

/-- The inverse of the splitting multiplies a kernel element by the section. -/
@[to_additive (attr := simp) kerProdOfRightInverse_symm_apply /-- The inverse of the splitting
adds a kernel element to the section. -/]
theorem kerProdOfRightInverse_symm_apply (p : N × H) :
    (kerProdOfRightInverse f s hs hN).symm p = p.1 * s p.2 :=
  kerProdOfRightInverseOfCommute_symm_apply f s hs _ hN p

end ContinuousMulEquiv

namespace ContinuousMonoidHom

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [IsTopologicalGroup G] (f : G →ₜ* H) (s : H →ₜ* G) (hs : Function.RightInverse s f)
  {N A : Subgroup G} (hN : ∀ x, x ∈ N ↔ f x = 1) (hA : (s : H →* G).range = A)

/-- **The quotient by the image of the section is the kernel.** For a continuous homomorphism
`f : G →ₜ* H` of topological groups with kernel `N` and a continuous homomorphic right inverse `s`,
the map `x A ↦ x · s(f x)⁻¹` is a homeomorphism from the coset space of the image `A` of `s` to `N`.
Its inverse is induced by the inclusion of `N`. The subgroup `A` need not be normal: `G` is the
semidirect product of `N` and `A`. -/
@[to_additive /-- **The quotient by the image of the section is the kernel.** For a continuous
homomorphism `f : G →ₜ+ H` of topological additive groups with kernel `N` and a continuous
homomorphic right inverse `s`, the map `x + A ↦ x - s(f x)` is a homeomorphism from the coset space
of the image `A` of `s` to `N`. Its inverse is induced by the inclusion of `N`. The subgroup `A`
need not be normal: `G` is the semidirect product of `N` and `A`. -/]
def quotientRangeHomeomorphOfRightInverse : G ⧸ A ≃ₜ N :=
  let p : C(G, N) := ⟨fun x ↦ ⟨x * (s (f x))⁻¹, (hN _).2 (by simp [hs (f x)])⟩, by fun_prop⟩
  let i : C(N, G) := ⟨Subtype.val, continuous_subtypeVal⟩
  have hp : Function.RightInverse i p := fun n ↦ Subtype.ext (by simp [p, i, (hN n).1 n.property])
  (Homeomorph.Quotient.congrRight (r := QuotientGroup.leftRel A) (r' := Setoid.ker p) fun x y ↦ by
    simp only [p, QuotientGroup.leftRel_apply, ← hA, Setoid.ker_def, ContinuousMap.coe_mk,
      Subtype.ext_iff]
    constructor
    · rintro ⟨t, ht⟩
      obtain rfl : y = x * s t := eq_mul_of_inv_mul_eq ht.symm
      simp [hs t]
    · intro h
      refine ⟨(f x)⁻¹ * f y, ?_⟩
      rw [MonoidHom.coe_ofClass, map_mul, map_inv, eq_inv_mul_iff_mul_eq, ← mul_assoc,
        h, inv_mul_cancel_right]).trans hp.homeomorph

/-- The homeomorphism `G ⧸ A ≃ₜ N` sends the coset of `x` to `x · s(f x)⁻¹`. -/
@[to_additive (attr := simp) /-- The homeomorphism `G ⧸ A ≃ₜ N` sends the coset of `x` to
`x - s(f x)`. -/]
theorem coe_quotientRangeHomeomorphOfRightInverse_mk (x : G) :
    (f.quotientRangeHomeomorphOfRightInverse s hs hN hA (x : G ⧸ A) : G) = x * (s (f x))⁻¹ :=
  -- Both homeomorphisms in the definition are given on representatives.
  (rfl)

/-- The inverse of the homeomorphism `G ⧸ A ≃ₜ N` sends an element of the kernel to its coset. -/
@[to_additive (attr := simp) /-- The inverse of the homeomorphism `G ⧸ A ≃ₜ N` sends an element of
the kernel to its coset. -/]
theorem quotientRangeHomeomorphOfRightInverse_symm_apply (n : N) :
    (f.quotientRangeHomeomorphOfRightInverse s hs hN hA).symm n = ((n : G) : G ⧸ A) :=
  -- Both homeomorphisms in the definition are given on representatives.
  (rfl)

end ContinuousMonoidHom
