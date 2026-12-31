/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.RestrictedProduct.Congr.Right

/-!
# Changing the reference family of a restricted product

Two families of reference subgroups that agree at all but finitely many indices define the same
restricted product up to a coordinatewise-identity isomorphism, which is a homeomorphism for
every pair of families.  This file records that isomorphism, its coordinate formulas in both
directions, its continuity, its coherence laws, its naturality with respect to componentwise
maps, and its identification with the componentwise map induced by the identity homomorphisms.
It is the case of `restrictedProductCongrRight` in which every coordinate equivalence is the
identity.

The isomorphism identifies the ambient restricted products only; it need not carry the
everywhere-integral subgroup of one family onto that of the other, because the coordinate
condition can change at the finitely many indices where the families differ.  Precisely, it
carries the subgroup cut out by any family `V` to the subgroup cut out by `V`, so it preserves the
everywhere-integral subgroups exactly when the two families agree at every index
(`map_integralSubgroup_restrictedProductCongr_eq_iff`).  The witness
`exists_map_integralSubgroup_ne` records an explicit counterexample to the general preservation
claim.
The resulting transport of double-coset spaces is in
`TauCeti.Topology.Algebra.RestrictedProduct.Congr.DoubleCoset`.

The general statements have additive counterparts, such as `addRestrictedProductCongr`.

## References

* N. Bourbaki, *General Topology*.
* A. Weil, *Basic Number Theory*.
-/

public section

namespace TauCeti

open Filter
open scoped RestrictedProduct

universe u v w

variable {ι : Type u} {G : ι → Type v}
variable [∀ i, Group (G i)]

/-- The multiplicative equivalence between the restricted products with respect to two reference
families that agree at all but finitely many indices. It is the identity in every coordinate. -/
@[to_additive addRestrictedProductCongr /-- The additive equivalence between the restricted
products with respect to two reference families that agree at all but finitely many indices. It is
the identity in every coordinate. -/]
def restrictedProductCongr (U U' : ∀ i, Subgroup (G i))
    (h : ∀ᶠ i in cofinite, U i = U' i) :
    (Πʳ i, [G i, (U i : Set (G i))]) ≃* (Πʳ i, [G i, (U' i : Set (G i))]) :=
  restrictedProductCongrRight U U' (fun i ↦ MulEquiv.refl (G i)) <| by
    filter_upwards [h] with i hi
    simp only [MulEquiv.coe_refl, hi]
    exact Set.bijOn_id _

/-- The change-of-family equivalence is the identity in every coordinate. -/
@[to_additive (attr := simp) addRestrictedProductCongr_apply]
theorem restrictedProductCongr_apply (U U' : ∀ i, Subgroup (G i))
    (h : ∀ᶠ i in cofinite, U i = U' i)
    (x : Πʳ i, [G i, (U i : Set (G i))]) (i : ι) :
    restrictedProductCongr U U' h x i = x i :=
  restrictedProductCongrRight_apply U U' _ _ x i

/-- The inverse of the change-of-family equivalence is the identity in every coordinate.

Not a `simp` lemma: `simp` proves it from `restrictedProductCongr_symm` and
`restrictedProductCongr_apply`. -/
@[to_additive addRestrictedProductCongr_symm_apply]
theorem restrictedProductCongr_symm_apply (U U' : ∀ i, Subgroup (G i))
    (h : ∀ᶠ i in cofinite, U i = U' i)
    (y : Πʳ i, [G i, (U' i : Set (G i))]) (i : ι) :
    (restrictedProductCongr U U' h).symm y i = y i :=
  restrictedProductCongrRight_symm_apply U U' _ _ y i

/-- The change-of-family equivalence is continuous, for every pair of reference families. -/
@[to_additive continuous_addRestrictedProductCongr]
theorem continuous_restrictedProductCongr [∀ i, TopologicalSpace (G i)]
    (U U' : ∀ i, Subgroup (G i)) (h : ∀ᶠ i in cofinite, U i = U' i) :
    Continuous (restrictedProductCongr U U' h) :=
  continuous_restrictedProductCongrRight U U' _ _ fun _ ↦ continuous_id

/-- The inverse of the change-of-family equivalence is continuous, for every pair of reference
families. -/
@[to_additive continuous_addRestrictedProductCongr_symm]
theorem continuous_restrictedProductCongr_symm [∀ i, TopologicalSpace (G i)]
    (U U' : ∀ i, Subgroup (G i)) (h : ∀ᶠ i in cofinite, U i = U' i) :
    Continuous (restrictedProductCongr U U' h).symm :=
  continuous_restrictedProductCongrRight_symm U U' _ _ fun _ ↦ continuous_id

/-- Changing the reference subgroups at finitely many indices induces an isomorphism of
topological groups that is the identity in each coordinate. -/
@[to_additive addRestrictedProductCongrContinuousAddEquiv /-- Changing the reference additive
subgroups at finitely many indices induces an isomorphism of topological additive groups that is
the identity in each coordinate. -/]
def restrictedProductCongrContinuousMulEquiv [∀ i, TopologicalSpace (G i)]
    (U U' : ∀ i, Subgroup (G i)) (h : ∀ᶠ i in cofinite, U i = U' i) :
    (Πʳ i, [G i, U i]) ≃ₜ* (Πʳ i, [G i, U' i]) :=
  restrictedProductCongrRightContinuousMulEquiv U U' (fun i ↦ ContinuousMulEquiv.refl (G i)) <| by
    filter_upwards [h] with i hi
    simp only [ContinuousMulEquiv.coe_refl, hi]
    exact Set.bijOn_id _

/-- The underlying multiplicative equivalence is the change-of-family equivalence. -/
@[to_additive (attr := simp) coe_addRestrictedProductCongrContinuousAddEquiv]
theorem coe_restrictedProductCongrContinuousMulEquiv [∀ i, TopologicalSpace (G i)]
    (U U' : ∀ i, Subgroup (G i)) (h : ∀ᶠ i in cofinite, U i = U' i) :
    (restrictedProductCongrContinuousMulEquiv U U' h :
      (Πʳ i, [G i, U i]) ≃* (Πʳ i, [G i, U' i])) = restrictedProductCongr U U' h :=
  coe_restrictedProductCongrRightContinuousMulEquiv U U' _ _

/-- The topological change-of-family equivalence preserves each coordinate. -/
@[to_additive (attr := simp) addRestrictedProductCongrContinuousAddEquiv_apply]
theorem restrictedProductCongrContinuousMulEquiv_apply [∀ i, TopologicalSpace (G i)]
    (U U' : ∀ i, Subgroup (G i)) (h : ∀ᶠ i in cofinite, U i = U' i)
    (x : Πʳ i, [G i, U i]) (i : ι) :
    restrictedProductCongrContinuousMulEquiv U U' h x i = x i :=
  restrictedProductCongrRightContinuousMulEquiv_apply U U' _ _ x i

/-- The inverse topological change-of-family equivalence preserves each coordinate. -/
@[to_additive (attr := simp) addRestrictedProductCongrContinuousAddEquiv_symm_apply]
theorem restrictedProductCongrContinuousMulEquiv_symm_apply [∀ i, TopologicalSpace (G i)]
    (U U' : ∀ i, Subgroup (G i)) (h : ∀ᶠ i in cofinite, U i = U' i)
    (x : Πʳ i, [G i, U' i]) (i : ι) :
    (restrictedProductCongrContinuousMulEquiv U U' h).symm x i = x i :=
  restrictedProductCongrRightContinuousMulEquiv_symm_apply U U' _ _ x i

/-- The change-of-family equivalence from a family to itself is the identity. -/
@[to_additive (attr := simp) addRestrictedProductCongr_refl]
theorem restrictedProductCongr_refl (U : ∀ i, Subgroup (G i)) :
    restrictedProductCongr U U (.of_forall fun _ ↦ rfl) =
      MulEquiv.refl (Πʳ i, [G i, (U i : Set (G i))]) := by
  ext x i
  simp

/-- The inverse of the change-of-family equivalence is the change-of-family equivalence in the
opposite direction. -/
@[to_additive (attr := simp) addRestrictedProductCongr_symm]
theorem restrictedProductCongr_symm (U U' : ∀ i, Subgroup (G i))
    (h : ∀ᶠ i in cofinite, U i = U' i) :
    (restrictedProductCongr U U' h).symm =
      restrictedProductCongr U' U (h.mono fun _ hi ↦ hi.symm) := by
  ext x i
  simp [restrictedProductCongr_symm_apply]

/-- Two successive changes of family compose to the change of family between the outer two
families. -/
@[to_additive (attr := simp) addRestrictedProductCongr_trans]
theorem restrictedProductCongr_trans (U U' U'' : ∀ i, Subgroup (G i))
    (h : ∀ᶠ i in cofinite, U i = U' i) (h' : ∀ᶠ i in cofinite, U' i = U'' i) :
    (restrictedProductCongr U U' h).trans (restrictedProductCongr U' U'' h') =
      restrictedProductCongr U U'' (by
        filter_upwards [h, h'] with i hi hi'
        exact hi.trans hi') := by
  ext x i
  simp

/-- Pulling a coordinate box back along `restrictedProductCongr` yields the coordinate box with the
same factors. -/
@[to_additive (attr := simp) preimage_addRestrictedProductCongr_box
/-- Pulling a coordinate box back along `addRestrictedProductCongr` yields the coordinate box with
the same factors. -/]
theorem preimage_restrictedProductCongr_box (U U' : ∀ i, Subgroup (G i))
    (h : ∀ᶠ i in cofinite, U i = U' i) (C : ∀ i, Set (G i)) :
    restrictedProductCongr U U' h ⁻¹'
      (RestrictedProduct.box C : Set (Πʳ i, [G i, (U' i : Set (G i))])) =
      (RestrictedProduct.box C : Set (Πʳ i, [G i, (U i : Set (G i))])) := by
  ext x
  simp

/-- Naturality of the change-of-family equivalence with respect to componentwise maps: changing
the family before or after applying a componentwise map gives the same homomorphism. -/
@[to_additive addRestrictedProductCongr_naturality]
theorem restrictedProductCongr_naturality {H : ι → Type w} [∀ i, Group (H i)]
    (U U' : ∀ i, Subgroup (G i)) (V V' : ∀ i, Subgroup (H i))
    (φ : ∀ i, G i →* H i)
    (hφ : ∀ᶠ i in cofinite, Set.MapsTo (φ i) (U i) (V i))
    (h : ∀ᶠ i in cofinite, U i = U' i) (h' : ∀ᶠ i in cofinite, V i = V' i) :
    (restrictedProductCongr V V' h' : _ →* _).comp (restrictedProductMap U V φ hφ) =
      (restrictedProductMap U' V' φ (by
        filter_upwards [hφ, h, h'] with i hi hU hV
        rwa [← hU, ← hV])).comp (restrictedProductCongr U U' h : _ →* _) := by
  ext x i
  simp

/-- As a monoid homomorphism, the change-of-family equivalence is the componentwise map induced
by the identity homomorphisms. -/
@[to_additive coe_addMonoidHom_addRestrictedProductCongr]
theorem coe_monoidHom_restrictedProductCongr (U U' : ∀ i, Subgroup (G i))
    (h : ∀ᶠ i in cofinite, U i = U' i) :
    (restrictedProductCongr U U' h :
        (Πʳ i, [G i, (U i : Set (G i))]) →* Πʳ i, [G i, (U' i : Set (G i))]) =
      restrictedProductMap U U' (fun _ ↦ MonoidHom.id _) (h.mono fun _ hi _ hx ↦ hi ▸ hx) := by
  ext x i
  simp

/-- The change-of-family equivalence carries the subgroup cut out by a family `V` in the first
restricted product to the subgroup cut out by the same family in the second. -/
@[to_additive (attr := simp) map_integralAddSubgroupOf_addRestrictedProductCongr]
theorem map_integralSubgroupOf_restrictedProductCongr (U U' V : ∀ i, Subgroup (G i))
    (h : ∀ᶠ i in cofinite, U i = U' i) :
    (integralSubgroupOf U V).map (restrictedProductCongr U U' h :
        (Πʳ i, [G i, (U i : Set (G i))]) →* Πʳ i, [G i, (U' i : Set (G i))]) =
      integralSubgroupOf U' V := by
  ext y
  rw [Subgroup.map_equiv_eq_comap_symm, Subgroup.mem_comap, mem_integralSubgroupOf,
    mem_integralSubgroupOf]
  simp

/-- The change-of-family equivalence carries the everywhere-integral subgroup of `U` to the
subgroup of the `U'`-restricted product cut out by `U`. -/
@[to_additive (attr := simp) map_integralAddSubgroup_addRestrictedProductCongr]
theorem map_integralSubgroup_restrictedProductCongr (U U' : ∀ i, Subgroup (G i))
    (h : ∀ᶠ i in cofinite, U i = U' i) :
    (integralSubgroup U).map (restrictedProductCongr U U' h :
        (Πʳ i, [G i, (U i : Set (G i))]) →* Πʳ i, [G i, (U' i : Set (G i))]) =
      integralSubgroupOf U' U := by
  rw [← integralSubgroupOf_self, map_integralSubgroupOf_restrictedProductCongr]

/-- The change-of-family equivalence carries the everywhere-integral subgroup of `U` onto that of
`U'` exactly when the two reference families agree at every index. Agreement at all but finitely
many indices identifies the ambient restricted products, but not their integral subgroups. -/
@[to_additive map_integralAddSubgroup_addRestrictedProductCongr_eq_iff]
theorem map_integralSubgroup_restrictedProductCongr_eq_iff (U U' : ∀ i, Subgroup (G i))
    (h : ∀ᶠ i in cofinite, U i = U' i) :
    (integralSubgroup U).map (restrictedProductCongr U U' h :
        (Πʳ i, [G i, (U i : Set (G i))]) →* Πʳ i, [G i, (U' i : Set (G i))]) =
      integralSubgroup U' ↔ U = U' := by
  rw [map_integralSubgroup_restrictedProductCongr, ← integralSubgroupOf_self U',
    le_antisymm_iff, integralSubgroupOf_le_integralSubgroupOf_iff,
    integralSubgroupOf_le_integralSubgroupOf_iff, funext_iff]
  exact ⟨fun h i ↦ le_antisymm (h.1 i) (h.2 i), fun h ↦ ⟨fun i ↦ (h i).le, fun i ↦ (h i).ge⟩⟩

/-- The change-of-family equivalence need not carry the everywhere-integral subgroup onto the
everywhere-integral subgroup of the new family. The witness is that of
`exists_not_map_integralSubgroup_le`: copies of `Multiplicative ℤ` indexed by `ℕ`, with the first
family everywhere `⊤` and the second family equal to `⊥` at zero and `⊤` elsewhere. -/
theorem exists_map_integralSubgroup_ne :
    ∃ (U U' : ℕ → Subgroup (Multiplicative ℤ)) (h : ∀ᶠ i in cofinite, U i = U' i),
      (integralSubgroup U).map (restrictedProductCongr U U' h) ≠ integralSubgroup U' := by
  obtain ⟨U, U', h, hne⟩ := exists_not_map_integralSubgroup_le
  refine ⟨U, U', h, fun heq ↦ hne ?_⟩
  rw [← coe_monoidHom_restrictedProductCongr U U' h, heq]

end TauCeti
