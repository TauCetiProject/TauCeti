/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import TauCeti.Topology.Algebra.Group.Connected

/-!
# Groups with finitely many connected components

If a topological group `G` has finitely many connected components, then its identity component
`G⁰ = Subgroup.connectedComponentOfOne G` has finite index, since `G ⧸ G⁰` is a quotient of the set
of components. An isomorphism of topological groups restricts to an isomorphism of the identity
components.

## Main declarations

* `Subgroup.finiteIndex_connectedComponentOfOne`: `G⁰` has finite index when `G` has finitely many
  connected components.
* `ContinuousMulEquiv.connectedComponentOfOneCongr`: the isomorphism `G⁰ ≃ₜ* G'⁰` induced by an
  isomorphism `G ≃ₜ* G'`.
-/

public section

variable {G G' : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']

/-- The identity component of a topological group with finitely many connected components has
finite index. -/
instance Subgroup.finiteIndex_connectedComponentOfOne [Finite (ConnectedComponents G)] :
    (Subgroup.connectedComponentOfOne G).FiniteIndex := by
  have hc : Continuous (QuotientGroup.mk : G → G ⧸ Subgroup.connectedComponentOfOne G) :=
    QuotientGroup.continuous_mk
  have hs : Function.Surjective hc.connectedComponentsLift := fun q ↦
    QuotientGroup.induction_on q fun g ↦ ⟨g, hc.connectedComponentsLift_apply_coe g⟩
  have := Finite.of_surjective _ hs
  exact Subgroup.finiteIndex_of_finite_quotient

namespace ContinuousMulEquiv

/-- An isomorphism of topological groups restricts to an isomorphism of the identity
components. -/
def connectedComponentOfOneCongr (e : G ≃ₜ* G') :
    Subgroup.connectedComponentOfOne G ≃ₜ* Subgroup.connectedComponentOfOne G' where
  toMulEquiv := (e.toMulEquiv.subgroupMap _).trans
    (MulEquiv.subgroupCongr e.map_connectedComponentOfOne)
  continuous_toFun := (e.continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtypeVal).subtype_mk _

/-- The restriction of `e` to the identity component acts as `e`. -/
@[simp]
theorem coe_connectedComponentOfOneCongr_apply (e : G ≃ₜ* G')
    (g : Subgroup.connectedComponentOfOne G) :
    (e.connectedComponentOfOneCongr g : G') = e g :=
  (rfl)

/-- The inverse of the restriction of `e` is the restriction of `e.symm`. -/
@[simp]
theorem connectedComponentOfOneCongr_symm (e : G ≃ₜ* G') :
    e.connectedComponentOfOneCongr.symm = e.symm.connectedComponentOfOneCongr :=
  (rfl)

/-- The intersection of a subgroup with the identity component is carried by `e` to the
intersection of its image with the identity component. -/
theorem map_connectedComponentOfOneCongr_subgroupOf (e : G ≃ₜ* G') (Γ : Subgroup G) :
    (Γ.subgroupOf (Subgroup.connectedComponentOfOne G)).map
        (e.connectedComponentOfOneCongr : _ →* Subgroup.connectedComponentOfOne G') =
      (Γ.map (e : G →* G')).subgroupOf (Subgroup.connectedComponentOfOne G') := by
  ext g
  obtain ⟨g, rfl⟩ := e.connectedComponentOfOneCongr.surjective g
  simp [Subgroup.mem_subgroupOf]

end ContinuousMulEquiv
