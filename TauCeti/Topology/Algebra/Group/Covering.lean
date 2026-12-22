/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Covering.Quotient
public import TauCeti.Topology.Algebra.Group.Preconnected

/-!
# Covering homomorphisms of topological groups

A surjective homomorphism that is a local homeomorphism is a covering map.
These criteria turn local information about a group homomorphism into a global covering.

The kernel of a homomorphism that is a local homeomorphism is discrete, hence central when the
source is preconnected. Together with `MonoidHom.compactSpace_quotient_ker_of_isOpenMap`, a
homomorphism `f` from a preconnected group to a compact group which is a local homeomorphism,
such as the projection of the universal covering group of a connected compact group, exhibits
its source as a central extension of the compact group `G ⧸ f.ker` by a discrete group.

## Main results

* `MonoidHom.isDiscrete_ker_of_isLocalHomeomorph`: the kernel of a local homeomorphism is discrete.
* `MonoidHom.discreteTopology_ker_of_isLocalHomeomorph`: the same, as a `DiscreteTopology`
  instance on the kernel.
* `MonoidHom.ker_le_center_of_isLocalHomeomorph`: it is central when the source is preconnected.
* `MonoidHom.isCoveringMap_of_isLocalHomeomorph_of_surjective`: a surjective homomorphism
  which is a local homeomorphism is a covering map, with its additive counterpart
  `AddMonoidHom.isCoveringMap_of_isLocalHomeomorph_of_surjective`.
* `IsLocalHomeomorph.continuous_inv_of_monoidHom`: a group with continuous multiplication that
  maps by a homomorphism and local homeomorphism to a group with continuous inversion has
  continuous inversion, with its additive counterpart
  `IsLocalHomeomorph.continuous_neg_of_addMonoidHom`.

## References

* A. Kirillov Jr., *An Introduction to Lie Groups and Lie Algebras*, Cambridge Studies in
  Advanced Mathematics 113 (2008), Exercise 2.3, for the covering-map assertion for Lie groups.
* Mathlib's `IsQuotientMap.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom`.
-/

public section

open Function Topology Set

namespace MonoidHom

variable {G K : Type*} [Group G] [TopologicalSpace G] [Group K] [TopologicalSpace K]

/-- The kernel of a homomorphism that is a local homeomorphism is discrete. -/
@[to_additive /-- The kernel of an additive homomorphism that is a local homeomorphism is
discrete. -/]
theorem isDiscrete_ker_of_isLocalHomeomorph (f : G →* K) (hf : IsLocalHomeomorph f) :
    IsDiscrete (f.ker : Set G) := by
  apply (hf.isLocalHomeomorphOn.mono (subset_univ _)).isDiscrete_of_image
  rw [← Subgroup.coe_map, Subgroup.map_ker_self, Subgroup.coe_bot]
  exact (subsingleton_singleton : ({1} : Set K).Subsingleton).isDiscrete

/-- The kernel of a homomorphism that is a local homeomorphism is a discrete subspace. -/
@[to_additive /-- The kernel of an additive homomorphism that is a local homeomorphism is a
discrete subspace. -/]
theorem discreteTopology_ker_of_isLocalHomeomorph (f : G →* K) (hf : IsLocalHomeomorph f) :
    DiscreteTopology f.ker :=
  (f.isDiscrete_ker_of_isLocalHomeomorph hf).to_subtype

variable [IsTopologicalGroup G]

/-- A surjective local-homeomorphism homomorphism is a covering map. -/
@[to_additive /-- A surjective local-homeomorphism additive homomorphism is a covering map. -/]
theorem isCoveringMap_of_isLocalHomeomorph_of_surjective (f : G →* K)
    (hlocal : IsLocalHomeomorph f) (hsurj : Surjective f) : IsCoveringMap f := by
  have hq : IsOpenQuotientMap f := ⟨hsurj, hlocal.continuous, hlocal.isOpenMap⟩
  exact (hq.isQuotientMap.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom
    (f.isDiscrete_ker_of_isLocalHomeomorph hlocal)).isCoveringMap

/-- The kernel of a homomorphism that is a local homeomorphism is central when the source is
preconnected. -/
@[to_additive /-- The kernel of an additive homomorphism that is a local homeomorphism is central
when the source is preconnected. -/]
theorem ker_le_center_of_isLocalHomeomorph [PreconnectedSpace G] (f : G →* K)
    (hf : IsLocalHomeomorph f) : f.ker ≤ Subgroup.center G :=
  have := f.discreteTopology_ker_of_isLocalHomeomorph hf
  f.ker.le_center_of_discreteTopology

end MonoidHom

/-- A group with continuous multiplication that maps by a homomorphism and local homeomorphism to a
group with continuous inversion has continuous inversion. -/
@[to_additive /-- An additive group with continuous addition that maps by an additive homomorphism
and local homeomorphism to an additive group with continuous negation has continuous negation. -/]
theorem IsLocalHomeomorph.continuous_inv_of_monoidHom {E G : Type*} [Group E]
    [TopologicalSpace E] [ContinuousMul E] [Group G] [TopologicalSpace G] [ContinuousInv G]
    {p : E →* G} (hp : IsLocalHomeomorph p) : Continuous fun e : E ↦ e⁻¹ := by
  -- Near `1`, inversion is `s x = φ.symm (p x)⁻¹` for a local inverse `φ.symm` of `p`: the product
  -- `x * s x` lies in the kernel of `p` and near `1`, where `p` is injective.
  have h₁ : ContinuousAt (fun e : E ↦ e⁻¹) 1 := by
    obtain ⟨φ, h1φ, hpφ⟩ := hp 1
    have h1t : (1 : G) ∈ φ.target := by simpa [← hpφ] using φ.map_source h1φ
    have hp₁ : ContinuousAt (fun x ↦ (p x)⁻¹) 1 := hp.continuous.continuousAt.inv
    have hs : ContinuousAt (fun x ↦ φ.symm (p x)⁻¹) 1 :=
      ContinuousAt.comp (g := φ.symm) (by simpa using φ.continuousAt_symm h1t) hp₁
    have hs₁ : φ.symm 1 = 1 := by simpa [← hpφ] using φ.left_inv h1φ
    have hsource : ∀ᶠ x in 𝓝 (1 : E), x * φ.symm (p x)⁻¹ ∈ φ.source :=
      (continuousAt_id.mul hs).preimage_mem_nhds (by simpa [hs₁] using φ.open_source.mem_nhds h1φ)
    have htarget : ∀ᶠ x in 𝓝 (1 : E), (p x)⁻¹ ∈ φ.target :=
      hp₁.preimage_mem_nhds (by simpa using φ.open_target.mem_nhds h1t)
    refine hs.congr ?_
    filter_upwards [hsource, htarget] with x hx hxt
    refine eq_inv_of_mul_eq_one_right (φ.injOn hx h1φ ?_)
    have hφx : φ (φ.symm (p x)⁻¹) = (p x)⁻¹ := φ.right_inv hxt
    rw [← hpφ] at hφx ⊢
    simp [hφx]
  -- Elsewhere, `x⁻¹ = (e⁻¹ * x)⁻¹ * e⁻¹`.
  refine continuous_iff_continuousAt.2 fun e ↦ ?_
  have he : ContinuousAt (fun x : E ↦ (e⁻¹ * x)⁻¹ * e⁻¹) e :=
    (h₁.comp_of_eq (by fun_prop) (inv_mul_cancel e)).mul continuousAt_const
  simpa only [mul_inv_rev, inv_inv, mul_inv_cancel_right] using he
