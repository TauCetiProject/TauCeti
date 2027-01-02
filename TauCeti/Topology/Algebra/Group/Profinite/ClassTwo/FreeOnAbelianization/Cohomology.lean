/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
public import TauCeti.Topology.Algebra.Group.Profinite.ClassTwo.FreeOnAbelianization.Basic

/-!
# Groups free on their abelianization and inflation in continuous cohomology

`TauCeti.IsFreeOnAbelianization G` is stated on locally constant cochains with values in
`AddCircle (1 : ℚ)`. This file identifies it with the vanishing of the inflation map
`H²(G^ab, M) → H²(G, M)` in the explicit continuous cohomology of
`TauCeti.ContCohomology`, for any discrete module `M` with trivial actions which is isomorphic to
`ℚ/ℤ` as an abelian group.

## Main results

* `TauCeti.isFreeOnAbelianization_iff_explicitMap2_eq_zero`: `G` is free on its abelianization
  exactly when inflation `H²(G^ab, M) → H²(G, M)` is zero.

## References

* P. Koymans, C. Pagano, *Two-step nilpotent extensions are not anabelian*, Math. Z. 306 (2024),
  article 31, arXiv:2301.10342, §4.1.
-/

public section

namespace TauCeti

open ContCohomology

variable {G M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]
  [DistribMulAction (TopologicalAbelianization G) M]
  [ContinuousSMul (TopologicalAbelianization G) M]

/-- **Being free on the abelianization is the vanishing of inflation.** Let `M` be a discrete
abelian group isomorphic to `ℚ/ℤ`, with trivial actions of `G` and of `G^ab`. Then `G` is free on
its abelianization exactly when the pullback `H²(G^ab, M) → H²(G, M)` along the projection
`G → G^ab` is zero. -/
theorem isFreeOnAbelianization_iff_explicitMap2_eq_zero (e : M ≃+ AddCircle (1 : ℚ))
    (hG : ∀ (g : G) (m : M), g • m = m)
    (hA : ∀ (x : TopologicalAbelianization G) (m : M), x • m = m) :
    IsFreeOnAbelianization G ↔
      explicitMap2 (TopologicalAbelianization G) M G M
        (QuotientTopGroup.mk (commutator G).topologicalClosure) (AddMonoidHom.id M) continuous_id
        (fun g m ↦ (hA _ m).trans (hG g m).symm) = 0 := by
  rw [isFreeOnAbelianization_iff]
  refine ⟨fun h ↦ AddMonoidHom.ext fun x ↦ ?_, fun h c hc hcoc ↦ ?_⟩
  · induction x using QuotientAddGroup.induction_on with
    | _ c =>
    obtain ⟨hcont, hcoc⟩ := mem_Z2_iff.1 c.property
    obtain ⟨φ, hφ, hcφ⟩ := h (fun x y ↦ e (c.val (x, y)))
      (((IsLocallyConstant.iff_continuous _).2 hcont).comp e) fun x y z ↦ by
        have hxyz := hcoc x y z
        rw [hA, add_comm, add_comm (c.val (y, z))] at hxyz
        simpa only [map_add] using congrArg e hxyz
    rw [explicitMap2_mk, zero_apply, H2pi_eq_zero_iff, mem_B2_iff']
    refine ⟨e.symm ∘ φ, (hφ.comp e.symm).continuous, fun g k ↦ e.injective ?_⟩
    rw [hG, cocyclesMap2_apply]
    simp only [Function.comp_apply, map_add, map_sub, AddEquiv.apply_symm_apply]
    refine Eq.trans ?_ (hcφ g k).symm
    abel
  · let f : Z2 (TopologicalAbelianization G) M :=
      ⟨fun p ↦ e.symm (c p.1 p.2), mem_Z2_iff.2 ⟨(hc.comp e.symm).continuous, fun x y z ↦ by
        rw [hA, ← map_add, ← map_add, add_comm, hcoc, add_comm]⟩⟩
    have hf := DFunLike.congr_fun h (f : H2 (TopologicalAbelianization G) M)
    rw [explicitMap2_mk, zero_apply, H2pi_eq_zero_iff, mem_B2_iff'] at hf
    obtain ⟨φ, hφ, hfφ⟩ := hf
    refine ⟨e ∘ φ, ((IsLocallyConstant.iff_continuous _).2 hφ).comp e, fun g k ↦ ?_⟩
    have hgk := congrArg e (hfφ g k)
    rw [hG, cocyclesMap2_apply] at hgk
    simp only [f, map_add, map_sub, AddMonoidHom.id_apply, AddEquiv.apply_symm_apply] at hgk
    refine Eq.trans hgk.symm ?_
    simp only [Function.comp_apply]
    abel

end TauCeti
