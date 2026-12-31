/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Lifts through quotient coverings

`IsQuotientCoveringMap.existsUnique_locallyConstant_smul` describes the unique locally
constant translation relating two continuous lifts through a quotient covering.

For a faithful continuous action on a preconnected space, a subgroup whose orbit
projection is a covering is exactly the set of ambient group elements acting
trivially downstairs. This identifies conjugated subgroups and the ambiguity of
lifts between orbit spaces.

The proof of `Subgroup.mem_iff_quotient_smul_eq` adapts the
arguments in `Geometry/Surfaces/Hyperbolic/OriginalMulticutTransportedFrames.lean`
and `Geometry/Fuchsian/Signature/ActualOrbifoldRigidity.lean`, under
`LowDimensionalTopology/`, from
[shuxuezhuyi/lean-low-dimensional-topology](https://github.com/shuxuezhuyi/lean-low-dimensional-topology),
revision `87c21bb4fc1850e4008020b21dc35b8d2e913655` (Apache 2.0).
-/

public section

namespace Subgroup

variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
  [FaithfulSMul G X] [ContinuousConstSMul G X] [PreconnectedSpace X]

/-- A subgroup giving an orbit covering consists precisely of the ambient group
elements whose action induces the identity on the orbit space. -/
theorem mem_iff_quotient_smul_eq (Γ : Subgroup G)
    (hp : IsCoveringMap (Quotient.mk (MulAction.orbitRel Γ X))) (a : G) :
    a ∈ Γ ↔ ∀ z : X, (⟦a • z⟧ : MulAction.orbitRel.Quotient Γ X) = ⟦z⟧ := by
  have hsmul (b : Γ) (z : X) : (⟦b • z⟧ : MulAction.orbitRel.Quotient Γ X) = ⟦z⟧ :=
    MulAction.orbitRel.Quotient.quotient_smul_eq
  refine ⟨fun ha ↦ hsmul ⟨a, ha⟩, fun hy ↦ ?_⟩
  rcases isEmpty_or_nonempty X with hX | hX
  · have ha : a = 1 := eq_of_smul_eq_smul fun z : X ↦ (hX.false z).elim
    simpa only [ha] using Γ.one_mem
  · obtain ⟨x⟩ := hX
    obtain ⟨b, hb⟩ := MulAction.orbitRel_apply.mp (Quotient.exact (hy x))
    have he : (fun z : X ↦ a • z) = (fun z : X ↦ b.val • z) :=
      hp.eq_of_comp_eq (continuous_const_smul a) (continuous_const_smul b.val)
        (funext fun z ↦ (hy z).trans (hsmul b z).symm) x hb.symm
    exact (eq_of_smul_eq_smul (congrFun he) : a = b.val).symm ▸ b.property

end Subgroup

namespace IsQuotientCoveringMap

open scoped Topology

variable {E X G : Type*} [TopologicalSpace E] [TopologicalSpace X] [Group G] [MulAction G E]
  {p : E → X} (hp : IsQuotientCoveringMap p G)

include hp in
/-- Two continuous lifts of the same map differ by a unique locally constant translation. -/
theorem existsUnique_locallyConstant_smul {Y : Type*} [TopologicalSpace Y] {s t : Y → E}
    (hs : Continuous s) (ht : Continuous t) (h : p ∘ s = p ∘ t) :
    ∃! g : LocallyConstant Y G, ∀ y, g y • s y = t y := by
  have := hp.toContinuousConstSMul
  have := hp.isCancelSMul
  choose g hg using fun y ↦ hp.apply_eq_iff_mem_orbit.mp (congrFun h.symm y)
  have hloc : IsLocallyConstant g := by
    refine (IsLocallyConstant.iff_eventually_eq g).mpr fun y ↦ ?_
    have ho := hp.isLocalHomeomorph.isLocallyInjective.isOpen_eqLocus
      (hs.const_smul (g y)) ht (funext fun z ↦ (hp.map_smul _).trans (congrFun h z))
    filter_upwards [ho.mem_nhds (hg y)] with z hz
    exact IsCancelSMul.right_cancel _ _ (s z) ((hg z).trans (Eq.symm hz))
  exact ⟨⟨g, hloc⟩, hg, fun k hk ↦ LocallyConstant.ext fun y ↦
    IsCancelSMul.right_cancel _ _ (s y) ((hk y).trans (hg y).symm)⟩

end IsQuotientCoveringMap
