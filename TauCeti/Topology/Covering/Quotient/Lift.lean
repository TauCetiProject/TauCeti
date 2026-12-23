/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Topology.Homotopy.Lifting
public import TauCeti.Topology.IsLocalHomeomorph.Basic

/-!
# Lifts between subgroup orbit coverings

For a faithful continuous action on a preconnected space, a subgroup whose orbit
projection is a covering is exactly the set of ambient group elements acting
trivially downstairs. This identifies conjugated subgroups and the ambiguity of
lifts between orbit spaces.

For a covering map, a local inverse chart through a point of a lifted path recovers the lifted
path near that parameter.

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


namespace IsCoveringMap

open Filter Function Topology unitInterval

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
  {p : E → B} (hp : IsCoveringMap p)

local notation "liftPath(" hp ", " γ ", " τ ")" =>
  (IsCoveringMap.liftPath hp
    (Path.toContinuousMap γ) (Subtype.val τ)
    (Eq.trans (Path.source γ) (Eq.symm (Subtype.property τ))))

/-- Projecting the lifted path at a parameter recovers the original path there. -/
theorem project_liftPath {x y : B} (γ : Path x y) (τ : p ⁻¹' {x}) (t : I) :
    p (liftPath(hp, γ, τ) t) = γ t :=
  congrFun (hp.liftPath_lifts γ.toContinuousMap τ (γ.source.trans τ.property.symm)) t

/-- Near a path parameter, the inverse chart through the lifted point recovers the lifted path. -/
theorem localInverseAt_comp_path_eventuallyEq_liftPath
    {x y : B} (γ : Path x y)
    (τ : p ⁻¹' {x}) (t : I) :
    (hp.isLocalHomeomorph.localInverseAt
        (liftPath(hp, γ, τ) t)) ∘ γ =ᶠ[𝓝 t]
      liftPath(hp, γ, τ) := by
  have hinv := hp.isLocalHomeomorph.localInverseAt_comp_eventuallyEq
    (e := liftPath(hp, γ, τ) t) continuousAt_id
    hp.isLocalHomeomorph.self_mem_localInverseAt_target (Eventually.of_forall fun _ ↦ rfl)
  have hpath := hinv.comp_tendsto
    (liftPath(hp, γ, τ)).continuous.continuousAt
  filter_upwards [hpath] with u hu
  simp only [Function.comp_apply, id_eq] at hu ⊢
  rwa [← hp.project_liftPath γ τ u]

end IsCoveringMap
