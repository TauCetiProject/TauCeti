/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Topology.Compactness.Paracompact
public import TauCeti.Topology.VectorBundle.Associated.Basic
public import TauCeti.Topology.VectorBundle.Associated.Circle
import TauCeti.Topology.VectorBundle.Associated.Extension
import TauCeti.Topology.VectorBundle.OrthonormalFrame.Associated
import TauCeti.Topology.VectorBundle.Riemannian.ComplexInnerProductSpace

/-!
# Complex line bundles are associated with principal circle bundles

Let `L → B` be a complex line bundle over a normal paracompact space, for instance a paracompact
Hausdorff space. This file shows that `L` is the line `P ×_{U(1)} ℂ` of a principal circle bundle
`P → B` (`TauCeti.exists_principalBundle_circle_associatedBundle_equiv`). So statements about the
lines of principal circle bundles, such as their classification by the first Chern class over a
compact manifold, apply to all complex line bundles.

A complex line bundle over such a base has a continuous Hermitian metric
(`TauCeti.exists_continuousRiemannianMetric_inner_smul_I`). The bundle `P` is its bundle of unitary
frames `φ : ℂ ≃ L b` (`TauCeti.OrthonormalFrameBundle.Fiber`), whose structure group is the unitary
group of `ℂ`, read as a circle bundle by extension along `g ↦ g 1`. The isomorphism sends
`[φ, z]` to `φ z` (`TauCeti.OrthonormalFrameBundle.associatedLinearIsometryEquiv`).

## Main results

* `TauCeti.exists_principalBundle_circle_associatedBundle_equiv`: every complex line bundle is the
  line of a principal circle bundle.

## References

* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 5, §7 (reduction of the structure group of a vector bundle to the unitary group).
-/

public section

noncomputable section

open Bundle Module

namespace TauCeti

variable {B : Type*} [TopologicalSpace B] [NormalSpace B] [ParacompactSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {L : B → Type*} [TopologicalSpace (TotalSpace F L)] [∀ b, AddCommGroup (L b)]
  [∀ b, Module ℂ (L b)] [∀ b, TopologicalSpace (L b)] [FiberBundle F L] [VectorBundle ℂ F L]

section Hermitian

/- The frames are modelled on a complex line `V` with an isometry `e : V ≃ ℂ`. The case `V = ℂ` is
all that is used, but there instance search compares two scalar actions of `ℂ →L[ℂ] ℂ` on `ℂ`,
and times out. -/
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  (e : V ≃ₗᵢ[ℂ] ℂ)

/-- A unitary transformation `g` of a complex line is multiplication by its value at `1`. -/
private theorem apply_unitary_apply (g : unitary (V →L[ℂ] V)) (v : V) :
    e ((g : V →L[ℂ] V) v) = e ((g : V →L[ℂ] V) (e.symm 1)) * e v := by
  conv_lhs => rw [← e.symm_apply_apply v, ← mul_one (e v), ← smul_eq_mul, map_smul, map_smul,
    map_smul, smul_eq_mul, mul_comm]

/-- The unitary group of a complex line as the circle, `g ↦ g 1`. -/
private def unitaryToCircle : unitary (V →L[ℂ] V) →* Circle where
  toFun g := ⟨e ((g : V →L[ℂ] V) (e.symm 1)), mem_sphere_zero_iff_norm.2 <| by
    rw [e.norm_map, Unitary.norm_map, e.symm.norm_map, norm_one]⟩
  map_one' := Circle.ext (e.apply_symm_apply 1)
  map_mul' g h := Circle.ext (apply_unitary_apply e g ((h : V →L[ℂ] V) (e.symm 1)))

private theorem continuous_unitaryToCircle : Continuous (unitaryToCircle e) :=
  (e.continuous.comp ((ContinuousLinearMap.apply ℂ V (e.symm 1)).continuous.comp
    continuous_subtypeVal)).subtype_mk _

private theorem apply_unitary_smul (g : unitary (V →L[ℂ] V)) (v : V) :
    e.toContinuousLinearEquiv (g • v) = unitaryToCircle e g • e.toContinuousLinearEquiv v :=
  apply_unitary_apply e g v

variable (F) in
include e in
/-- **The circle bundle of a Hermitian line bundle**: the bundle of its unitary frames
`φ : V ≃ E b`, with structure group read as the circle. The isomorphism sends `[φ, e v]` to
`φ v`. -/
private theorem exists_principalBundle_circle_of_continuousFiberNorm {B : Type*}
    [TopologicalSpace B] (E : B → Type*) [TopologicalSpace (TotalSpace F E)]
    [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℂ (E b)] [FiberBundle F E]
    [VectorBundle ℂ F E] [ContinuousFiberNorm F E] (hF : finrank ℂ F = 1) :
    ∃ (P : B → Type) (_ : TopologicalSpace (TotalSpace Circle P)) (_ : ∀ b, TopologicalSpace (P b))
      (_ : FiberBundle Circle P) (_ : ∀ b, MulAction Circleᵐᵒᵖ (P b)) (_ : PrincipalBundle Circle P)
      (Φ : ∀ b, AssociatedBundle Circle P ℂ b ≃L[ℂ] E b),
      Continuous fun v : TotalSpace ℂ (AssociatedBundle Circle P ℂ) ↦
        TotalSpace.mk' F v.proj (Φ v.proj v.snd) := by
  have : FiniteDimensional ℂ F := .of_finrank_pos (hF ▸ one_pos)
  have : FiniteDimensional ℂ V := e.symm.toLinearEquiv.finiteDimensional
  have : Fact (finrank ℂ V = finrank ℂ F) :=
    ⟨(e.toLinearEquiv.finrank_eq.trans (finrank_self ℂ)).trans hF.symm⟩
  have hρ := continuous_unitaryToCircle e
  have he := apply_unitary_smul e
  refine ⟨PrincipalBundle.Extend (OrthonormalFrameBundle.Fiber ℂ F E V) (unitaryToCircle e) hρ,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    fun b ↦ (PrincipalBundle.Extend.associatedEquivOfEquivariant _ hρ _ he b).symm.trans
      (OrthonormalFrameBundle.associatedLinearIsometryEquiv ℂ F E V b).toContinuousLinearEquiv, ?_⟩
  exact ((OrthonormalFrameBundle.associatedBundleHomeomorph ℂ F E V).continuous.comp
    (PrincipalBundle.Extend.continuous_associatedEquivOfEquivariant_symm _ hρ _ he)).congr fun _ ↦
      OrthonormalFrameBundle.associatedBundleHomeomorph_apply _

end Hermitian

variable (F L) in
/-- **Every complex line bundle is the line of a principal circle bundle.** For a complex line
bundle `L` over a normal paracompact space there are a principal circle bundle `P` and complex
linear isomorphisms `P ×_{U(1)} ℂ ≃ L`, continuous on total spaces. The inverses are then continuous
as well (`TauCeti.continuous_bundle_symm`). -/
theorem exists_principalBundle_circle_associatedBundle_equiv (hF : finrank ℂ F = 1) :
    ∃ (P : B → Type) (_ : TopologicalSpace (TotalSpace Circle P)) (_ : ∀ b, TopologicalSpace (P b))
      (_ : FiberBundle Circle P) (_ : ∀ b, MulAction Circleᵐᵒᵖ (P b)) (_ : PrincipalBundle Circle P)
      (Φ : ∀ b, AssociatedBundle Circle P ℂ b ≃L[ℂ] L b),
      Continuous fun v : TotalSpace ℂ (AssociatedBundle Circle P ℂ) ↦
        TotalSpace.mk' F v.proj (Φ v.proj v.snd) := by
  have : FiniteDimensional ℂ F := .of_finrank_pos (hF ▸ one_pos)
  have (b : B) : IsTopologicalAddGroup (L b) := VectorBundle.isTopologicalAddGroup ℂ F L b
  have (b : B) : ContinuousSMul ℂ (L b) := VectorBundle.continuousSMul ℂ F L b
  let : VectorBundle ℝ F L := VectorBundle.restrictScalars ℝ ℂ F L
  -- The fibres of `L` are Hermitian lines for `g`, and their norms are continuous.
  obtain ⟨g, hg⟩ := exists_continuousRiemannianMetric_inner_smul_I F L
  let : RiemannianBundle L := ⟨g.toRiemannianMetric⟩
  let := g.toRiemannianMetric.complexInnerProductSpace hg
  exact exists_principalBundle_circle_of_continuousFiberNorm F (.refl ℂ ℂ) L hF

end TauCeti
