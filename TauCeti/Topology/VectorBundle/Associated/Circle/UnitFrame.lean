/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactness.Paracompact
public import TauCeti.Topology.VectorBundle.Associated.Basic
public import TauCeti.Topology.VectorBundle.Associated.Circle
public import TauCeti.Topology.VectorBundle.Trivialization
import TauCeti.Topology.VectorBundle.Riemannian.ComplexNorm
import TauCeti.Topology.VectorBundle.Section.Basic
import TauCeti.Topology.VectorBundle.Smul

/-!
# Complex line bundles are associated with principal circle bundles

Let `L → B` be a complex line bundle over a normal paracompact space, for instance a paracompact
Hausdorff space. This file shows that `L` is the line `P ×_{U(1)} ℂ` of a principal circle bundle
`P → B` (`TauCeti.exists_principalBundle_circle_associatedBundle_equiv`). So statements about the
lines of principal circle bundles, such as their classification by the first Chern class over a
compact manifold, apply to all complex line bundles.

A complex line bundle over such a base has a continuous Hermitian fibre norm: a continuous
function on the total space, positive off the zero section and absolutely homogeneous for complex
scalars (`TauCeti.exists_continuous_smul_eq_norm_mul_and_pos`), which on a line is a norm on each
fibre. Local frames of unit length differ by functions with values in `U(1)`. These form a
cocycle, `P` is the principal bundle glued from it, and `[p, z] ↦ z p u` identifies
`P ×_{U(1)} ℂ` with `L`, for a unit frame `u` in whose chart the point of `P` is `p ∈ U(1)`.

## Main results

* `TauCeti.exists_principalBundle_circle_associatedBundle_equiv`: every complex line bundle is the
  line of a principal circle bundle.

## References

* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 5, §7 (reduction of the structure group of a vector bundle to the unitary group).
-/

public section

noncomputable section

open Bundle Module MulOpposite Set Topology

namespace TauCeti

variable {B : Type*} [TopologicalSpace B] [NormalSpace B] [ParacompactSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {L : B → Type*} [TopologicalSpace (TotalSpace F L)] [∀ b, AddCommGroup (L b)]
  [∀ b, Module ℂ (L b)] [∀ b, TopologicalSpace (L b)] [FiberBundle F L] [VectorBundle ℂ F L]

omit [NormalSpace B] [ParacompactSpace B] in
/-- Local unit frames of a line with a Hermitian fibre norm, with the circle-valued transition
functions between them. -/
private theorem exists_unitFrame (hF : finrank ℂ F = 1) {ν : TotalSpace F L → ℝ} (hν : Continuous ν)
    (hνs : ∀ b (c : ℂ) (v : L b), ν ⟨b, c • v⟩ = ‖c‖ * ν ⟨b, v⟩)
    (hν₀ : ∀ b (v : L b), v ≠ 0 → 0 < ν ⟨b, v⟩) :
    ∃ (u : B → ∀ b, L b) (c : B → B → B → Circle),
      (∀ x, ∀ b ∈ (trivializationAt F L x).baseSet,
        ContinuousAt (fun b ↦ TotalSpace.mk' F b (u x b)) b ∧ u x b ≠ 0) ∧
      (∀ x y, ContinuousOn (c x y)
        ((trivializationAt F L x).baseSet ∩ (trivializationAt F L y).baseSet)) ∧
      ∀ x y, ∀ b ∈ (trivializationAt F L x).baseSet ∩ (trivializationAt F L y).baseSet,
        u x b = (c x y b : ℂ) • u y b := by
  have := Module.nontrivial_of_finrank_pos (R := ℂ) (hF ▸ one_pos)
  have : FiniteDimensional ℂ F := .of_finrank_pos (hF ▸ one_pos)
  choose σ hσ using fun x ↦
    (trivializationAt F L x).exists_forall_mem_baseSet_continuousAt_and_ne_zero ℂ
  let u (x b : B) : L b := ((ν ⟨b, σ x b⟩)⁻¹ : ℂ) • σ x b
  have hu (x b : B) (hb : b ∈ (trivializationAt F L x).baseSet) :
      ContinuousAt (fun b ↦ TotalSpace.mk' F b (u x b)) b ∧ u x b ≠ 0 ∧ ν ⟨b, u x b⟩ = 1 := by
    have hpos := hν₀ b _ (hσ x b hb).2
    have hne : (ν ⟨b, σ x b⟩ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hpos.ne'
    refine ⟨?_, smul_ne_zero (inv_ne_zero hne) (hσ x b hb).2, ?_⟩
    · have h : ContinuousAt (fun b ↦ ν ⟨b, σ x b⟩) b :=
        ContinuousAt.comp (f := fun b ↦ TotalSpace.mk' F b (σ x b)) hν.continuousAt (hσ x b hb).1
      exact ((Complex.continuous_ofReal.continuousAt.comp h).inv₀ hne).smul_section (hσ x b hb).1
    · rw [hνs, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le, inv_mul_cancel₀ hpos.ne']
  have hc (x y b : B)
      (hb : b ∈ (trivializationAt F L x).baseSet ∩ (trivializationAt F L y).baseSet) :
      ∃ c : Circle, u x b = (c : ℂ) • u y b := by
    have hz := VectorBundle.lineCoord_smul_self (F := F) hF (hu y b hb.2).2.1 (u x b)
    set z := VectorBundle.lineCoord (F := F) hF (hu y b hb.2).2.1 (u x b)
    have hz₁ : ‖z‖ = 1 := by
      have := hνs b z (u y b)
      rwa [hz, (hu x b hb.1).2.2, (hu y b hb.2).2.2, mul_one, eq_comm] at this
    exact ⟨⟨z, mem_sphere_zero_iff_norm.2 hz₁⟩, hz.symm⟩
  choose! c hc using hc
  refine ⟨u, c, fun x b hb ↦ ⟨(hu x b hb).1, (hu x b hb).2.1⟩, fun x y ↦ ?_, hc⟩
  have hO := (trivializationAt F L x).open_baseSet.inter (trivializationAt F L y).open_baseSet
  refine fun b hb ↦
    ContinuousAt.continuousWithinAt (Topology.IsInducing.subtypeVal.continuousAt_iff.2 ?_)
  refine VectorBundle.continuousAt_of_eventually_eq_smul (φ := fun b ↦ TotalSpace.mk' F b (u y b))
    (hu y b hb.2).1 (hu x b hb.1).1 ?_ (hu y b hb.2).2.1
  filter_upwards [hO.mem_nhds hb] with b' hb'
  exact congrArg (TotalSpace.mk' F b') (hc x y b' hb')

omit [TopologicalSpace B] [NormalSpace B] [ParacompactSpace B] [∀ b, TopologicalSpace (L b)] in
/-- The transition functions between unit frames form a cocycle. -/
private theorem unitFrame_cocycle {U : B → Set B} {u : B → ∀ b, L b} {c : B → B → B → Circle}
    (hu : ∀ x, ∀ b ∈ U x, u x b ≠ 0)
    (hc : ∀ x y, ∀ b ∈ U x ∩ U y, u x b = (c x y b : ℂ) • u y b) (x y z b : B)
    (hb : b ∈ U x ∩ U y ∩ U z) : c y z b * c x y b = c x z b := by
  refine Circle.ext (smul_left_injective ℂ (hu z b hb.2) ?_)
  dsimp only
  rw [← hc x z b ⟨hb.1.1, hb.2⟩, hc x y b hb.1, hc y z b ⟨hb.1.2, hb.2⟩, smul_smul, Circle.coe_mul,
    mul_comm]

omit [NormalSpace B] [ParacompactSpace B] in
/-- The map `p ↦ p • u` from the circle bundle glued from unit frames `u` to the line is
continuous. -/
private theorem continuous_smul_unitFrame {U : B → Set B} (hU : ∀ x, IsOpen (U x))
    (hUx : ∀ x, x ∈ U x) {u : B → ∀ b, L b} {c : B → B → B → Circle}
    (hu : ∀ x, ∀ b ∈ U x, ContinuousAt (fun b ↦ TotalSpace.mk' F b (u x b)) b)
    (hcc : ∀ x y, ContinuousOn (c x y) (U x ∩ U y))
    (hc : ∀ x y, ∀ b ∈ U x ∩ U y, u x b = (c x y b : ℂ) • u y b)
    (hmul : ∀ x y z, ∀ b ∈ U x ∩ U y ∩ U z, c y z b * c x y b = c x z b) :
    let Z := fiberBundleCoreOfGroupCocycle U c hmul Circle hU id hUx hcc
    let α (b : B) (p : Circle) : L b := (p : ℂ) • u b b
    Continuous fun p : TotalSpace Circle Z.Fiber ↦ TotalSpace.mk' F p.proj (α p.proj p.snd) := by
  intro Z α
  have hZ (x : B) : (Z.localTriv x).baseSet = U x :=
    fiberBundleCoreOfGroupCocycle_localTriv_baseSet ..
  refine continuous_iff_continuousAt.2 fun p₀ ↦ ?_
  have hp₀ : p₀ ∈ (Z.localTriv p₀.proj).source :=
    (Trivialization.mem_source _).2 (hZ _ ▸ hUx _)
  have h₁ : ContinuousAt (fun p : TotalSpace Circle Z.Fiber ↦
      (((Z.localTriv p₀.proj p).2 : Circle) : ℂ)) p₀ :=
    continuous_subtypeVal.continuousAt.comp ((Z.localTriv p₀.proj).continuousAt hp₀).snd
  have h₂ : ContinuousAt (fun p : TotalSpace Circle Z.Fiber ↦
      TotalSpace.mk' F p.proj (u p₀.proj p.proj)) p₀ :=
    ContinuousAt.comp (f := TotalSpace.proj) (g := fun b ↦ TotalSpace.mk' F b (u p₀.proj b))
      (hu p₀.proj p₀.proj (hUx _)) (FiberBundle.continuous_proj Circle Z.Fiber).continuousAt
  refine ((VectorBundle.continuous_smul ℂ F L).continuousAt.comp (h₁.prodMk h₂)).congr ?_
  filter_upwards [(Z.localTriv p₀.proj).open_source.mem_nhds hp₀] with p hp
  have hp' : p.proj ∈ U p₀.proj := hZ _ ▸ (Trivialization.mem_source _).1 hp
  let w : Circle := p.snd
  have hloc : (Z.localTriv p₀.proj p).2 = c p.proj p₀.proj p.proj * w :=
    congrArg Prod.snd (fiberBundleCoreOfGroupCocycle_localTriv_apply ..)
  refine congrArg (TotalSpace.mk' F p.proj) ?_
  dsimp only
  rw [hloc, Circle.coe_mul, mul_comm, mul_smul, ← hc p.proj p₀.proj p.proj ⟨hUx _, hp'⟩]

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
  obtain ⟨ν, hν, hνs, hν₀⟩ := exists_continuous_smul_eq_norm_mul_and_pos F L
  obtain ⟨u, c, hu, hcc, hcu⟩ := exists_unitFrame hF hν hνs hν₀
  have hmem (b : B) := FiberBundle.mem_baseSet_trivializationAt' (F := F) (E := L) b
  have hmul := unitFrame_cocycle (U := fun x ↦ (trivializationAt F L x).baseSet)
    (fun x b hb ↦ (hu x b hb).2) hcu
  let Z := fiberBundleCoreOfGroupCocycle _ c hmul Circle
    (fun x ↦ (trivializationAt F L x).open_baseSet) id hmem hcc
  -- The point `p` of `P` over `b` is the unit vector `p • u b b` of `L`.
  have hα := continuous_smul_unitFrame (fun x ↦ (trivializationAt F L x).open_baseSet) hmem
    (fun x b hb ↦ (hu x b hb).1) hcc hcu hmul
  let p₁ (b : B) : Z.Fiber b := (1 : Circle)
  refine ⟨Z.Fiber, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    fun b ↦ (AssociatedBundle.mkContinuousLinearEquiv ℂ Circle (p₁ b)).symm.trans
      (VectorBundle.lineCoord (F := F) hF (hu b b (hmem b)).2).symm, ?_⟩
  refine (AssociatedBundle.isOpenQuotientMap_totalSpaceMk_mk Circle Z.Fiber ℂ).isQuotientMap
    |>.continuous_iff.2 ?_
  refine (continuous_snd.smul_totalSpace (hα.comp continuous_fst)).congr fun ⟨⟨b, p⟩, z⟩ ↦ ?_
  -- `[p, z] = [1, p z]`.
  let w : Circle := p
  have hp : AssociatedBundle.mk Circle (P := Z.Fiber) p z =
      AssociatedBundle.mkContinuousLinearEquiv ℂ Circle (p₁ b) (w • z) := by
    rw [AssociatedBundle.mkContinuousLinearEquiv_apply, ← AssociatedBundle.mk_smul]
    refine congrArg (fun q ↦ AssociatedBundle.mk Circle (P := Z.Fiber) q z) ?_
    exact ((Z.fiber_op_smul (op w) (p₁ b)).trans (one_mul w)).symm
  refine congrArg (TotalSpace.mk' F b) ?_
  dsimp only [Function.comp_apply]
  rw [ContinuousLinearEquiv.trans_apply, hp, ContinuousLinearEquiv.symm_apply_apply,
    VectorBundle.lineCoord_symm_apply, Circle.smul_def, smul_eq_mul, mul_comm, mul_smul]

end TauCeti
