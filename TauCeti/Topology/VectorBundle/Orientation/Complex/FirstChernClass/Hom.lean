/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Topology.VectorBundle.Orientation.Complex.DisjointZeros
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass
public import TauCeti.Topology.VectorBundle.Hom
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# First Chern classes and evaluation of line bundle homomorphisms

Two continuous sections of a complex line bundle and its Hom line with disjoint zero sets
give a section of the target line by evaluation. This recovers the first Chern class of the
target as the sum of those of the source and Hom line.
-/

public noncomputable section
open Bundle Set Module FiberBundle
open scoped Topology

namespace TauCeti

variable {B : Type} [TopologicalSpace B]
  {F₁ F₂ : Type} [NormedAddCommGroup F₁] [NormedAddCommGroup F₂]
  [NormedSpace ℂ F₁] [NormedSpace ℂ F₂] [NormedSpace ℝ F₁] [NormedSpace ℝ F₂]
  [IsScalarTower ℝ ℂ F₁] [IsScalarTower ℝ ℂ F₂]
  [FiniteDimensional ℂ F₁] [FiniteDimensional ℂ F₂]
  {E G : B → Type}
  [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)]
  [∀ b, Module ℂ (E b)] [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
  [TopologicalSpace (TotalSpace F₁ E)] [FiberBundle F₁ E] [VectorBundle ℂ F₁ E]
  [∀ b, TopologicalSpace (G b)] [∀ b, AddCommGroup (G b)]
  [∀ b, Module ℂ (G b)] [∀ b, Module ℝ (G b)] [∀ b, IsScalarTower ℝ ℂ (G b)]
  [TopologicalSpace (TotalSpace F₂ G)] [FiberBundle F₂ G] [VectorBundle ℂ F₂ G]

variable [∀ b, IsTopologicalAddGroup (E b)] [∀ b, ContinuousSMul ℂ (E b)]
  [∀ b, IsTopologicalAddGroup (G b)] [∀ b, ContinuousSMul ℂ (G b)]

local notation "F" => (F₁ →L[ℂ] F₂)
local notation "V" => (fun b ↦ E b →L[ℂ] G b)

private def continuousLinearEquivOfRankOne {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup X] [AddCommGroup Y] [Module ℂ X] [Module ℂ Y]
    [IsTopologicalAddGroup X] [IsTopologicalAddGroup Y] [ContinuousSMul ℂ X] [ContinuousSMul ℂ Y]
    [T2Space X] [T2Space Y] (hX : finrank ℂ X = 1) (hY : finrank ℂ Y = 1)
    (f : X →L[ℂ] Y) (hf : f ≠ 0) : X ≃L[ℂ] Y :=
  have _hfinX := Module.finite_of_finrank_eq_succ hX
  have _hfinY := Module.finite_of_finrank_eq_succ hY
  have hn : f.toLinearMap ≠ 0 := fun h ↦ hf (ContinuousLinearMap.ext fun x ↦ DFunLike.congr_fun h x)
  have hs := surjective_of_ne_zero_of_finrank_eq_one hY hn
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (hX.trans hY.symm)).mpr hs
  (LinearEquiv.ofBijective f.toLinearMap ⟨hi, hs⟩).toContinuousLinearEquiv

@[simp] private theorem continuousLinearEquivOfRankOne_apply {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [AddCommGroup X] [AddCommGroup Y]
    [Module ℂ X] [Module ℂ Y] [IsTopologicalAddGroup X] [IsTopologicalAddGroup Y]
    [ContinuousSMul ℂ X] [ContinuousSMul ℂ Y] [T2Space X] [T2Space Y]
    (hX : finrank ℂ X = 1) (hY : finrank ℂ Y = 1) (f : X →L[ℂ] Y) (hf : f ≠ 0) (x : X) :
    continuousLinearEquivOfRankOne hX hY f hf x = f x := rfl

/-- For a continuous section of a complex line and a continuous Hom section into another complex
line, disjoint closed sets containing the two zero sets give
`c₁(G) = c₁(E) + c₁(Hom(E,G))`. -/
theorem firstChernClass_eq_add_firstChernClass_hom_of_disjoint
    (hn₁ : finrank ℂ F₁ = 1) (hn₂ : finrank ℂ F₂ = 1)
    {s : ∀ b, E b} {d : ∀ b, V b}
    (hs : Continuous fun b ↦ TotalSpace.mk' F₁ b (s b))
    (hd : Continuous fun b ↦ TotalSpace.mk' F b (d b))
    {Z W : Set B} (hZ : IsClosed Z) (hW : IsClosed W) (hZW : Disjoint Z W)
    (hs0 : ∀ b ∉ Z, s b ≠ 0) (hd0 : ∀ b ∉ W, d b ≠ 0) :
    firstChernClass F₂ G = firstChernClass F₁ E + firstChernClass F V := by
  classical
  have hE (b : B) : finrank ℂ (E b) = 1 := (VectorBundle.finrank_eq ℂ F₁ E b).trans hn₁
  have hG (b : B) : finrank ℂ (G b) = 1 := (VectorBundle.finrank_eq ℂ F₂ G b).trans hn₂
  let e₁ : F₁ ≃L[ℂ] ℂ := ContinuousLinearEquiv.ofFinrankEq (hn₁.trans (finrank_self ℂ).symm)
  let e₂ : F₂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.ofFinrankEq (hn₂.trans (finrank_self ℂ).symm)
  have hF : finrank ℂ F = 1 := ((e₁.arrowCongr e₂).trans
    (ContinuousLinearMap.toSpanSingletonLIE ℂ ℂ).symm.toContinuousLinearEquiv).finrank_eq.trans
      (finrank_self ℂ)
  have hV (b : B) : finrank ℂ (V b) = 1 := (VectorBundle.finrank_eq ℂ F V b).trans hF
  let (b : B) : T2Space (E b) :=
    (VectorBundle.continuousLinearEquivAt ℂ F₁ E b).symm.toHomeomorph.t2Space
  let (b : B) : T2Space (G b) :=
    (VectorBundle.continuousLinearEquivAt ℂ F₂ G b).symm.toHomeomorph.t2Space
  let (b : B) : T2Space (V b) :=
    (VectorBundle.continuousLinearEquivAt ℂ F V b).symm.toHomeomorph.t2Space
  let : ∀ b, IsTopologicalAddGroup (V b) := VectorBundle.isTopologicalAddGroup ℂ F V
  let : ∀ b, ContinuousSMul ℂ (V b) := VectorBundle.continuousSMul ℂ F V
  let (b : B) : IsNormableSpace ℂ (E b) :=
    (VectorBundle.continuousLinearEquivAt ℂ F₁ E b).isNormableSpace
  let (b : B) : IsNormableSpace ℂ (G b) :=
    (VectorBundle.continuousLinearEquivAt ℂ F₂ G b).isNormableSpace
  let (b : B) : FiniteDimensional ℂ (V b) := VectorBundle.finiteDimensional ℂ F V b
  let (b : B) : FiniteDimensional ℂ (G b) := VectorBundle.finiteDimensional ℂ F₂ G b
  let e (b : B) : E b ≃L[ℂ] G b :=
    if h : b ∉ W then continuousLinearEquivOfRankOne (hE b) (hG b) (d b) (hd0 b h)
    else ((VectorBundle.continuousLinearEquivAt ℂ F₁ E b).trans e₁).trans
      ((VectorBundle.continuousLinearEquivAt ℂ F₂ G b).trans e₂).symm
  have happ (b : B) (hb : b ∉ Z) : ContinuousLinearMap.apply ℂ (G b) (s b) ≠ 0 := by
    intro hz
    let g := ((VectorBundle.continuousLinearEquivAt ℂ F₁ E b).trans e₁).trans
      ((VectorBundle.continuousLinearEquivAt ℂ F₂ G b).trans e₂).symm
    have hz' : g (s b) = 0 :=
      (DFunLike.congr_fun hz g.toContinuousLinearMap).trans (zero_apply _)
    exact hs0 b hb (g.injective (hz'.trans (map_zero g).symm))
  let a (b : B) : V b ≃L[ℂ] G b :=
    if h : b ∉ Z then continuousLinearEquivOfRankOne (hV b) (hG b)
      (ContinuousLinearMap.apply ℂ (G b) (s b)) (happ b h)
    else ContinuousLinearEquiv.ofFinrankEq ((hV b).trans (hG b).symm)
  have he (b : B) (hb : b ∉ W) (v : E b) : e b v = d b v := by simp [e, hb]
  have ha (b : B) (hb : b ∉ Z) (v : V b) : a b v = v (s b) := by simp [a, hb]
  have hc₁ : ContinuousOn (fun p : TotalSpace F₁ E ↦ TotalSpace.mk' F₂ p.proj (e p.proj p.snd))
      (π F₁ E ⁻¹' Wᶜ) := by
    refine ((hd.comp (continuous_proj F₁ E)).clm_bundle_apply continuous_id).continuousOn.congr ?_
    intro p hp
    exact congrArg (TotalSpace.mk' F₂ p.proj) (he p.proj hp p.snd)
  have hc₂ : ContinuousOn (fun p : TotalSpace F V ↦ TotalSpace.mk' F₂ p.proj (a p.proj p.snd))
      (π F V ⁻¹' Zᶜ) := by
    refine (continuous_id.clm_bundle_apply (hs.comp (continuous_proj F V))).continuousOn.congr ?_
    intro p hp
    exact congrArg (TotalSpace.mk' F₂ p.proj) (ha p.proj hp p.snd)
  rw [firstChernClass_eq_lineFirstChernClass hn₂,
    firstChernClass_eq_lineFirstChernClass hn₁, firstChernClass_eq_lineFirstChernClass hF]
  exact lineFirstChernClass_eq_add_of_disjoint hn₁ hF hn₂
    hZ hW hZW hs hs0 hd hd0 (hd.clm_bundle_apply hs) hc₁ (fun b hb ↦ he b hb (s b))
    hc₂ (fun b hb ↦ ha b hb (d b))

end TauCeti
