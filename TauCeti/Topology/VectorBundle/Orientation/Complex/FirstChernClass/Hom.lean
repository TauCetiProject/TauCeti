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

local notation "F" => (F₁ →L[ℂ] F₂)
local notation "V" => (fun b ↦ E b →L[ℂ] G b)

/-- For a continuous section of a complex line and a continuous Hom section into another complex
line, disjoint closed sets containing the two zero sets give
`c₁(G) = c₁(E) + c₁(Hom(E,G))`. -/
theorem firstChernClass_eq_add_firstChernClass_hom_of_disjoint
    (hn₁ : finrank ℂ F₁ = 1) (hn₂ : finrank ℂ F₂ = 1)
    {s : ∀ b, E b} {d : ∀ b, V b}
    (hs : Continuous fun b ↦ TotalSpace.mk' F₁ b (s b)) :
    letI := VectorBundle.isTopologicalAddGroup ℂ F₁ E
    letI := VectorBundle.continuousSMul ℂ F₁ E
    letI := VectorBundle.isTopologicalAddGroup ℂ F₂ G
    letI := VectorBundle.continuousSMul ℂ F₂ G
    ∀ (_ : Continuous fun b ↦ TotalSpace.mk' F b (d b))
      {Z W : Set B} (_ : IsClosed Z) (_ : IsClosed W) (_ : Disjoint Z W)
      (_ : ∀ b ∉ Z, s b ≠ 0) (_ : ∀ b ∉ W, d b ≠ 0),
      firstChernClass F₂ G = firstChernClass F₁ E + firstChernClass F V := by
  intro hd Z W hZ hW hZW hs0 hd0
  let := VectorBundle.isTopologicalAddGroup ℂ F₁ E
  let := VectorBundle.continuousSMul ℂ F₁ E
  let := VectorBundle.isTopologicalAddGroup ℂ F₂ G
  let := VectorBundle.continuousSMul ℂ F₂ G
  let e₁ : F₁ ≃L[ℂ] ℂ := ContinuousLinearEquiv.ofFinrankEq (hn₁.trans (finrank_self ℂ).symm)
  let e₂ : F₂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.ofFinrankEq (hn₂.trans (finrank_self ℂ).symm)
  have hF : finrank ℂ F = 1 := ((e₁.arrowCongr e₂).trans
    (ContinuousLinearMap.toSpanSingletonLIE ℂ ℂ).symm.toContinuousLinearEquiv).finrank_eq.trans
      (finrank_self ℂ)
  -- `ContinuousLinearMap.apply` needs normable fibres.
  let (b : B) : IsNormableSpace ℂ (E b) :=
    (VectorBundle.continuousLinearEquivAt ℂ F₁ E b).isNormableSpace
  let (b : B) : IsNormableSpace ℂ (G b) :=
    (VectorBundle.continuousLinearEquivAt ℂ F₂ G b).isNormableSpace
  have happ (b : B) (hb : b ∉ Z) : ContinuousLinearMap.apply ℂ (G b) (s b) ≠ 0 := by
    intro hz
    let g := ((VectorBundle.continuousLinearEquivAt ℂ F₁ E b).trans e₁).trans
      ((VectorBundle.continuousLinearEquivAt ℂ F₂ G b).trans e₂).symm
    have hz' : g (s b) = 0 :=
      (DFunLike.congr_fun hz g.toContinuousLinearMap).trans (zero_apply _)
    exact hs0 b hb (g.injective (hz'.trans (map_zero g).symm))
  obtain ⟨e, hc₁, he⟩ := exists_continuousLinearEquiv_eq_of_ne_zero hn₁ hn₂ (f := d)
    ((hd.comp (continuous_proj F₁ E)).clm_bundle_apply continuous_id).continuousOn hd0
  obtain ⟨a, hc₂, ha⟩ := exists_continuousLinearEquiv_eq_of_ne_zero hF hn₂
    (f := fun b ↦ ContinuousLinearMap.apply ℂ (G b) (s b))
    (continuous_id.clm_bundle_apply (hs.comp (continuous_proj F V))).continuousOn happ
  rw [firstChernClass_eq_lineFirstChernClass hn₂,
    firstChernClass_eq_lineFirstChernClass hn₁, firstChernClass_eq_lineFirstChernClass hF]
  exact lineFirstChernClass_eq_add_of_disjoint hn₁ hF hn₂
    hZ hW hZW hs hs0 hd hd0 (hd.clm_bundle_apply hs) hc₁ (fun b hb ↦ he b hb (s b))
    hc₂ (fun b hb ↦ ha b hb (d b))

end TauCeti
