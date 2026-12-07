/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Topology.VectorBundle.Basic

public import TauCeti.Analysis.Normed.Module.Ball.Retraction

import TauCeti.Topology.VectorBundle.Smul

/-!
# Fibrewise radial compression

Radial compression in each real seminormed fibre sends the whole fibre bijectively onto
its open unit ball. These maps preserve base points, fix the zero section, and have explicit
square-root formulas and inverse identities. They are the fibre maps used to parametrize
bounded bundle neighbourhoods by an entire vector bundle.

The construction uses Mathlib's `OpenPartialHomeomorph.univUnitBall`, by Yury Kudryashov
and Oliver Nash, separately in each fibre. Regularity on a bundle total space additionally
requires regularity of the fibre norm. For closed balls,
`Continuous.radialRetraction_totalSpace` obtains continuity from the bounded rescaling lemma
`Continuous.smul_totalSpace_of_norm_le`.
-/

public noncomputable section

open Bundle Set Metric

namespace Bundle.TotalSpace

variable {B : Type*} {V : B → Type*} {F : Type*}

variable [∀ b, SeminormedAddCommGroup (V b)] [∀ b, NormedSpace ℝ (V b)]

/-- Compress each fibre into its open unit ball, preserving the base point. -/
def radialMap (p : TotalSpace F V) : TotalSpace F V :=
  ⟨p.proj, OpenPartialHomeomorph.univUnitBall p.snd⟩

/-- Expand the open unit ball in each fibre to the whole fibre. The inverse identities
for this map hold on the open unit ball bundle. -/
def radialInverse (p : TotalSpace F V) : TotalSpace F V :=
  ⟨p.proj, OpenPartialHomeomorph.univUnitBall.symm p.snd⟩

/-- Radial compression in fibre coordinates. -/
theorem radialMap_apply (p : TotalSpace F V) :
    radialMap p =
      ⟨p.proj, (Real.sqrt (1 + ‖p.snd‖ ^ 2))⁻¹ • p.snd⟩ := by
  simp [radialMap, OpenPartialHomeomorph.univUnitBall_apply]

/-- Radial expansion in fibre coordinates. -/
theorem radialInverse_apply (p : TotalSpace F V) :
    radialInverse p =
      ⟨p.proj, (Real.sqrt (1 - ‖p.snd‖ ^ 2))⁻¹ • p.snd⟩ := by
  simp [radialInverse, OpenPartialHomeomorph.univUnitBall_symm_apply]

/-- Every compressed vector lies in the open unit ball of its fibre. -/
@[simp] theorem norm_radialMap_lt_one (p : TotalSpace F V) : ‖(radialMap p).snd‖ < 1 := by
  exact mem_ball_zero_iff.mp
    ((OpenPartialHomeomorph.univUnitBall (E := V p.proj)).map_source (mem_univ p.snd))

/-- Radial compression preserves the bundle projection. -/
@[simp] theorem radialMap_proj (p : TotalSpace F V) :
    (radialMap p).proj = p.proj := (rfl)

/-- Radial expansion preserves the bundle projection. -/
@[simp] theorem radialInverse_proj (p : TotalSpace F V) :
    (radialInverse p).proj = p.proj := (rfl)

/-- Radial compression fixes the zero section. -/
@[simp] theorem radialMap_zeroSection (b : B) :
    radialMap (zeroSection F V b) = zeroSection F V b := by
  dsimp [radialMap, zeroSection]
  congr 1
  exact OpenPartialHomeomorph.univUnitBall_apply_zero

/-- Radial expansion fixes the zero section. -/
@[simp] theorem radialInverse_zeroSection (b : B) :
    radialInverse (zeroSection F V b) = zeroSection F V b := by
  dsimp [radialInverse, zeroSection]
  congr 1
  exact OpenPartialHomeomorph.univUnitBall_symm_apply_zero

/-- Expansion undoes compression on the entire total space. -/
@[simp] theorem radialInverse_map (p : TotalSpace F V) :
    radialInverse (radialMap p) = p := by
  rcases p with ⟨b, v⟩
  exact congrArg (fun w : V b => (⟨b, w⟩ : TotalSpace F V))
    ((OpenPartialHomeomorph.univUnitBall (E := V b)).left_inv (mem_univ v))

/-- Compression undoes expansion on the open unit ball bundle. -/
@[simp] theorem radialMap_inverse (p : TotalSpace F V) (hp : ‖p.snd‖ < 1) :
    radialMap (radialInverse p) = p := by
  rcases p with ⟨b, v⟩
  exact congrArg (fun w : V b => (⟨b, w⟩ : TotalSpace F V))
    ((OpenPartialHomeomorph.univUnitBall (E := V b)).right_inv (mem_ball_zero_iff.mpr hp))

end Bundle.TotalSpace

/-- The fibrewise `TauCeti.radialRetraction` of radius `r` is continuous along a continuous map
`φ` into the bundle if the fibre norm is continuous along `φ` wherever the vector is nonzero. -/
theorem Continuous.radialRetraction_totalSpace
    {𝕜 B F X : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    [TopologicalSpace B] [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {V : B → Type*} [∀ b, NormedAddCommGroup (V b)] [∀ b, Module 𝕜 (V b)]
    [∀ b, NormedSpace ℝ (V b)] [∀ b, IsScalarTower ℝ 𝕜 (V b)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle 𝕜 F V]
    {φ : X → TotalSpace F V} (hφ : Continuous φ)
    (hnorm : ∀ x, (φ x).snd ≠ 0 → ContinuousAt (fun y ↦ ‖(φ y).snd‖) x) (r : NNReal) :
    Continuous (fun x ↦ TotalSpace.mk' F (φ x).proj
      (TauCeti.radialRetraction (r : ℝ) (φ x).snd)) := by
  let c (x : X) : 𝕜 := algebraMap ℝ 𝕜 (min 1 ((r : ℝ) / ‖(φ x).snd‖))
  have hc : ∀ x, ‖c x‖ ≤ 1 := by
    intro x
    have hnonneg : 0 ≤ min 1 ((r : ℝ) / ‖(φ x).snd‖) :=
      le_min zero_le_one (div_nonneg r.coe_nonneg (norm_nonneg _))
    simpa only [c, norm_algebraMap', Real.norm_eq_abs, abs_of_nonneg hnonneg] using
      (min_le_left 1 ((r : ℝ) / ‖(φ x).snd‖))
  have hcAt (x : X) (hx : (φ x).snd ≠ 0) : ContinuousAt c x := by
    have hne : ‖(φ x).snd‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    exact (continuous_algebraMap (R := ℝ) (A := 𝕜)).continuousAt.comp
      (continuousAt_const.min (continuousAt_const.div (hnorm x hx) hne))
  simpa only [c, TauCeti.radialRetraction_def, algebraMap_smul 𝕜] using
    hφ.smul_totalSpace_of_norm_le hc hcAt
