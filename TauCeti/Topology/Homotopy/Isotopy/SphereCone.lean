/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Ball.Radial.Cone
public import TauCeti.Analysis.Normed.MulAction
public import TauCeti.Topology.Homotopy.Isotopy.Basic
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Topology.Homotopy.Isotopy.Alexander

/-!
# Radial extension of an ambient isotopy of the unit sphere

Coning each time slice of an ambient isotopy of the unit sphere gives an ambient isotopy of the
whole normed space. Joint continuity follows by coning the map into `C(I, E)` of whole trajectories
and then evaluating in time. The trajectories are bounded in the sup norm since their values
lie on the unit sphere. The same argument applies to the inverse isotopy. Norm preservation
allows the isotopy to restrict to the closed unit ball.

## Main declarations

* `TauCeti.AmbientIsotopy.sphereCone` extends the sphere motion on every nonnegative ray,
  preserves norms, and fixes the origin.
* `TauCeti.AmbientIsotopy.sphereConeClosedBall` restricts that extension to the closed unit ball
  and preserves identity, inversion, and pointwise composition.
* `TauCeti.AmbientIsotopy.exists_closedBallExtension` extends the boundary motion and ends
  at any ball homeomorphism with the prescribed final boundary value. At time `t` it agrees
  with the radial extension at every point of norm at least `t`.

## References

* The PaperLib contributors give the single-map circle extension in `PolygonDisk.lean`.
  The public adaptation in `shuxuezhuyi/lean-low-dimensional-topology` applies Tau Ceti's
  `Homeomorph.alexanderIsotopyClosedBall` to the boundary-fixed case in `AlexanderSeam.lean`.
  The PaperLib sources are distributed under the Apache License 2.0.
  [PaperLib PolygonDisk.lean](https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/Topology/SurfaceMappingClass/PolygonDisk.lean#L395-L484)
  [PaperLib AlexanderSeam.lean](https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/Topology/SurfaceMappingClass/AlexanderSeam.lean#L103-L116)
  [Public adaptation of AlexanderSeam.lean](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/PaperLib/Topology/SurfaceMappingClass/AlexanderSeam.lean#L106-L116)
  [Apache License 2.0](https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/LICENSE)
-/

public section

noncomputable section

open Metric Set unitInterval

namespace TauCeti.AmbientIsotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (Φ : AmbientIsotopy (sphere (0 : E) 1))

/-- The cones of the time slices are jointly continuous in time and space. -/
private theorem continuous_sphereCone_slices :
    Continuous fun p : I × E ↦ (Φ.homeomorph p.1).sphereCone p.2 := by
  let trajectory : C(sphere (0 : E) 1, C(I, E)) :=
    ContinuousMap.curry
      ⟨fun p : sphere (0 : E) 1 × I ↦ (Φ.toContinuousMap p.swap : E), by fun_prop⟩
  have hnorm (u : sphere (0 : E) 1) : ‖trajectory u‖ ≤ 1 :=
    (ContinuousMap.norm_le _ zero_le_one).2 fun t ↦
      (norm_eq_of_mem_sphere (Φ.toContinuousMap (t, u))).le
  have hcone := (continuous_sphereCone trajectory.continuous hnorm).comp
    (continuous_snd : Continuous fun p : I × E ↦ p.2)
  refine (hcone.eval continuous_fst).congr ?_
  rintro ⟨t, x⟩
  obtain rfl | ⟨r, hr, u, rfl⟩ := eq_zero_or_exists_eq_smul_coe_sphere x
  · simp
  · simp [Homeomorph.coe_sphereCone, sphereCone_smul_coe hr.le, trajectory]

/-- Extend an ambient isotopy of the unit sphere radially over the whole normed space. -/
def sphereCone : AmbientIsotopy E :=
  ofContinuousFamily (fun t ↦ (Φ.homeomorph t).sphereCone)
    (continuous_sphereCone_slices Φ)
    (by simpa only [Homeomorph.sphereCone_symm, homeomorph_symm] using
      continuous_sphereCone_slices Φ.symm)
    (by
      have h : Φ.homeomorph 0 = Homeomorph.refl _ := by
        ext u
        simp
      rw [h, Homeomorph.sphereCone_refl])

/-- Each time slice of the radial extension is the cone over the sphere homeomorphism. -/
@[simp]
theorem sphereCone_apply (t : I) (x : E) :
    Φ.sphereCone.toContinuousMap (t, x) = (Φ.homeomorph t).sphereCone x := by
  rw [sphereCone, ofContinuousFamily_apply]

/-- On each nonnegative ray, the radial extension applies the sphere isotopy to the direction. -/
theorem sphereCone_smul (t : I) (u : sphere (0 : E) 1) {r : ℝ} (hr : 0 ≤ r) :
    Φ.sphereCone.toContinuousMap (t, r • (u : E)) = r • (Φ.toContinuousMap (t, u) : E) := by
  simp only [sphereCone_apply, Homeomorph.coe_sphereCone, sphereCone_smul_coe hr,
    Function.comp_apply, homeomorph_apply]

/-- The radial extension preserves the norm at every time. -/
theorem norm_sphereCone_apply (t : I) (x : E) :
    ‖Φ.sphereCone.toContinuousMap (t, x)‖ = ‖x‖ := by
  rw [sphereCone_apply, Homeomorph.norm_sphereCone_apply]

/-- The radial extension fixes the origin at every time. -/
theorem sphereCone_apply_zero (t : I) : Φ.sphereCone.toContinuousMap (t, 0) = 0 := by
  rw [sphereCone_apply, Homeomorph.sphereCone_apply_zero]

/-- On the unit sphere, the radial extension agrees with the given isotopy. -/
theorem sphereCone_apply_coe (t : I) (u : sphere (0 : E) 1) :
    Φ.sphereCone.toContinuousMap (t, (u : E)) = (Φ.toContinuousMap (t, u) : E) := by
  rw [sphereCone_apply, Homeomorph.sphereCone_apply_coe, homeomorph_apply]

/-- Extend an ambient isotopy of the unit sphere radially over the closed unit ball. -/
def sphereConeClosedBall : AmbientIsotopy (closedBall (0 : E) 1) :=
  Φ.sphereCone.restrict _ (by
    intro t x
    simp only [mem_closedBall_zero_iff, norm_sphereCone_apply])

private theorem coe_sphereConeClosedBall_apply_eq_sphereCone (t : I)
    (x : closedBall (0 : E) 1) :
    (Φ.sphereConeClosedBall.toContinuousMap (t, x) : E) =
      Φ.sphereCone.toContinuousMap (t, (x : E)) := by
  rw [sphereConeClosedBall, coe_restrict_apply]

/-- Each time slice, read in the ambient space, is the cone over the sphere homeomorphism. -/
@[simp]
theorem coe_sphereConeClosedBall_apply (t : I) (x : closedBall (0 : E) 1) :
    (Φ.sphereConeClosedBall.toContinuousMap (t, x) : E) = (Φ.homeomorph t).sphereCone x := by
  rw [coe_sphereConeClosedBall_apply_eq_sphereCone, sphereCone_apply]

/-- On each ray the extension applies the sphere isotopy to the direction at the same time. -/
theorem coe_sphereConeClosedBall_smul (t : I) (u : sphere (0 : E) 1) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (Φ.sphereConeClosedBall.toContinuousMap
      (t, ⟨r • (u : E), by
        rwa [mem_closedBall_zero_iff, norm_smul_of_mem_sphere hr0 u]⟩) : E) =
      r • (Φ.toContinuousMap (t, u) : E) := by
  rw [coe_sphereConeClosedBall_apply_eq_sphereCone, Φ.sphereCone_smul t u hr0]

/-- The radial extension on the closed unit ball preserves the norm at every time. -/
theorem norm_sphereConeClosedBall_apply (t : I) (x : closedBall (0 : E) 1) :
    ‖(Φ.sphereConeClosedBall.toContinuousMap (t, x) : E)‖ = ‖(x : E)‖ := by
  rw [coe_sphereConeClosedBall_apply_eq_sphereCone, norm_sphereCone_apply]

/-- The radial extension on the closed unit ball fixes the origin at every time. -/
@[simp]
theorem sphereConeClosedBall_apply_zero (t : I) :
    Φ.sphereConeClosedBall.toContinuousMap (t, ⟨0, mem_closedBall_self zero_le_one⟩) =
      ⟨0, mem_closedBall_self zero_le_one⟩ := by
  apply Subtype.ext
  rw [coe_sphereConeClosedBall_apply_eq_sphereCone, sphereCone_apply_zero]

/-- The radial extension has the prescribed motion on the included sphere. -/
@[simp]
theorem sphereConeClosedBall_apply_inclusion (t : I) (u : sphere (0 : E) 1) :
    Φ.sphereConeClosedBall.toContinuousMap (t, inclusion sphere_subset_closedBall u) =
      inclusion sphere_subset_closedBall (Φ.toContinuousMap (t, u)) := by
  apply Subtype.ext
  simpa only [coe_sphereConeClosedBall_apply_eq_sphereCone, coe_inclusion]
    using Φ.sphereCone_apply_coe t u

/-- Radial extension to the closed unit ball preserves the identity isotopy. -/
@[simp]
theorem sphereConeClosedBall_refl :
    (refl (sphere (0 : E) 1)).sphereConeClosedBall = refl (closedBall (0 : E) 1) := by
  ext ⟨t, x⟩
  simp only [coe_sphereConeClosedBall_apply, homeomorph_refl, Homeomorph.sphereCone_refl,
    Homeomorph.refl_apply, refl_apply, id_eq]

/-- The inverse of the radial extension is the radial extension of the inverse isotopy. -/
@[simp]
theorem sphereConeClosedBall_symm : Φ.sphereConeClosedBall.symm = Φ.symm.sphereConeClosedBall := by
  apply AmbientIsotopy.ext
  rintro ⟨t, x⟩
  rw [← homeomorph_apply, homeomorph_symm, Homeomorph.symm_apply_eq, homeomorph_apply]
  apply Subtype.ext
  simp only [coe_sphereConeClosedBall_apply, homeomorph_symm, ← Homeomorph.sphereCone_symm,
    Homeomorph.apply_symm_apply]

/-- Radial extension to the closed unit ball preserves composition at each time. -/
theorem sphereConeClosedBall_trans (Ψ : AmbientIsotopy (sphere (0 : E) 1)) :
    (Φ.trans Ψ).sphereConeClosedBall = Φ.sphereConeClosedBall.trans Ψ.sphereConeClosedBall := by
  ext ⟨t, x⟩
  simp only [coe_sphereConeClosedBall_apply, homeomorph_trans, Homeomorph.sphereCone_trans,
    Homeomorph.trans_apply, trans_apply]

/-- A ball homeomorphism with the prescribed final boundary value is the endpoint of an extension
of the sphere isotopy. At time `t` the extension agrees with the radial one on `t ≤ ‖x‖`. -/
theorem exists_closedBallExtension (f : closedBall (0 : E) 1 ≃ₜ closedBall (0 : E) 1)
    (hf : ∀ u : sphere (0 : E) 1,
      f (inclusion sphere_subset_closedBall u) =
        inclusion sphere_subset_closedBall (Φ.finalHomeomorph u)) :
    ∃ Ψ : AmbientIsotopy (closedBall (0 : E) 1), Ψ.finalHomeomorph = f ∧
      (∀ (t : I) (u : sphere (0 : E) 1),
        Ψ.toContinuousMap (t, inclusion sphere_subset_closedBall u) =
          inclusion sphere_subset_closedBall (Φ.toContinuousMap (t, u))) ∧
      (∀ (t : I) (x : closedBall (0 : E) 1), (t : ℝ) ≤ ‖(x : E)‖ →
        Ψ.toContinuousMap (t, x) = Φ.sphereConeClosedBall.toContinuousMap (t, x)) := by
  have hball (x : closedBall (0 : E) 1) (hx : ‖(x : E)‖ = 1) :
      f x = Φ.sphereConeClosedBall.finalHomeomorph x := by
    let u : sphere (0 : E) 1 := ⟨x, mem_sphere_zero_iff_norm.2 hx⟩
    have hu : inclusion sphere_subset_closedBall u = x := Subtype.ext rfl
    rw [← hu]
    simpa only [finalHomeomorph_apply, final_apply, sphereConeClosedBall_apply_inclusion] using hf u
  obtain ⟨Ψ, hfinal, hband⟩ :=
    Φ.sphereConeClosedBall.exists_closedBall_finalHomeomorph_eq f hball
  refine ⟨Ψ, hfinal, ?_, hband⟩
  intro t u
  have ht : (t : ℝ) ≤ ‖(inclusion sphere_subset_closedBall u : E)‖ := by
    simpa only [coe_inclusion, norm_eq_of_mem_sphere] using unitInterval.le_one t
  rw [hband t _ ht, sphereConeClosedBall_apply_inclusion]

end TauCeti.AmbientIsotopy
