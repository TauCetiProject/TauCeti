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
closed unit ball. Joint continuity follows by coning the map into `C(I, E)` of whole trajectories
and then evaluating in time. The trajectories are bounded in the sup norm since their values
lie on the unit sphere. The same argument applies to the inverse isotopy.

## Main declarations

* `TauCeti.AmbientIsotopy.sphereConeClosedBall` extends the motion radially. It fixes the origin,
  preserves norms, and has the prescribed boundary value at every time.
* `TauCeti.AmbientIsotopy.exists_closedBallExtension` gives an extension ending at any compatible
  ball homeomorphism. At time `t`, it agrees with the radial extension at every point of norm at
  least `t`.

## References

* The PaperLib contributors give the single-map circle extension in
  [PolygonDisk.lean](https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/Topology/SurfaceMappingClass/PolygonDisk.lean#L395-L484).
  The public adaptation of their
  [AlexanderSeam.lean](https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/Topology/SurfaceMappingClass/AlexanderSeam.lean#L103-L116)
  applies Tau Ceti’s `Homeomorph.alexanderIsotopyClosedBall` to the boundary-fixed case. The
  PaperLib sources are distributed under the [Apache License 2.0](https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/LICENSE).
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

/-- Extend an ambient isotopy of the unit sphere radially over the closed unit ball. -/
def sphereConeClosedBall : AmbientIsotopy (closedBall (0 : E) 1) :=
  let F := ofContinuousFamily (fun t ↦ (Φ.homeomorph t).sphereCone)
    (continuous_sphereCone_slices Φ)
    (by simpa only [Homeomorph.sphereCone_symm, homeomorph_symm] using
      continuous_sphereCone_slices Φ.symm)
    (by
      have h : Φ.homeomorph 0 = Homeomorph.refl _ := by
        ext u
        simp
      rw [h, Homeomorph.sphereCone_refl])
  F.restrict _ (by
    intro t x
    simp only [F, ofContinuousFamily_apply, mem_closedBall_zero_iff,
      Homeomorph.norm_sphereCone_apply])

/-- Each time slice, read in the ambient space, is the cone over the sphere homeomorphism. -/
theorem coe_sphereConeClosedBall_apply (t : I) (x : closedBall (0 : E) 1) :
    (Φ.sphereConeClosedBall.toContinuousMap (t, x) : E) = (Φ.homeomorph t).sphereCone x := by
  rw [sphereConeClosedBall, coe_restrict_apply, ofContinuousFamily_apply]

/-- On each ray the extension applies the sphere isotopy to the direction at the same time. -/
theorem coe_sphereConeClosedBall_smul (t : I) (u : sphere (0 : E) 1) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (Φ.sphereConeClosedBall.toContinuousMap
      (t, ⟨r • (u : E), by
        rwa [mem_closedBall_zero_iff, norm_smul_of_mem_sphere hr0 u]⟩) : E) =
      r • (Φ.toContinuousMap (t, u) : E) := by
  simp only [coe_sphereConeClosedBall_apply, Homeomorph.coe_sphereCone,
    sphereCone_smul_coe hr0, Function.comp_apply, homeomorph_apply]

/-- The radial extension preserves the norm at every time. -/
@[simp]
theorem norm_sphereConeClosedBall_apply (t : I) (x : closedBall (0 : E) 1) :
    ‖(Φ.sphereConeClosedBall.toContinuousMap (t, x) : E)‖ = ‖(x : E)‖ := by
  rw [coe_sphereConeClosedBall_apply, Homeomorph.norm_sphereCone_apply]

/-- The radial extension fixes the origin at every time. -/
@[simp]
theorem sphereConeClosedBall_apply_zero (t : I) :
    Φ.sphereConeClosedBall.toContinuousMap (t, ⟨0, mem_closedBall_self zero_le_one⟩) =
      ⟨0, mem_closedBall_self zero_le_one⟩ := by
  apply Subtype.ext
  rw [coe_sphereConeClosedBall_apply, Homeomorph.sphereCone_apply_zero]

/-- The radial extension has the prescribed motion on the included sphere. -/
@[simp]
theorem sphereConeClosedBall_apply_inclusion (t : I) (u : sphere (0 : E) 1) :
    Φ.sphereConeClosedBall.toContinuousMap (t, inclusion sphere_subset_closedBall u) =
      inclusion sphere_subset_closedBall (Φ.toContinuousMap (t, u)) := by
  apply Subtype.ext
  simp only [coe_sphereConeClosedBall_apply, Homeomorph.sphereCone_apply_coe, homeomorph_apply]

/-- A ball homeomorphism with the prescribed final boundary value is the endpoint of an extension
of the sphere isotopy. At time `t` the extension agrees with the radial one on `t ≤ ‖x‖`. -/
theorem exists_closedBallExtension (f : closedBall (0 : E) 1 ≃ₜ closedBall (0 : E) 1)
    (hf : ∀ x : closedBall (0 : E) 1,
      ‖(x : E)‖ = 1 → f x = Φ.sphereConeClosedBall.finalHomeomorph x) :
    ∃ Ψ : AmbientIsotopy (closedBall (0 : E) 1), Ψ.finalHomeomorph = f ∧
      ∀ (t : I) (x : closedBall (0 : E) 1), (t : ℝ) ≤ ‖(x : E)‖ →
        Ψ.toContinuousMap (t, x) = Φ.sphereConeClosedBall.toContinuousMap (t, x) := by
  let C := Φ.sphereConeClosedBall
  let g := f.trans C.finalHomeomorph.symm
  have hg (x : closedBall (0 : E) 1) (hx : ‖(x : E)‖ = 1) : g x = x := by
    change C.finalHomeomorph.symm (f x) = x
    rw [hf x hx, Homeomorph.symm_apply_apply]
  let A := g.alexanderIsotopyClosedBall hg
  have hA : A.finalHomeomorph = g := Homeomorph.ext fun x ↦
    (A.finalHomeomorph_apply x).trans (g.alexanderIsotopyClosedBall_final hg x)
  refine ⟨A.trans C, ?_, fun t x hx ↦ ?_⟩
  · rw [finalHomeomorph_trans, hA]
    ext x
    simp [g]
  · have h : A.toContinuousMap (t, x) = x :=
      g.alexanderIsotopyClosedBall_apply_of_le_norm hg t x hx
    rw [trans_apply, h]

end TauCeti.AmbientIsotopy
