/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.Coordinate.Homology
public import TauCeti.Geometry.Manifold.Algebra.SmoothFunctions
public import TauCeti.Analysis.Calculus.Hadamard.Basic
public import Mathlib.LinearAlgebra.StdBasis

/-!
# Smooth division in the Koszul complex of linear coordinates

Let `L` be a continuous linear functional and `v` a direction with `L v = 1`.
Restriction to the hyperplane uses the projection `x ↦ x - L x • v`. The
Hadamard factor on the segment from the projection to the point gives a
smooth divided difference, including on the hyperplane itself.
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti.koszulComplex.Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (L : E →L[ℝ] ℝ) (v : E)

local notation "A" => C^∞⟮𝓘(ℝ, E), E; ℝ⟯

/-- A continuous linear functional as an element of the smooth coefficient ring. -/
def coordinate : A :=
  ⟨L, L.contDiff.contMDiff⟩

@[simp] theorem coordinate_apply (x : E) : coordinate L x = L x :=
  (rfl)

/-- Subtract the selected coordinate in the given direction. -/
def retract : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, E), E⟯ :=
  ⟨fun x ↦ x - L x • v, (contDiff_id.sub (L.contDiff.smul contDiff_const)).contMDiff⟩

theorem retract_apply (x : E) : retract L v x = x - L x • v :=
  (rfl)

/-- Restrict a coefficient to the hyperplane and pull back by the projection. -/
def restrict : A →ₐ[ℝ] A :=
  ContMDiffMap.compRightAlgHom ℝ ℝ (retract L v)

theorem restrict_apply (f : A) (x : E) : restrict L v f x = f (x - L x • v) := by
  rw [restrict, ContMDiffMap.compRightAlgHom_apply]
  rfl

/-- The averaged directional derivative along a single coordinate segment. -/
def difference (f : A) : A := by
  refine ⟨fun x ↦ hadamardFactor f (retract L v x) x v, ?_⟩
  have h : ContDiff ℝ ∞ (fun x ↦ (retract L v x, x)) :=
    (retract L v).contMDiff.contDiff.prodMk contDiff_id
  exact (((f.contMDiff.contDiff.contDiff_hadamardFactor_uncurry f).comp h).clm_apply
    (show ContDiff ℝ ∞ (fun _ : E ↦ v) from contDiff_const)).contMDiff

theorem difference_apply (f : A) (x : E) :
    difference L v f x = hadamardFactor f (retract L v x) x v :=
  (rfl)

theorem difference_apply_of_zero (f : A) {x : E} (hx : L x = 0) :
    difference L v f x = fderiv ℝ f x v := by
  simp [difference_apply, retract_apply, hx]

/-- Hadamard division is an identity of smooth functions on the whole space. -/
theorem sub_restrict (f : A) :
    f - restrict L v f = coordinate L * difference L v f := by
  ext x
  change f x - restrict L v f x = L x * difference L v f x
  rw [restrict_apply, ← retract_apply, difference_apply, ContDiff.sub_eq_hadamardFactor_apply f
    (f.contMDiff.contDiff.of_le (by simp)), retract_apply, sub_sub_cancel, map_smul, smul_eq_mul]

/-- Although the smooth function ring has zero divisors, a coordinate is regular.
Use continuity along each transverse line at the unique point where division fails. -/
theorem coordinate_regular (hv : L v = 1) : IsRegular (coordinate L) := by
  rw [Commute.isRegular_iff (fun b ↦ mul_comm _ b)]
  intro f g h
  ext x
  let c := fun t : ℝ ↦ x + t • v
  have hc : Continuous c := continuous_const.add (continuous_id.smul continuous_const)
  have he : f ∘ c = g ∘ c := by
    apply Continuous.ext_on (dense_compl_singleton (-L x))
      (f.contMDiff.continuous.comp hc) (g.contMDiff.continuous.comp hc)
    intro t ht
    have hn : L (c t) ≠ 0 := by
      simp only [c, map_add, map_smul, hv, smul_eq_mul, mul_one]
      exact fun he ↦ ht (eq_neg_of_add_eq_zero_right he)
    exact mul_left_cancel₀ hn (congrArg (fun w : A ↦ w (c t)) h)
  simpa [c] using congrFun he 0

end TauCeti.koszulComplex.Smooth
