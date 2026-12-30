/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Tactic.Linarith

/-!
# Recognizing radial dilations by squared distances

At a cone vertex, polarizing squared distance gives the product of the two radii
times the cosine of the angle. Scaling just one argument of this pairing singles out
the radial dilation among similarities fixing the vertex. The action laws and the
distance formula below require no choice of a cross-section.
-/

public section

namespace TauCeti

variable {X : Type*}

/-- The polarization of squared distances based at `o`. -/
noncomputable def coneInner [Dist X] (o x y : X) : ℝ :=
  (dist x o ^ 2 + dist y o ^ 2 - dist x y ^ 2) / 2

/-- The defining formula of the cone pairing. -/
theorem coneInner_def [Dist X] (o x y : X) :
    coneInner o x y = (dist x o ^ 2 + dist y o ^ 2 - dist x y ^ 2) / 2 :=
  (rfl)

section PseudoMetricSpace

variable [PseudoMetricSpace X]

/-- The cone pairing is symmetric. -/
theorem coneInner_comm (o x y : X) : coneInner o x y = coneInner o y x := by
  rw [coneInner_def, coneInner_def, dist_comm x y, add_comm]

/-- Pairing a point with itself gives its squared radius. -/
@[simp]
theorem coneInner_self (o x : X) : coneInner o x x = dist x o ^ 2 := by
  rw [coneInner_def, dist_self]
  ring

/-- The vertex pairs to zero with every point. -/
@[simp, grind =]
theorem coneInner_self_left (o x : X) : coneInner o o x = 0 := by
  simp [coneInner_def, dist_comm o x]

/-- Every point pairs to zero with the vertex. -/
@[simp, grind =]
theorem coneInner_self_right (o x : X) : coneInner o x o = 0 := by
  rw [coneInner_comm, coneInner_self_left]

end PseudoMetricSpace

/-- A radial dilation of factor `a` at `o` scales the first slot of the cone pairing.
The algebraic condition makes sense even for signed factors. -/
def IsConeDilation [Dist X] (o : X) (a : ℝ) (f : X → X) : Prop :=
  ∀ x y, coneInner o (f x) y = a * coneInner o x y

/-- A map is a radial dilation exactly when it scales the first slot of every cone pairing. -/
theorem isConeDilation_iff [Dist X] {o : X} {a : ℝ} {f : X → X} :
    IsConeDilation o a f ↔ ∀ x y, coneInner o (f x) y = a * coneInner o x y :=
  (Iff.rfl)

namespace IsConeDilation

variable {a b : ℝ} {o : X} {f g : X → X}

/-- The identity realizes factor one. -/
theorem id [Dist X] (o : X) : IsConeDilation o 1 _root_.id := by
  intro x y
  exact (one_mul _).symm

/-- Composition multiplies the factors. -/
theorem comp [Dist X] (hf : IsConeDilation o a f) (hg : IsConeDilation o b g) :
    IsConeDilation o (a * b) (f ∘ g) := by
  intro x y
  rw [Function.comp_apply, hf, hg, mul_assoc]

section PseudoMetricSpace

variable [PseudoMetricSpace X]

/-- Collapsing to the vertex realizes factor zero. -/
theorem const (o : X) : IsConeDilation o 0 (fun _ => o) := by
  intro x y
  rw [coneInner_self_left, zero_mul]

/-- Polarization scales in both arguments, even for different dilations. -/
theorem coneInner_map_map (hf : IsConeDilation o a f) (hg : IsConeDilation o b g) (x y : X) :
    coneInner o (f x) (g y) = a * b * coneInner o x y := by
  rw [hf, coneInner_comm o x, hg, coneInner_comm o y, mul_assoc]

/-- The square of the radius scales by the square of the factor. -/
theorem dist_sq_vertex (hf : IsConeDilation o a f) (x : X) :
    dist (f x) o ^ 2 = a ^ 2 * dist x o ^ 2 := by
  rw [← coneInner_self, hf.coneInner_map_map hf, coneInner_self, sq a]

/-- The cone distance formula for points dilated by independent factors. -/
theorem dist_sq (hf : IsConeDilation o a f) (hg : IsConeDilation o b g) (x y : X) :
    dist (f x) (g y) ^ 2 =
      a ^ 2 * dist x o ^ 2 + b ^ 2 * dist y o ^ 2 - 2 * (a * b * coneInner o x y) := by
  rw [← hf.coneInner_map_map hg, ← hf.dist_sq_vertex, ← hg.dist_sq_vertex, coneInner_def]
  ring

end PseudoMetricSpace

/-- At a fixed vertex and factor there is at most one radial dilation. -/
theorem unique [MetricSpace X] (hf : IsConeDilation o a f) (hg : IsConeDilation o a g) :
    f = g := by
  funext x
  apply dist_eq_zero.mp
  have h := hf.dist_sq hg x x
  rw [coneInner_self] at h
  nlinarith

end IsConeDilation

end TauCeti
