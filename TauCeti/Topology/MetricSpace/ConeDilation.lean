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

/-- A radial dilation of factor `a` at `o` scales the first slot of the cone pairing.
The algebraic condition makes sense even for signed factors. -/
def IsConeDilation [Dist X] (o : X) (a : ℝ) (f : X → X) : Prop :=
  ∀ x y, coneInner o (f x) y = a * coneInner o x y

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
  simp [coneInner, dist_comm o y]

/-- Polarization scales in both arguments, even for different dilations. -/
theorem map_map (hf : IsConeDilation o a f) (hg : IsConeDilation o b g) (x y : X) :
    coneInner o (f x) (g y) = a * b * coneInner o x y := by
  have comm (u v : X) : coneInner o u v = coneInner o v u := by
    rw [coneInner, coneInner, dist_comm u v, add_comm]
  rw [hf, comm x, hg, comm y, mul_assoc]

/-- The square of the radius scales by the square of the factor. -/
theorem dist_sq_vertex (hf : IsConeDilation o a f) (x : X) :
    dist (f x) o ^ 2 = a ^ 2 * dist x o ^ 2 := by
  have self (u : X) : coneInner o u u = dist u o ^ 2 := by
    rw [coneInner, dist_self]
    ring
  rw [← self, hf.map_map hf, self, sq a]

/-- The cone distance formula for points dilated by independent factors. -/
theorem dist_sq (hf : IsConeDilation o a f) (hg : IsConeDilation o b g) (x y : X) :
    dist (f x) (g y) ^ 2 =
      a ^ 2 * dist x o ^ 2 + b ^ 2 * dist y o ^ 2 - 2 * (a * b * coneInner o x y) := by
  rw [← hf.map_map hg, ← hf.dist_sq_vertex, ← hg.dist_sq_vertex, coneInner]
  ring

end PseudoMetricSpace

/-- At a fixed vertex and factor there is at most one radial dilation. -/
theorem unique [MetricSpace X] (hf : IsConeDilation o a f) (hg : IsConeDilation o a g) :
    f = g := by
  funext x
  apply dist_eq_zero.mp
  have h := hf.dist_sq hg x x
  rw [coneInner, dist_self] at h
  nlinarith

end IsConeDilation

end TauCeti
