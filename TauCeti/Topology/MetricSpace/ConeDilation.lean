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

open scoped NNReal

/-- A dilation with nonnegative factor multiplies the radius by that factor. -/
theorem dist_vertex [PseudoMetricSpace X] {r : ℝ≥0} (hf : IsConeDilation o r f) (x : X) :
    dist (f x) o = r * dist x o := by
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg r.coe_nonneg dist_nonneg)).mp
  rw [hf.dist_sq_vertex, mul_pow]

/-- Dilations whose factors multiply to one undo one another. -/
theorem leftInverse [MetricSpace X] (hf : IsConeDilation o a f) (hg : IsConeDilation o b g)
    (hab : a * b = 1) : Function.LeftInverse f g := by
  have h := hf.comp hg
  rw [hab] at h
  exact fun x => congrFun (h.unique (id o)) x

/-- Polar coordinates for the recognition of metric cones. The inverse recovers the
radius from the distance to the vertex and normalizes by its reciprocal. -/
theorem bijOn_sphere [MetricSpace X] {δ : ℝ≥0 → X → X}
    (hδ : ∀ r : ℝ≥0, 0 < r → IsConeDilation o r (δ r)) :
    Set.BijOn (fun p : ℝ≥0 × X => δ p.1 p.2)
      (Set.Ioi 0 ×ˢ Metric.sphere o 1) {o}ᶜ := by
  have cancel (r : ℝ≥0) (hr : 0 < r) :
      Function.LeftInverse (δ r⁻¹) (δ r) :=
    (hδ _ (inv_pos.mpr hr)).leftInverse (hδ _ hr) (by exact_mod_cast inv_mul_cancel₀ hr.ne')
  have radius (r : ℝ≥0) (hr : 0 < r) {u : X} (hu : u ∈ Metric.sphere o 1) :
      dist (δ r u) o = r := by
    rw [(hδ r hr).dist_vertex, Metric.mem_sphere.mp hu, mul_one]
  constructor
  · rintro ⟨r, u⟩ ⟨hr, hu⟩
    apply Set.mem_compl_singleton_iff.mpr
    rw [← dist_pos, radius r hr hu]
    exact NNReal.coe_pos.mpr (Set.mem_Ioi.mp hr)
  constructor
  · rintro ⟨r, u⟩ ⟨hr, hu⟩ ⟨s, v⟩ ⟨hs, hv⟩ (h : δ r u = δ s v)
    have hrs : r = s := NNReal.eq (by rw [← radius r hr hu, h, radius s hs hv])
    subst s
    exact Prod.ext rfl ((cancel r hr).injective h)
  · intro x hx
    have hr : 0 < nnDist x o := by
      rw [← NNReal.coe_pos, coe_nnDist, dist_pos]
      exact Set.mem_compl_singleton_iff.mp hx
    refine ⟨(nnDist x o, δ (nnDist x o)⁻¹ x), ⟨hr, ?_⟩, ?_⟩
    · rw [Metric.mem_sphere, (hδ _ (inv_pos.mpr hr)).dist_vertex, dist_nnDist]
      exact_mod_cast inv_mul_cancel₀ hr.ne'
    · exact (hδ _ hr).leftInverse (hδ _ (inv_pos.mpr hr))
        (by exact_mod_cast mul_inv_cancel₀ hr.ne') x

end IsConeDilation

end TauCeti
