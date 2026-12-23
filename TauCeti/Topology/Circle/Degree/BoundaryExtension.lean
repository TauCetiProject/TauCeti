/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.TietzeExtension
public import TauCeti.Topology.Circle.Degree.Square

/-!
# Circle-valued maps of degree zero on the boundary of the square

A circle-valued map `Γ` continuous on the whole square `I²` has degree `0` around the boundary
`∂I²` (`TauCeti.squareBoundaryDegree_eq_zero_of_continuous`). This file proves the converse: a map
continuous on `∂I²` with degree `0` around it agrees on `∂I²` with a map continuous on the whole
square. Read on the circle `∂I²`, a map of degree `0` to the circle extends over the disc `I²`,
so it is null-homotopic.

The proof lifts `Γ` through `Circle.exp` along `∂I²`. Lifts along the four edges, chosen to agree
at the corners `(0, 0)`, `(1, 0)` and `(0, 1)`, change in total by `2π` times the degree as one
runs around the boundary (`TauCeti.squareBoundaryDegree_mul_two_pi_eq`), so they also agree at the
last corner `(1, 1)` exactly when the degree is `0`. They then glue to a real function continuous
on `∂I²` (`TauCeti.exists_continuousOn_lift_of_squareBoundaryDegree_eq_zero`). The boundary is
closed in the compact square, so by the Tietze extension theorem this function extends to a real
function continuous on the whole square, whose exponential is the required extension
(`TauCeti.exists_continuous_lift_of_squareBoundaryDegree_eq_zero`). Together with the forward
direction this gives `TauCeti.squareBoundaryDegree_eq_zero_iff`.

In the clutching description of the first Chern class, a boundary frame of a line bundle over the
square extends to a frame over the whole square exactly when its relative clutching number, the
degree of the normalized determinant of its transition, is `0`; this file supplies the extension.

## Main results

* `TauCeti.exists_continuousOn_lift_of_squareBoundaryDegree_eq_zero`: a map of degree `0` on
  `∂I²` has a continuous lift through `Circle.exp` along `∂I²`.
* `TauCeti.exists_continuous_lift_of_squareBoundaryDegree_eq_zero`: the lift extends to a
  continuous real function on the whole square.
* `TauCeti.squareBoundaryDegree_eq_zero_iff`: a map continuous on `∂I²` has degree `0` exactly
  when it agrees on `∂I²` with a map continuous on the whole square.

## References

* A. Hatcher, *Algebraic Topology*, Section 1.1 (lifting through `ℝ → S¹`, and the extension of
  a map `S¹ → S¹` over the disc when it is null-homotopic).
-/

public section

noncomputable section

open Set
open scoped unitInterval

namespace TauCeti

variable {Γ : (Fin 2 → I) → Circle}

/-- **Lifts along the boundary of the square.** If `Γ` is continuous on the boundary `∂I²` of the
square and has degree `0` around it, then it has a lift through `Circle.exp` continuous on `∂I²`:
a real function `θ`, continuous on `∂I²`, with `Circle.exp (θ y) = Γ y` for every `y ∈ ∂I²`. -/
theorem exists_continuousOn_lift_of_squareBoundaryDegree_eq_zero
    (h : ContinuousOn Γ (Cube.boundary (Fin 2))) (h₀ : squareBoundaryDegree Γ = 0) :
    ∃ θ : (Fin 2 → I) → ℝ, ContinuousOn θ (Cube.boundary (Fin 2)) ∧
      ∀ y ∈ Cube.boundary (Fin 2), Circle.exp (θ y) = Γ y := by
  -- A path in the circle lifts through `Circle.exp` from any lift of its initial point.
  have lift (g : I → Circle) (hg : Continuous g) (a : ℝ) (ha : Circle.exp a = g 0) :
      ∃ θ : C(I, ℝ), (∀ t, Circle.exp (θ t) = g t) ∧ θ 0 = a :=
    let ⟨θ, hθ, hθ₀⟩ := Circle.isCoveringMap_exp.exists_path_lifts ⟨g, hg⟩ a ha.symm
    ⟨θ, congrFun hθ, hθ₀⟩
  -- Lifts along the four edges, agreeing at the corners `(0, 0)`, `(1, 0)` and `(0, 1)`.
  obtain ⟨a, ha⟩ := Circle.exp_surjective (Γ ![0, 0])
  obtain ⟨θB, hθB, hθB₀⟩ := lift (fun s ↦ Γ ![s, 0])
    (h.comp_continuous (by fun_prop) fun _ ↦ ⟨1, Or.inl rfl⟩) a ha
  obtain ⟨θL, hθL, hθL₀⟩ := lift (fun t ↦ Γ ![0, t])
    (h.comp_continuous (by fun_prop) fun _ ↦ ⟨0, Or.inl rfl⟩) a ha
  obtain ⟨θR, hθR, hθR₀⟩ := lift (fun t ↦ Γ ![1, t])
    (h.comp_continuous (by fun_prop) fun _ ↦ ⟨0, Or.inr rfl⟩) (θB 1) (hθB 1)
  obtain ⟨θT, hθT, hθT₀⟩ := lift (fun s ↦ Γ ![s, 1])
    (h.comp_continuous (by fun_prop) fun _ ↦ ⟨1, Or.inr rfl⟩) (θL 1) (hθL 1)
  -- Since the degree is `0`, the lifts along the right and top edges also agree at `(1, 1)`.
  have hRT : θR 1 = θT 1 := by
    have hdeg := squareBoundaryDegree_mul_two_pi_eq h θB.continuous θR.continuous θT.continuous
      θL.continuous hθB hθR hθT hθL
    rw [h₀, Int.cast_zero, zero_mul] at hdeg
    linarith
  obtain ⟨θ, hθc, hθB', hθL', hθR', hθT'⟩ := exists_continuousOn_boundary_of_edges θB.continuous
    θL.continuous θR.continuous θT.continuous (hθB₀.trans hθL₀.symm) hθR₀.symm hθT₀.symm hRT
  refine ⟨θ, hθc, ?_⟩
  -- On each edge, `θ` is the lift along that edge.
  rintro y ⟨i, hi⟩
  have hy (s t : I) (h₀ : y 0 = s) (h₁ : y 1 = t) : y = ![s, t] := by
    funext j
    fin_cases j <;> simpa
  fin_cases i <;> rcases hi with hi | hi <;> simp only [Fin.zero_eta, Fin.mk_one] at hi
  · rw [hy 0 (y 1) hi rfl, hθL', hθL]
  · rw [hy 1 (y 1) hi rfl, hθR', hθR]
  · rw [hy (y 0) 0 rfl hi, hθB', hθB]
  · rw [hy (y 0) 1 rfl hi, hθT', hθT]

/-- **Lifts over the square.** If `Γ` is continuous on the boundary `∂I²` of the square and has
degree `0` around it, then it agrees on `∂I²` with the exponential of a real function continuous
on the whole square: there is `θ : C(I², ℝ)` with `Circle.exp (θ y) = Γ y` for every `y ∈ ∂I²`. -/
theorem exists_continuous_lift_of_squareBoundaryDegree_eq_zero
    (h : ContinuousOn Γ (Cube.boundary (Fin 2))) (h₀ : squareBoundaryDegree Γ = 0) :
    ∃ θ : C(Fin 2 → I, ℝ), ∀ y ∈ Cube.boundary (Fin 2), Circle.exp (θ y) = Γ y := by
  obtain ⟨θ, hθc, hθ⟩ := exists_continuousOn_lift_of_squareBoundaryDegree_eq_zero h h₀
  -- Extend the lift from the closed set `∂I²` by the Tietze extension theorem.
  obtain ⟨θ', hθ'⟩ := ContinuousMap.exists_restrict_eq Cube.isClosed_boundary
    ⟨_, hθc.domRestrict⟩
  refine ⟨θ', fun y hy ↦ ?_⟩
  have h' := DFunLike.congr_fun hθ' ⟨y, hy⟩
  simp only [ContinuousMap.restrict_apply, ContinuousMap.coe_mk, domRestrict_apply] at h'
  rw [h', hθ y hy]

/-- **Maps of degree zero extend over the square.** A circle-valued map `Γ` continuous on the
boundary `∂I²` of the square has degree `0` around it exactly when it agrees on `∂I²` with a map
continuous on the whole square. -/
theorem squareBoundaryDegree_eq_zero_iff (h : ContinuousOn Γ (Cube.boundary (Fin 2))) :
    squareBoundaryDegree Γ = 0 ↔
      ∃ Γ' : (Fin 2 → I) → Circle, Continuous Γ' ∧ EqOn Γ' Γ (Cube.boundary (Fin 2)) := by
  refine ⟨fun h₀ ↦ ?_, fun ⟨Γ', hΓ'c, hΓ'⟩ ↦ ?_⟩
  · obtain ⟨θ, hθ⟩ := exists_continuous_lift_of_squareBoundaryDegree_eq_zero h h₀
    exact ⟨fun y ↦ Circle.exp (θ y), by fun_prop, hθ⟩
  · rw [← squareBoundaryDegree_congr hΓ']
    exact squareBoundaryDegree_eq_zero_of_continuous hΓ'c

end TauCeti
