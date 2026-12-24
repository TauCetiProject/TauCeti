/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.GeneralLinearGroup.Connected
public import TauCeti.Topology.VectorBundle.Complex.RelativeClutching
import TauCeti.Topology.VectorBundle.FiberCast

/-!
# The clutching number of a complex vector bundle over a torus

Let `E` be a complex vector bundle over a space `X`, with finite-dimensional model fibre `F`. A map
of the torus to `X` is read, as for the area condition `TauCeti.VanishesOnTori`, as a map
`u : I² → X` of the square that agrees on opposite edges, `u (1, t) = u (0, t)` and
`u (s, 1) = u (s, 0)`. This file defines the first Chern number `c₁(u^* E)[T²]` of the pulled-back
bundle by clutching (`TauCeti.torusClutchingNumber`), the torus counterpart of the clutching
number `TauCeti.clutchingNumber` of a sphere.

The pulled-back bundle over the torus is trivial over the square, which is the torus cut open along
two circles, and over the union `S¹ ∨ S¹` of these circles. A **torus frame** along `u`
(`TauCeti.IsTorusFrame`) is a frame of `E` along `u` continuous on the boundary `∂I²` that takes the
same values on opposite edges, so that it is a frame over `S¹ ∨ S¹`. The clutching number of the
torus is the relative clutching number of the square relative to a torus frame,
`TauCeti.relativeClutchingNumber u τ`: the winding number around `∂I²` of the determinant of the
transition from a frame over the square to `τ`. It is the clutching description of `c₁` on a closed
surface: a frame over a disc and a frame over the complement of the disc, compared along the
boundary circle.

* **Independence of the torus frame.** Two torus frames `τ` and `τ'` give the same relative
  clutching number (`TauCeti.IsTorusFrame.relativeClutchingNumber_eq`): the transition from `τ` to
  `τ'` also agrees on opposite edges, and a circle-valued map on `∂I²` agreeing on opposite edges
  has degree `0` (`TauCeti.squareBoundaryDegree_eq_zero_of_periodic`), since the boundary of the
  square runs along each circle of the torus once in each direction.
* **Existence of torus frames.** Every map of the torus has a torus frame
  (`TauCeti.exists_isTorusFrame`), and so does every homotopy through maps of the torus, as a family
  continuous in the time of the homotopy (`TauCeti.exists_isTorusFrame_homotopy`). Starting from a
  frame `Φ` over the whole square, the frame `Φ (1, t)` differs from `Φ (0, t)` by an automorphism
  `A t` of `F`, and `Φ (s, 1)` from `Φ (s, 0)` by `B s`. Composing `Φ` on the left and bottom edges
  with paths of automorphisms from `1` to `B 0` and to `A 0`, which exist because the group of
  automorphisms of `F` is path connected
  (`ContinuousLinearEquiv.exists_continuous_path_refl_family`), and on the right and top edges with
  the same paths followed by `A t` and `B s`, gives a torus frame. At the corner `(1, 1)` the two
  prescriptions agree because `A` and `B` both compare frames at the four corners.
* **Frames with monodromy.** If a frame `Ψ` over the whole square takes the same values on the
  top and bottom edges and `Ψ (1, t) = Ψ (0, t) ∘ k t` across the vertical edges, then the torus
  clutching number is minus the winding of `det k`
  (`TauCeti.torusClutchingNumber_mul_two_pi_eq_of_frame`): twisting `Ψ` along the boundary by
  automorphisms equal to `(k t)⁻¹` on the right edge (`TauCeti.exists_twisted_boundary`) gives a
  torus frame. This computes the first Chern number of the torus glued from two cylinders with
  frames that agree on their common boundary loops.
* **Homotopy invariance.** Homotopic maps of the torus, through maps of the torus, have the same
  clutching number (`TauCeti.torusClutchingNumber_eq_of_homotopy`).
* **Transposition.** Exchanging the two coordinates of the torus, `(s, t) ↦ u (t, s)`, reverses its
  orientation and negates the clutching number (`TauCeti.torusClutchingNumber_comp_squareSwap`):
  read through the transposition, a torus frame is again a torus frame, and the degree around the
  boundary of the square changes sign (`TauCeti.squareBoundaryDegree_comp_squareSwap`).
* **Reflection.** Reflecting the first coordinate of the torus, `(s, t) ↦ u (1 - s, t)`, also
  reverses its orientation and negates the clutching number
  (`TauCeti.torusClutchingNumber_comp_squareReflect`).
* **Additivity.** If `w₁` and `w₂` are maps of the torus with the same bottom edge, the map `w`
  running through `w₁` and then `w₂` in the second coordinate has clutching number the sum of
  theirs (`TauCeti.torusClutchingNumber_eq_add`). Frames over the two squares that agree with a
  common frame on their bottom and top edges (`TauCeti.exists_frame_bottom_eq_top_eq`) glue to a
  frame over the square of `w`, and the winding of the determinant across its vertical edges is
  the sum of the windings across the two halves.
* **Spheres.** A sphere `p`, a map of the square sending its boundary to a point, is a map of the
  torus, and its torus clutching number is its clutching number
  (`TauCeti.torusClutchingNumber_eq_clutchingNumber`). This is the value of `c₁` on the torus
  mapped to the sphere by collapsing `S¹ ∨ S¹`, a map of degree one.
* **Bundle maps.** Semilinear bundle maps carry torus frames to torus frames
  (`TauCeti.IsTorusFrame.map`). Complex-linear bundle maps preserve torus clutching numbers
  (`TauCeti.torusClutchingNumber_map_of_continuousLinearEquiv`) and conjugate-linear ones reverse
  them (`TauCeti.torusClutchingNumber_map_of_conjugateLinear`), on every map `u` of the square which
  agrees on opposite edges whenever its composite with the map of base spaces does. For isomorphisms
  of bundles over the same base this is every map of the square
  (`TauCeti.torusClutchingNumber_eq_of_continuousLinearEquiv`,
  `TauCeti.torusClutchingNumber_eq_neg_of_conjugateLinear`). In particular a complex vector
  bundle with a real structure, a conjugate-linear automorphism of the bundle covering the identity,
  has torus clutching number `0`
  (`TauCeti.torusClutchingNumber_eq_zero_of_conjugateLinear`).

For a symplectic manifold, the vanishing of the first Chern number on all maps of the torus is the
Chern half of symplectic atoroidality, under which Hamiltonian Floer theory is graded on all free
homotopy classes of loops.

## Main definitions

* `TauCeti.IsTorusFrame u τ`: `τ` is a frame of `E` along `u`, continuous on `∂I²` and agreeing on
  opposite edges.
* `TauCeti.torusClutchingNumber F E u`: the first Chern number of `E` on the torus `u`.

## Main results

* `TauCeti.IsTorusFrame.apply_right_eq_left`, `TauCeti.IsTorusFrame.apply_top_eq_bottom`: a map
  of the square with a torus frame agrees on opposite edges.
* `TauCeti.IsTorusFrame.relativeClutchingNumber_eq`: independence of the torus frame.
* `TauCeti.exists_isTorusFrame_homotopy`, `TauCeti.exists_isTorusFrame`: torus frames exist along
  homotopies of maps of the torus and along maps of the torus.
* `TauCeti.IsTorusFrame.torusClutchingNumber_eq`: the torus clutching number is the relative
  clutching number relative to any torus frame.
* `TauCeti.torusClutchingNumber_eq_zero_of_not_periodic`: the value `0` off maps of the torus.
* `TauCeti.torusClutchingNumber_mul_two_pi_eq_of_frame`: the torus clutching number from a frame
  over the square that differs across the vertical edges by a loop `k` of automorphisms, minus the
  winding of `det k`.
* `TauCeti.torusClutchingNumber_eq_zero_of_frame`: the value `0` from a frame over the square that
  takes the same values on opposite edges.
* `TauCeti.torusClutchingNumber_eq_of_homotopy`: homotopy invariance.
* `TauCeti.IsTorusFrame.comp_squareSwap`, `TauCeti.torusClutchingNumber_comp_squareSwap`: torus
  frames and clutching numbers under the transposition of the torus.
* `TauCeti.exists_frame_bottom_eq_top_eq`: frames over the square with a prescribed bottom and
  top edge.
* `TauCeti.torusClutchingNumber_eq_add`: additivity under concatenation.
* `TauCeti.torusClutchingNumber_eq_clutchingNumber`: comparison with spheres.
* `TauCeti.IsTorusFrame.map`: bundle maps carry torus frames to torus frames.
* `TauCeti.torusClutchingNumber_map_of_continuousLinearEquiv`,
  `TauCeti.torusClutchingNumber_map_of_conjugateLinear`,
  `TauCeti.torusClutchingNumber_eq_of_continuousLinearEquiv`,
  `TauCeti.torusClutchingNumber_eq_neg_of_conjugateLinear`,
  `TauCeti.torusClutchingNumber_eq_zero_of_conjugateLinear`: bundle maps and real structures.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS (2012),
  Appendix C.1 (the first Chern number of a bundle over a closed surface by clutching).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §3.2 (symplectic atoroidality,
  `f^*[ω] = f^*(2c₁) = 0` on tori) and §4.2 (the cotangent bundle).
-/

public section

noncomputable section

open Bundle Set
open scoped unitInterval Topology.Homotopy

namespace TauCeti

variable {X : Type*} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {E : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)]

variable [TopologicalSpace X] [FiniteDimensional ℂ F]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℂ F E]
  [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℂ (E x)]

/-! ### Torus frames -/

/-- A **torus frame** of `E` along a map `u : I² → X` of the square: a family of complex-linear
isomorphisms `τ y : F ≃ E (u y)`, continuous along the boundary `∂I²` of the square, that takes the
same values on opposite edges, read as points of the total space. When `u` agrees on opposite
edges, so that it is a map of the torus, such a `τ` is a frame of the pulled-back bundle over the
two circles `S¹ ∨ S¹` of the torus along which the square is glued. -/
structure IsTorusFrame (u : C(Fin 2 → I, X)) (τ : ∀ y, F ≃L[ℂ] E (u y)) : Prop where
  /-- The frame is continuous along the boundary of the square. -/
  continuousOn :
    ContinuousOn (fun q : (Fin 2 → I) × F ↦ TotalSpace.mk' F (u q.1) (τ q.1 q.2))
      (Cube.boundary (Fin 2) ×ˢ univ)
  /-- The frame agrees on the right and left edges. -/
  right_eq_left (t : I) (v : F) :
    TotalSpace.mk' F (u ![1, t]) (τ ![1, t] v) = TotalSpace.mk' F (u ![0, t]) (τ ![0, t] v)
  /-- The frame agrees on the top and bottom edges. -/
  top_eq_bottom (s : I) (v : F) :
    TotalSpace.mk' F (u ![s, 1]) (τ ![s, 1] v) = TotalSpace.mk' F (u ![s, 0]) (τ ![s, 0] v)

omit [FiniteDimensional ℂ F] [FiberBundle F E] [VectorBundle ℂ F E]
  [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℂ (E x)] in
/-- A map of the square with a torus frame agrees on the right and left edges. -/
theorem IsTorusFrame.apply_right_eq_left {u : C(Fin 2 → I, X)} {τ : ∀ y, F ≃L[ℂ] E (u y)}
    (hτ : IsTorusFrame u τ) (t : I) : u ![1, t] = u ![0, t] :=
  congrArg TotalSpace.proj (hτ.right_eq_left t 0)

omit [FiniteDimensional ℂ F] [FiberBundle F E] [VectorBundle ℂ F E]
  [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℂ (E x)] in
/-- A map of the square with a torus frame agrees on the top and bottom edges. -/
theorem IsTorusFrame.apply_top_eq_bottom {u : C(Fin 2 → I, X)} {τ : ∀ y, F ≃L[ℂ] E (u y)}
    (hτ : IsTorusFrame u τ) (s : I) : u ![s, 1] = u ![s, 0] :=
  congrArg TotalSpace.proj (hτ.top_eq_bottom s 0)

/-- **Independence of the torus frame.** Two torus frames along `u` have the same relative
clutching number. -/
theorem IsTorusFrame.relativeClutchingNumber_eq {u : C(Fin 2 → I, X)}
    {τ τ' : ∀ y, F ≃L[ℂ] E (u y)} (hτ : IsTorusFrame u τ) (hτ' : IsTorusFrame u τ') :
    relativeClutchingNumber u τ = relativeClutchingNumber u τ' := by
  -- The transition from `τ` to `τ'` agrees on opposite edges, so its degree vanishes.
  rw [relativeClutchingNumber_eq_add_squareBoundaryDegree u hτ.continuousOn hτ'.continuousOn,
    squareBoundaryDegree_eq_zero_of_periodic
      (continuousOn_normalizedDet_trans_symm hτ.continuousOn hτ'.continuousOn)
      (fun t ↦ by
        rw [frame_trans_symm_eq_of_totalSpaceMk'_eq (hτ'.right_eq_left t) (hτ.right_eq_left t)])
      fun s ↦ by
        rw [frame_trans_symm_eq_of_totalSpaceMk'_eq (hτ'.top_eq_bottom s) (hτ.top_eq_bottom s)],
    add_zero]

/-! ### Existence of torus frames -/

/-- **Automorphisms along the boundary of the square twisted by `A` and `B`.** Given automorphisms
`A (r, t)` and `B (r, s)` of `F`, continuous in both variables, such that the two ways of going
around the corner `(1, 1)` agree, there are automorphisms `ψ (r, y)` along the boundary of the
square, continuous on `I × ∂I²`, with `ψ (r, (1, t)) = A (r, t) ∘ ψ (r, (0, t))` and
`ψ (r, (s, 1)) = B (r, s) ∘ ψ (r, (s, 0))`. They are paths from the identity to `A (r, 0)` along the
bottom edge and to `B (r, 0)` along the left edge, followed by `A` and `B` on the opposite edges. -/
theorem exists_twisted_boundary {A B : I × I → F ≃L[ℂ] F}
    (hA : Continuous fun q ↦ (A q : F →L[ℂ] F)) (hB : Continuous fun q ↦ (B q : F →L[ℂ] F))
    (hAB : ∀ r, (B (r, 0)).trans (A (r, 1)) = (A (r, 0)).trans (B (r, 1))) :
    ∃ ψ : I × (Fin 2 → I) → F ≃L[ℂ] F,
      ContinuousOn (fun q ↦ (ψ q : F →L[ℂ] F)) (univ ×ˢ Cube.boundary (Fin 2)) ∧
      (∀ r t, ψ (r, ![1, t]) = (ψ (r, ![0, t])).trans (A (r, t))) ∧
      ∀ r s, ψ (r, ![s, 1]) = (ψ (r, ![s, 0])).trans (B (r, s)) := by
  obtain ⟨L, hLc, hL0, hL1⟩ := ContinuousLinearEquiv.exists_continuous_path_refl_family
    (K := fun r ↦ B (r, 0)) (hB.comp (by fun_prop))
  obtain ⟨D, hDc, hD0, hD1⟩ := ContinuousLinearEquiv.exists_continuous_path_refl_family
    (K := fun r ↦ A (r, 0)) (hA.comp (by fun_prop))
  classical
  -- `D` on the bottom edge, `L` on the left edge, `L` followed by `A` on the right edge and `D`
  -- followed by `B` on the top edge.
  let ψ (q : I × (Fin 2 → I)) : F ≃L[ℂ] F :=
    if q.2 1 = 0 then D q.1 (q.2 0)
    else if q.2 0 = 0 then L q.1 (q.2 1)
    else if q.2 0 = 1 then (L q.1 (q.2 1)).trans (A (q.1, q.2 1))
    else (D q.1 (q.2 0)).trans (B (q.1, q.2 0))
  have hψB : EqOn ψ (fun q ↦ D q.1 (q.2 0)) {q | q.2 1 = 0} := fun q (hq : q.2 1 = 0) ↦ by
    simp [ψ, hq]
  have hψL : EqOn ψ (fun q ↦ L q.1 (q.2 1)) {q | q.2 0 = 0} := fun q (hq : q.2 0 = 0) ↦ by
    by_cases h1 : q.2 1 = 0 <;> simp [ψ, h1, hq, hD0, hL0]
  have hψR : EqOn ψ (fun q ↦ (L q.1 (q.2 1)).trans (A (q.1, q.2 1))) {q | q.2 0 = 1} :=
    fun q (hq : q.2 0 = 1) ↦ by
      by_cases h1 : q.2 1 = 0
      · ext v
        simp [ψ, h1, hq, hD1, hL0]
      · simp [ψ, h1, hq]
  have hψT : EqOn ψ (fun q ↦ (D q.1 (q.2 0)).trans (B (q.1, q.2 0))) {q | q.2 1 = 1} :=
    fun q (hq : q.2 1 = 1) ↦ by
      by_cases h0 : q.2 0 = 0
      · ext v
        simp [ψ, hq, h0, hL1, hD0]
      · by_cases h1 : q.2 0 = 1
        · simp [ψ, hq, h1, hL1, hD1, hAB]
        · simp [ψ, hq, h0, h1]
  have h0 : Continuous fun q : I × (Fin 2 → I) ↦ (q.1, q.2 0) := by fun_prop
  have h1 : Continuous fun q : I × (Fin 2 → I) ↦ (q.1, q.2 1) := by fun_prop
  refine ⟨ψ, continuousOn_boundary_of_edges ?_ ?_ ?_ ?_, fun r t ↦ ?_, fun r s ↦ ?_⟩
  · exact (hDc.comp h0).continuousOn.congr fun q hq ↦ by simp [hψB hq]
  · exact (hLc.comp h1).continuousOn.congr fun q hq ↦ by simp [hψL hq]
  · exact ((hA.comp h1).clm_comp (hLc.comp h1)).continuousOn.congr
      fun q hq ↦ by simp [hψR hq]
  · exact ((hB.comp h0).clm_comp (hDc.comp h0)).continuousOn.congr
      fun q hq ↦ by simp [hψT hq]
  · simp [hψR (by simp : (r, ![1, t]).2 0 = 1), hψL (by simp : (r, ![0, t]).2 0 = 0)]
  · simp [hψT (by simp : (r, ![s, 1]).2 1 = 1), hψB (by simp : (r, ![s, 0]).2 1 = 0)]

/-- **Automorphisms along the boundary of the square with prescribed vertical edges.** Given
continuous families `A₀`, `A₁` and `C` of automorphisms of `F` with `A₀ 1 = C 0 ∘ A₀ 0` and
`A₁ 1 = C 1 ∘ A₁ 0`, there are automorphisms `ψ y` along the boundary of the square, continuous on
`∂I²`, equal to `A₀` on the left edge and to `A₁` on the right edge, with
`ψ (s, 1) = C s ∘ ψ (s, 0)`. On the bottom edge they are a path from `A₀ 0` to `A₁ 0`. -/
theorem exists_boundary_automorphisms_eq_left_right {A₀ A₁ C : I → F ≃L[ℂ] F}
    (hA₀c : Continuous fun t ↦ (A₀ t : F →L[ℂ] F)) (hA₁c : Continuous fun t ↦ (A₁ t : F →L[ℂ] F))
    (hCc : Continuous fun s ↦ (C s : F →L[ℂ] F)) (hA₀C : A₀ 1 = (A₀ 0).trans (C 0))
    (hA₁C : A₁ 1 = (A₁ 0).trans (C 1)) :
    ∃ ψ : (Fin 2 → I) → F ≃L[ℂ] F,
      ContinuousOn (fun y ↦ (ψ y : F →L[ℂ] F)) (Cube.boundary (Fin 2)) ∧
        (∀ t, ψ ![0, t] = A₀ t) ∧ (∀ t, ψ ![1, t] = A₁ t) ∧
          ∀ s, ψ ![s, 1] = (ψ ![s, 0]).trans (C s) := by
  -- A path of automorphisms from `A₀ 0` to `A₁ 0`.
  obtain ⟨Q, hQc, hQ0, hQ1⟩ :=
    ContinuousLinearEquiv.exists_continuous_path_refl ((A₁ 0).trans (A₀ 0).symm)
  set P : I → F ≃L[ℂ] F := fun s ↦ (Q s).trans (A₀ 0)
  have hPc : Continuous fun s ↦ (P s : F →L[ℂ] F) :=
    (continuous_const (y := (A₀ 0 : F →L[ℂ] F))).clm_comp hQc
  have hP0 : P 0 = A₀ 0 := by
    ext v
    simp [P, hQ0]
  have hP1 : P 1 = A₁ 0 := by
    ext v
    simp [P, hQ1]
  classical
  -- `P` on the bottom edge, `A₀` on the left edge, `A₁` on the right edge and `P` followed by `C`
  -- on the top edge.
  let ψ (y : Fin 2 → I) : F ≃L[ℂ] F :=
    if y 1 = 0 then P (y 0)
    else if y 0 = 0 then A₀ (y 1)
    else if y 0 = 1 then A₁ (y 1)
    else (P (y 0)).trans (C (y 0))
  have hψB : EqOn ψ (fun y ↦ P (y 0)) {y | y 1 = 0} := fun y (hy : y 1 = 0) ↦ by simp [ψ, hy]
  have hψL : EqOn ψ (fun y ↦ A₀ (y 1)) {y | y 0 = 0} := fun y (hy : y 0 = 0) ↦ by
    by_cases h1 : y 1 = 0 <;> simp [ψ, h1, hy, hP0]
  have hψR : EqOn ψ (fun y ↦ A₁ (y 1)) {y | y 0 = 1} := fun y (hy : y 0 = 1) ↦ by
    by_cases h1 : y 1 = 0 <;> simp [ψ, h1, hy, hP1]
  have hψT : EqOn ψ (fun y ↦ (P (y 0)).trans (C (y 0))) {y | y 1 = 1} := fun y (hy : y 1 = 1) ↦ by
    by_cases h0 : y 0 = 0
    · simp [ψ, hy, h0, hP0, hA₀C]
    · by_cases h1 : y 0 = 1
      · simp [ψ, hy, h1, hP1, hA₁C]
      · simp [ψ, hy, h0, h1]
  have h0 : Continuous fun q : Unit × (Fin 2 → I) ↦ q.2 0 := by fun_prop
  have h1 : Continuous fun q : Unit × (Fin 2 → I) ↦ q.2 1 := by fun_prop
  have hψc := continuousOn_boundary_of_edges (P := Unit) (g := fun q ↦ (ψ q.2 : F →L[ℂ] F))
    ((hPc.comp h0).continuousOn.congr fun q hq ↦ by simp [hψB hq])
    ((hA₀c.comp h1).continuousOn.congr fun q hq ↦ by simp [hψL hq])
    ((hA₁c.comp h1).continuousOn.congr fun q hq ↦ by simp [hψR hq])
    ((((hCc.comp h0).clm_comp (hPc.comp h0)).continuousOn).congr fun q hq ↦ by simp [hψT hq])
  refine ⟨ψ, hψc.comp (continuous_const (y := ()).prodMk continuous_id).continuousOn
    fun y hy ↦ ⟨mem_univ _, hy⟩, fun t ↦ hψL (by simp), fun t ↦ hψR (by simp), fun s ↦ ?_⟩
  rw [hψT (by simp : ![s, (1 : I)] 1 = 1), hψB (by simp : ![s, (0 : I)] 1 = 0)]
  simp

/-- **Torus frames along homotopies.** Let `H : I × I² → X` be a homotopy through maps of the
torus: each `H (r, ·)` agrees on opposite edges of the square. Then there is a family `T` of frames
along `H`, continuous over `I × ∂I²`, such that each `T (r, ·)` is a torus frame along
`H (r, ·)`. -/
theorem exists_isTorusFrame_homotopy (H : C(I × (Fin 2 → I), X))
    (hR : ∀ r t, H (r, ![1, t]) = H (r, ![0, t])) (hT : ∀ r s, H (r, ![s, 1]) = H (r, ![s, 0])) :
    ∃ T : ∀ q, F ≃L[ℂ] E (H q),
      ContinuousOn (fun q : (I × (Fin 2 → I)) × F ↦ TotalSpace.mk' F (H q.1) (T q.1 q.2))
        ((univ ×ˢ Cube.boundary (Fin 2)) ×ˢ univ) ∧
      ∀ r, IsTorusFrame (H.curry r) fun y ↦ T (r, y) := by
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  obtain ⟨Φ, hΦ⟩ := exists_continuous_frame (𝕜 := ℂ) (F := F) (E := E) (map_continuous H)
  have hedge (k : I → Fin 2 → I) (hk : Continuous k) :
      Continuous fun p : (I × I) × F ↦
        TotalSpace.mk' F (H (p.1.1, k p.1.2)) (Φ (p.1.1, k p.1.2) p.2) :=
    hΦ.comp ((continuous_fst.fst.prodMk (hk.comp continuous_fst.snd)).prodMk continuous_snd)
  -- The seam transitions: `Φ (r, (1, t)) ∘ A (r, t)` is `Φ (r, (0, t))`, and
  -- `Φ (r, (s, 1)) ∘ B (r, s)` is `Φ (r, (s, 0))`.
  obtain ⟨A, hAc, hA⟩ := exists_continuous_transition_of_continuous_frame
    (f := fun q : I × I ↦ H (q.1, ![0, q.2]))
    (g := fun q ↦ H (q.1, ![1, q.2])) (fun q ↦ (hR q.1 q.2).symm)
    (φ := fun q ↦ Φ (q.1, ![0, q.2])) (ψ := fun q ↦ Φ (q.1, ![1, q.2]))
    (hedge (fun t ↦ ![0, t]) (by fun_prop)) (hedge (fun t ↦ ![1, t]) (by fun_prop))
  obtain ⟨B, hBc, hB⟩ := exists_continuous_transition_of_continuous_frame
    (f := fun q : I × I ↦ H (q.1, ![q.2, 0]))
    (g := fun q ↦ H (q.1, ![q.2, 1])) (fun q ↦ (hT q.1 q.2).symm)
    (φ := fun q ↦ Φ (q.1, ![q.2, 0])) (ψ := fun q ↦ Φ (q.1, ![q.2, 1]))
    (hedge (fun s ↦ ![s, 0]) (by fun_prop)) (hedge (fun s ↦ ![s, 1]) (by fun_prop))
  -- At the corner `(1, 1)` both ways around the seams compare `Φ` there with `Φ` at `(0, 0)`.
  have hAB (r : I) : (B (r, 0)).trans (A (r, 1)) = (A (r, 0)).trans (B (r, 1)) :=
    eq_of_frame_comp_totalSpaceMk'_eq (φ := Φ (r, ![1, 1])) (φ' := Φ (r, ![0, 0]))
      (fun v ↦ (hA (r, 1) (B (r, 0) v)).trans (hB (r, 0) v))
      fun v ↦ (hB (r, 1) (A (r, 0) v)).trans (hA (r, 0) v)
  obtain ⟨ψ, hψc, hψR, hψT⟩ := exists_twisted_boundary hAc hBc hAB
  have hT : ContinuousOn (fun q : (I × (Fin 2 → I)) × F ↦
      TotalSpace.mk' F (H q.1) ((ψ q.1).trans (Φ q.1) q.2))
        ((univ ×ˢ Cube.boundary (Fin 2)) ×ˢ univ) :=
    hΦ.comp_continuousOn (continuousOn_fst.prodMk
      ((hψc.comp continuousOn_fst
        fun q (hq : q ∈ (univ ×ˢ Cube.boundary (Fin 2)) ×ˢ univ) ↦ hq.1).clm_apply
          continuousOn_snd))
  refine ⟨fun q ↦ (ψ q).trans (Φ q), hT, fun r ↦ ⟨?_, fun t v ↦ ?_, fun s v ↦ ?_⟩⟩
  · exact hT.comp ((Continuous.prodMk_right r).prodMap continuous_id).continuousOn
      fun q (hq : q ∈ Cube.boundary (Fin 2) ×ˢ univ) ↦ ⟨⟨mem_univ _, hq.1⟩, mem_univ _⟩
  · -- On the right edge the frame is `Φ ∘ A ∘ ψ (r, (0, t))`, which is `Φ ∘ ψ` on the left edge.
    exact (congrArg (fun g : F ≃L[ℂ] F ↦
      TotalSpace.mk' F (H (r, ![1, t])) (Φ (r, ![1, t]) (g v))) (hψR r t)).trans (hA (r, t) _)
  · exact (congrArg (fun g : F ≃L[ℂ] F ↦
      TotalSpace.mk' F (H (r, ![s, 1])) (Φ (r, ![s, 1]) (g v))) (hψT r s)).trans (hB (r, s) _)

/-- **Torus frames exist.** A map of the square that agrees on opposite edges has a torus frame. -/
theorem exists_isTorusFrame (u : C(Fin 2 → I, X)) (hR : ∀ t, u ![1, t] = u ![0, t])
    (hT : ∀ s, u ![s, 1] = u ![s, 0]) : ∃ τ : ∀ y, F ≃L[ℂ] E (u y), IsTorusFrame u τ := by
  obtain ⟨T, -, hT'⟩ := exists_isTorusFrame_homotopy (F := F) (E := E)
    (u.comp ContinuousMap.snd) (fun _ t ↦ hR t) fun _ s ↦ hT s
  exact ⟨_, hT' 0⟩

/-! ### The clutching number of a torus -/

variable (F E) in
open Classical in
/-- The **clutching number of a torus**: the first Chern number of `E` on a map `u : I² → X` of the
square agreeing on opposite edges, read as a map of the torus. It is the relative clutching number
of `E` along `u` relative to any torus frame
(`TauCeti.IsTorusFrame.torusClutchingNumber_eq`), and torus frames exist exactly when `u` agrees
on opposite edges (`TauCeti.exists_isTorusFrame`, `TauCeti.IsTorusFrame.apply_right_eq_left`,
`TauCeti.IsTorusFrame.apply_top_eq_bottom`). Otherwise it is `0`
(`TauCeti.torusClutchingNumber_eq_zero_of_not_periodic`). -/
def torusClutchingNumber (u : C(Fin 2 → I, X)) : ℤ :=
  if h : ∃ τ : ∀ y, F ≃L[ℂ] E (u y), IsTorusFrame u τ then relativeClutchingNumber u h.choose
  else 0

/-- The torus clutching number is the relative clutching number relative to any torus frame. -/
theorem IsTorusFrame.torusClutchingNumber_eq {u : C(Fin 2 → I, X)} {τ : ∀ y, F ≃L[ℂ] E (u y)}
    (hτ : IsTorusFrame u τ) : torusClutchingNumber F E u = relativeClutchingNumber u τ := by
  have h : ∃ τ : ∀ y, F ≃L[ℂ] E (u y), IsTorusFrame u τ := ⟨τ, hτ⟩
  rw [torusClutchingNumber, dite_eq_left h]
  exact h.choose_spec.relativeClutchingNumber_eq hτ

/-- The torus clutching number of a map of the square that does not agree on opposite edges, and
so is not a map of the torus, is `0`. -/
theorem torusClutchingNumber_eq_zero_of_not_periodic {u : C(Fin 2 → I, X)}
    (h : ¬((∀ t, u ![1, t] = u ![0, t]) ∧ ∀ s, u ![s, 1] = u ![s, 0])) :
    torusClutchingNumber F E u = 0 :=
  dite_eq_right fun ⟨_, hτ⟩ ↦ h ⟨hτ.apply_right_eq_left, hτ.apply_top_eq_bottom⟩

/-! ### Transposing the torus -/

omit [FiniteDimensional ℂ F] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  [VectorBundle ℂ F E] [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℂ (E x)] in
/-- A frame along a map of the square takes the same point of the total space at equal points of
the square. -/
private theorem totalSpaceMk_congr {u : C(Fin 2 → I, X)} (τ : ∀ y, F ≃L[ℂ] E (u y))
    {y y' : Fin 2 → I} (h : y = y') (v : F) :
    TotalSpace.mk' F (u y) (τ y v) = TotalSpace.mk' F (u y') (τ y' v) := by
  subst h
  rfl

omit [FiniteDimensional ℂ F] [FiberBundle F E] [VectorBundle ℂ F E]
  [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℂ (E x)] in
open SingularCube in
/-- A torus frame along `u`, read through the transposition `(s, t) ↦ (t, s)` of the square, is a
torus frame along the transposed map: the transposition exchanges the two pairs of opposite
edges. -/
theorem IsTorusFrame.comp_squareSwap {u : C(Fin 2 → I, X)} {τ : ∀ y, F ≃L[ℂ] E (u y)}
    (hτ : IsTorusFrame u τ) : IsTorusFrame (u.comp squareSwap) fun y ↦ τ (squareSwap y) where
  continuousOn := hτ.continuousOn.comp (squareSwap.continuous.prodMap continuous_id).continuousOn
    fun _ hq ↦ ⟨squareSwap_mem_boundary.2 hq.1, mem_univ _⟩
  right_eq_left t v := (totalSpaceMk_congr τ (by simp : squareSwap ![1, t] = ![t, 1]) v).trans
    ((hτ.top_eq_bottom t v).trans
      (totalSpaceMk_congr τ (by simp : squareSwap ![0, t] = ![t, 0]) v).symm)
  top_eq_bottom s v := (totalSpaceMk_congr τ (by simp : squareSwap ![s, 1] = ![1, s]) v).trans
    ((hτ.right_eq_left s v).trans
      (totalSpaceMk_congr τ (by simp : squareSwap ![s, 0] = ![0, s]) v).symm)

open SingularCube in
/-- **Transposing the torus reverses the clutching number.** The map `(s, t) ↦ u (t, s)` of the
torus has clutching number minus that of `u`: the transposition reverses the orientation of the
torus, so `c₁` changes sign on it. -/
theorem torusClutchingNumber_comp_squareSwap (u : C(Fin 2 → I, X)) :
    torusClutchingNumber F E (u.comp squareSwap) = -torusClutchingNumber F E u := by
  by_cases hu : (∀ t, u ![1, t] = u ![0, t]) ∧ ∀ s, u ![s, 1] = u ![s, 0]
  · obtain ⟨τ, hτ⟩ := exists_isTorusFrame (F := F) (E := E) u hu.1 hu.2
    obtain ⟨φ, hφ⟩ := exists_continuous_frame (𝕜 := ℂ) (F := F) (E := E) (map_continuous u)
    -- Both clutching numbers are degrees of the same transition, read through the transposition.
    rw [hτ.comp_squareSwap.torusClutchingNumber_eq, hτ.torusClutchingNumber_eq,
      relativeClutchingNumber_eq_squareBoundaryDegree _ _ hφ,
      relativeClutchingNumber_eq_squareBoundaryDegree (u.comp squareSwap) _
        (φ := fun y ↦ φ (squareSwap y)) (hφ.comp (squareSwap.continuous.prodMap continuous_id))]
    exact squareBoundaryDegree_comp_squareSwap fun y ↦ ((τ y).trans (φ y).symm).normalizedDet
  · have hu' : ¬((∀ t, u.comp squareSwap ![1, t] = u.comp squareSwap ![0, t]) ∧
        ∀ s, u.comp squareSwap ![s, 1] = u.comp squareSwap ![s, 0]) := fun h ↦
      hu ⟨fun t ↦ by simpa using h.2 t, fun s ↦ by simpa using h.1 s⟩
    rw [torusClutchingNumber_eq_zero_of_not_periodic hu,
      torusClutchingNumber_eq_zero_of_not_periodic hu', neg_zero]

/-! ### Reflecting the torus -/

omit [FiniteDimensional ℂ F] [FiberBundle F E] [VectorBundle ℂ F E]
  [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℂ (E x)] in
open SingularCube in
/-- A torus frame along `u`, read through the reflection `(s, t) ↦ (1 - s, t)` of the square, is a
torus frame along the reflected map: the reflection exchanges the left and right edges and maps
the top and bottom edges to themselves. -/
theorem IsTorusFrame.comp_squareReflect {u : C(Fin 2 → I, X)} {τ : ∀ y, F ≃L[ℂ] E (u y)}
    (hτ : IsTorusFrame u τ) : IsTorusFrame (u.comp squareReflect) fun y ↦ τ (squareReflect y) where
  continuousOn := hτ.continuousOn.comp
    (squareReflect.continuous.prodMap continuous_id).continuousOn
    fun _ hq ↦ ⟨squareReflect_mem_boundary.2 hq.1, mem_univ _⟩
  right_eq_left t v := (totalSpaceMk_congr τ (by simp : squareReflect ![1, t] = ![0, t]) v).trans
    ((hτ.right_eq_left t v).symm.trans
      (totalSpaceMk_congr τ (by simp : squareReflect ![0, t] = ![1, t]) v).symm)
  top_eq_bottom s v := (totalSpaceMk_congr τ (by simp : squareReflect ![s, 1] = ![σ s, 1]) v).trans
    ((hτ.top_eq_bottom (σ s) v).trans
      (totalSpaceMk_congr τ (by simp : squareReflect ![s, 0] = ![σ s, 0]) v).symm)

open SingularCube in
/-- **Reflecting the torus reverses the clutching number.** The map `(s, t) ↦ u (1 - s, t)` of the
torus has clutching number minus that of `u`: the reflection reverses the orientation of the
torus, so `c₁` changes sign on it. -/
theorem torusClutchingNumber_comp_squareReflect (u : C(Fin 2 → I, X)) :
    torusClutchingNumber F E (u.comp squareReflect) = -torusClutchingNumber F E u := by
  by_cases hu : (∀ t, u ![1, t] = u ![0, t]) ∧ ∀ s, u ![s, 1] = u ![s, 0]
  · obtain ⟨τ, hτ⟩ := exists_isTorusFrame (F := F) (E := E) u hu.1 hu.2
    obtain ⟨φ, hφ⟩ := exists_continuous_frame (𝕜 := ℂ) (F := F) (E := E) (map_continuous u)
    -- Both clutching numbers are degrees of the same transition, read through the reflection.
    rw [hτ.comp_squareReflect.torusClutchingNumber_eq, hτ.torusClutchingNumber_eq,
      relativeClutchingNumber_eq_squareBoundaryDegree _ _ hφ,
      relativeClutchingNumber_eq_squareBoundaryDegree (u.comp squareReflect) _
        (φ := fun y ↦ φ (squareReflect y))
        (hφ.comp (squareReflect.continuous.prodMap continuous_id))]
    exact squareBoundaryDegree_comp_squareReflect fun y ↦ ((τ y).trans (φ y).symm).normalizedDet
  · have hu' : ¬((∀ t, u.comp squareReflect ![1, t] = u.comp squareReflect ![0, t]) ∧
        ∀ s, u.comp squareReflect ![s, 1] = u.comp squareReflect ![s, 0]) := fun h ↦
      hu ⟨fun t ↦ by simpa using (h.1 t).symm, fun s ↦ by simpa using h.2 (σ s)⟩
    rw [torusClutchingNumber_eq_zero_of_not_periodic hu,
      torusClutchingNumber_eq_zero_of_not_periodic hu', neg_zero]

/-! ### The clutching number from a frame over the square -/

omit [TopologicalSpace X] [FiniteDimensional ℂ F] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℂ F E] [∀ x, IsTopologicalAddGroup (E x)]
  [∀ x, ContinuousSMul ℂ (E x)] in
/-- The degree around the boundary of the square of the determinant of automorphisms `ψ` that agree
on the top and bottom edges and differ by `(k t)⁻¹` across the vertical edges is minus the winding
of `det k`. -/
private theorem squareBoundaryDegree_normalizedDet_mul_two_pi_eq {ψ : (Fin 2 → I) → F ≃L[ℂ] F}
    (hψ : ContinuousOn (fun y ↦ (ψ y : F →L[ℂ] F)) (Cube.boundary (Fin 2)))
    {k : I → F ≃L[ℂ] F} (hR : ∀ t v, ψ ![1, t] v = (k t).symm (ψ ![0, t] v))
    (hT : ∀ s v, ψ ![s, 1] v = ψ ![s, 0] v) {θ : I → ℝ} (hθ : Continuous θ)
    (hθk : ∀ t, Circle.exp (θ t) = (k t).normalizedDet) :
    (squareBoundaryDegree (fun y ↦ (ψ y).normalizedDet) : ℝ) * (2 * Real.pi) = θ 0 - θ 1 := by
  have hΓc : ContinuousOn (fun y ↦ (ψ y).normalizedDet) (Cube.boundary (Fin 2)) :=
    hψ.normalizedDet
  -- Lifts along the bottom and left edges; the top edge repeats the bottom one, and on the right
  -- edge the determinant is divided by `det k`.
  have hB : Continuous fun s : I ↦ (ψ ![s, 0]).normalizedDet :=
    hΓc.comp_continuous (by fun_prop) fun _ ↦ ⟨1, Or.inl rfl⟩
  have hL : Continuous fun t : I ↦ (ψ ![0, t]).normalizedDet :=
    hΓc.comp_continuous (by fun_prop) fun _ ↦ ⟨0, Or.inl rfl⟩
  obtain ⟨θB, hθB⟩ := Circle.exists_lift (⟨⟨_, hB⟩, rfl, rfl⟩ : Path _ _)
  obtain ⟨θL, hθL⟩ := Circle.exists_lift (⟨⟨_, hL⟩, rfl, rfl⟩ : Path _ _)
  have hθL' (t : I) : Circle.exp (θL t) = (ψ ![0, t]).normalizedDet := hθL t
  have hθB' (s : I) : Circle.exp (θB s) = (ψ ![s, 0]).normalizedDet := hθB s
  rw [squareBoundaryDegree_mul_two_pi_eq hΓc θB.continuous (θL.continuous.sub hθ) θB.continuous
    θL.continuous hθB' (fun t ↦ ?_) (fun s ↦ ?_) hθL', Pi.sub_apply, Pi.sub_apply]
  · ring
  · rw [Pi.sub_apply, Circle.exp_sub, hθk, hθL', div_eq_mul_inv,
      ← ContinuousLinearEquiv.normalizedDet_symm, ← ContinuousLinearEquiv.normalizedDet_trans]
    congr 1
    ext v
    rw [ContinuousLinearEquiv.trans_apply, hR]
  · rw [hθB']
    congr 1
    ext v
    rw [hT]

/-- **The clutching number of a torus from a frame over its square.** Let `w` be a map of the
square and `Ψ` a continuous frame of `E` along `w` that takes the same values on the top and bottom
edges and differs across the vertical edges by a family `k` of automorphisms of `F`,
`Ψ (1, t) = Ψ (0, t) ∘ k t`; then `w` is a map of the torus and `k` a continuous loop. For every
continuous lift `θ` of the normalized determinant of `k` through `Circle.exp`, `2π` times the
torus clutching number of `w` is `θ 0 - θ 1`, minus the winding of `det k`. The torus frame is `Ψ`
twisted along the boundary of the square by automorphisms equal to `(k t)⁻¹` on the right edge. -/
theorem torusClutchingNumber_mul_two_pi_eq_of_frame {w : C(Fin 2 → I, X)}
    {Ψ : ∀ y, F ≃L[ℂ] E (w y)}
    (hΨ : Continuous fun q : (Fin 2 → I) × F ↦ TotalSpace.mk' F (w q.1) (Ψ q.1 q.2))
    {k : I → F ≃L[ℂ] F} (hR : ∀ t v, TotalSpace.mk' F (w ![1, t]) (Ψ ![1, t] v) =
      TotalSpace.mk' F (w ![0, t]) (Ψ ![0, t] (k t v)))
    (hT : ∀ s v, TotalSpace.mk' F (w ![s, 1]) (Ψ ![s, 1] v) =
      TotalSpace.mk' F (w ![s, 0]) (Ψ ![s, 0] v))
    {θ : I → ℝ} (hθ : Continuous θ) (hθk : ∀ t, Circle.exp (θ t) = (k t).normalizedDet) :
    (torusClutchingNumber F E w : ℝ) * (2 * Real.pi) = θ 0 - θ 1 := by
  -- The loop `k` closes up: going around the corners of the square compares `k 0` with `k 1`.
  have hk₀₁ : k 1 = k 0 := by
    ext v
    have h := (((hT 0 (k 1 v)).symm.trans (hR 1 v).symm).trans (hT 1 v)).trans (hR 0 v)
    exact (Ψ ![0, 0]).injective (TotalSpace.mk_inj.1 h)
  -- Automorphisms `ψ` along the boundary, twisted by `k⁻¹` across the vertical edges.
  obtain ⟨ψb, hψbc, hψbR, hψbT⟩ := exists_twisted_boundary
    (A := fun q : I × I ↦ (k q.2).symm) (B := fun _ ↦ ContinuousLinearEquiv.refl ℂ F)
    ((continuous_transition_of_totalSpaceMk'_eq (f := fun t ↦ w ![0, t])
      (g := fun t ↦ w ![1, t]) (k := fun t ↦ (k t).symm)
      (hΨ.comp (by fun_prop : Continuous fun q : I × F ↦ (![0, q.1], q.2)))
      (hΨ.comp (by fun_prop : Continuous fun q : I × F ↦ (![1, q.1], q.2))) fun t v ↦ by
        rw [hR, ContinuousLinearEquiv.apply_symm_apply]).comp continuous_snd) continuous_const
    fun r ↦ by
      ext v
      simp [hk₀₁]
  set ψ : (Fin 2 → I) → F ≃L[ℂ] F := fun y ↦ ψb (0, y)
  have hψc : ContinuousOn (fun y ↦ (ψ y : F →L[ℂ] F)) (Cube.boundary (Fin 2)) :=
    hψbc.comp (by fun_prop) fun y hy ↦ ⟨mem_univ _, hy⟩
  have hψR (t : I) (v : F) : ψ ![1, t] v = (k t).symm (ψ ![0, t] v) := by
    simp only [ψ, hψbR, ContinuousLinearEquiv.trans_apply]
  have hψT (s : I) (v : F) : ψ ![s, 1] v = ψ ![s, 0] v := by
    simp only [ψ, hψbT, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.refl_apply]
  -- `Ψ` twisted by `ψ` is a torus frame along `w`.
  have hτ : IsTorusFrame w fun y ↦ (ψ y).trans (Ψ y) := by
    refine ⟨?_, fun t v ↦ ?_, fun s v ↦ ?_⟩
    · exact hΨ.comp_continuousOn (continuousOn_fst.prodMk
        ((hψc.comp continuousOn_fst
          fun q (hq : q ∈ Cube.boundary (Fin 2) ×ˢ univ) ↦ hq.1).clm_apply continuousOn_snd))
    · simp only [ContinuousLinearEquiv.trans_apply]
      rw [hR, hψR, ContinuousLinearEquiv.apply_symm_apply]
    · simp only [ContinuousLinearEquiv.trans_apply]
      rw [hψT, hT]
  -- Relative to the frame `Ψ` over the square, the torus frame differs by `ψ` on the boundary.
  have hΓ : (fun y ↦ (((ψ y).trans (Ψ y)).trans (Ψ y).symm).normalizedDet) =
      fun y ↦ (ψ y).normalizedDet := by
    funext y
    congr 1
    ext v
    simp
  rw [hτ.torusClutchingNumber_eq, relativeClutchingNumber_eq_squareBoundaryDegree w _ hΨ, hΓ]
  exact squareBoundaryDegree_normalizedDet_mul_two_pi_eq hψc hψR hψT hθ hθk

/-- **A frame over the square without monodromy gives torus clutching number `0`.** If `Ψ` is a
continuous frame of `E` along a map `w` of the square that takes the same values on opposite edges,
then the torus clutching number of `w` vanishes. -/
theorem torusClutchingNumber_eq_zero_of_frame {w : C(Fin 2 → I, X)} {Ψ : ∀ y, F ≃L[ℂ] E (w y)}
    (hΨ : Continuous fun q : (Fin 2 → I) × F ↦ TotalSpace.mk' F (w q.1) (Ψ q.1 q.2))
    (hR : ∀ t v, TotalSpace.mk' F (w ![1, t]) (Ψ ![1, t] v) =
      TotalSpace.mk' F (w ![0, t]) (Ψ ![0, t] v))
    (hT : ∀ s v, TotalSpace.mk' F (w ![s, 1]) (Ψ ![s, 1] v) =
      TotalSpace.mk' F (w ![s, 0]) (Ψ ![s, 0] v)) :
    torusClutchingNumber F E w = 0 := by
  have h := torusClutchingNumber_mul_two_pi_eq_of_frame hΨ
    (k := fun _ ↦ ContinuousLinearEquiv.refl ℂ F) hR hT continuous_const (θ := fun _ ↦ 0)
    fun _ ↦ by rw [ContinuousLinearEquiv.normalizedDet_refl, Circle.exp_zero]
  simpa [Real.pi_ne_zero] using h

/-- **Homotopy invariance.** If `H : I × I² → X` is a homotopy through maps of the torus, the two
ends `H (0, ·)` and `H (1, ·)` have the same torus clutching number. -/
theorem torusClutchingNumber_eq_of_homotopy (H : C(I × (Fin 2 → I), X))
    (hR : ∀ r t, H (r, ![1, t]) = H (r, ![0, t])) (hT : ∀ r s, H (r, ![s, 1]) = H (r, ![s, 0])) :
    torusClutchingNumber F E (H.curry 0) = torusClutchingNumber F E (H.curry 1) := by
  obtain ⟨T, hTc, hT'⟩ := exists_isTorusFrame_homotopy (F := F) (E := E) H hR hT
  rw [(hT' 0).torusClutchingNumber_eq, (hT' 1).torusClutchingNumber_eq]
  exact relativeClutchingNumber_eq_of_homotopy H hTc

/-! ### Concatenation -/

/-- **Frames over the square with a prescribed bottom and top.** Let `w` be a map of the square
whose top and bottom edges agree, `w (s, 1) = w (s, 0)`, and let `τ` be a continuous frame of `E`
along the bottom edge. Then some continuous frame of `E` along `w` is `τ` on the bottom edge and,
read as points of the total space, on the top edge. -/
theorem exists_frame_bottom_eq_top_eq {w : C(Fin 2 → I, X)} (hT : ∀ s, w ![s, 1] = w ![s, 0])
    {τ : ∀ s : I, F ≃L[ℂ] E (w ![s, 0])}
    (hτ : Continuous fun q : I × F ↦ TotalSpace.mk' F (w ![q.1, 0]) (τ q.1 q.2)) :
    ∃ Ψ : ∀ y, F ≃L[ℂ] E (w y),
      (Continuous fun q : (Fin 2 → I) × F ↦ TotalSpace.mk' F (w q.1) (Ψ q.1 q.2)) ∧
      (∀ s v, TotalSpace.mk' F (w ![s, 0]) (Ψ ![s, 0] v) =
        TotalSpace.mk' F (w ![s, 0]) (τ s v)) ∧
      ∀ s v, TotalSpace.mk' F (w ![s, 1]) (Ψ ![s, 1] v) = TotalSpace.mk' F (w ![s, 0]) (τ s v) := by
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  obtain ⟨Φ, hΦ⟩ := exists_continuous_frame (𝕜 := ℂ) (F := F) (E := E) (map_continuous w)
  have hedge (j : I) :
      Continuous fun q : I × F ↦ TotalSpace.mk' F (w ![q.1, j]) (Φ ![q.1, j] q.2) :=
    hΦ.comp ((by fun_prop : Continuous fun s : I ↦ ![s, j]).prodMap continuous_id)
  -- `Φ ∘ A` is `τ` along the bottom edge, and `Φ ∘ T` on the top edge is `Φ` on the bottom edge.
  obtain ⟨A, hAc, hA⟩ := exists_continuous_transition_of_continuous_frame
    (f := fun s : I ↦ w ![s, 0]) (g := fun s ↦ w ![s, 0]) (fun _ ↦ rfl) (φ := τ)
    (ψ := fun s ↦ Φ ![s, 0]) hτ (hedge 0)
  obtain ⟨T, hTc, hT'⟩ := exists_continuous_transition_of_continuous_frame
    (f := fun s : I ↦ w ![s, 0]) (g := fun s ↦ w ![s, 1]) (fun s ↦ (hT s).symm)
    (φ := fun s ↦ Φ ![s, 0]) (ψ := fun s ↦ Φ ![s, 1]) (hedge 0) (hedge 1)
  -- Paths `P s` of automorphisms from the identity to `T s`, continuous in `s`; the frame is
  -- `Φ ∘ P ∘ A`, which interpolates between `Φ ∘ A` at the bottom and `Φ ∘ T ∘ A` at the top.
  obtain ⟨P, hPc, hP0, hP1⟩ := ContinuousLinearEquiv.exists_continuous_path_refl_family hTc
  refine ⟨fun y ↦ ((A (y 0)).trans (P (y 0) (y 1))).trans (Φ y), ?_, fun s v ↦ ?_,
    fun s v ↦ ?_⟩
  · exact hΦ.comp (continuous_fst.prodMk ((hPc.comp
      (by fun_prop : Continuous fun q : (Fin 2 → I) × F ↦ (q.1 0, q.1 1))).clm_apply
        ((hAc.comp (by fun_prop : Continuous fun q : (Fin 2 → I) × F ↦ q.1 0)).clm_apply
          continuous_snd)))
  · simpa [hP0] using hA s v
  · simpa [hP1] using (hT' s (A s v)).trans (hA s v)

omit [FiniteDimensional ℂ F] [FiberBundle F E] [VectorBundle ℂ F E]
  [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℂ (E x)] in
/-- The frame over the square of the concatenation `w` of two maps of the square, `w₁` with the
second coordinate run at double speed on `t ≤ 1/2` and then `w₂` on `t ≥ 1/2`, glued from frames
`Ψ₁` and `Ψ₂` along them that agree where the top edge of `w₁` meets the bottom edge of `w₂`. -/
private theorem exists_frame_concat {w w₁ w₂ : C(Fin 2 → I, X)}
    (hw₁ : ∀ y : Fin 2 → I, (y 1 : ℝ) ≤ 1 / 2 →
      w y = w₁ ![y 0, projIcc 0 1 zero_le_one (2 * y 1)])
    (hw₂ : ∀ y : Fin 2 → I, 1 / 2 ≤ (y 1 : ℝ) →
      w y = w₂ ![y 0, projIcc 0 1 zero_le_one (2 * y 1 - 1)])
    {Ψ₁ : ∀ y, F ≃L[ℂ] E (w₁ y)} {Ψ₂ : ∀ y, F ≃L[ℂ] E (w₂ y)}
    (hΨ₁c : Continuous fun q : (Fin 2 → I) × F ↦ TotalSpace.mk' F (w₁ q.1) (Ψ₁ q.1 q.2))
    (hΨ₂c : Continuous fun q : (Fin 2 → I) × F ↦ TotalSpace.mk' F (w₂ q.1) (Ψ₂ q.1 q.2))
    (hmid : ∀ s v, TotalSpace.mk' F (w₁ ![s, 1]) (Ψ₁ ![s, 1] v) =
      TotalSpace.mk' F (w₂ ![s, 0]) (Ψ₂ ![s, 0] v)) :
    ∃ Ψ : ∀ y, F ≃L[ℂ] E (w y),
      (Continuous fun q : (Fin 2 → I) × F ↦ TotalSpace.mk' F (w q.1) (Ψ q.1 q.2)) ∧
      (∀ y : Fin 2 → I, (y 1 : ℝ) ≤ 1 / 2 → ∀ v, TotalSpace.mk' F (w y) (Ψ y v) =
        TotalSpace.mk' F (w₁ ![y 0, projIcc 0 1 zero_le_one (2 * y 1)])
          (Ψ₁ ![y 0, projIcc 0 1 zero_le_one (2 * y 1)] v)) ∧
      ∀ y : Fin 2 → I, 1 / 2 ≤ (y 1 : ℝ) → ∀ v, TotalSpace.mk' F (w y) (Ψ y v) =
        TotalSpace.mk' F (w₂ ![y 0, projIcc 0 1 zero_le_one (2 * y 1 - 1)])
          (Ψ₂ ![y 0, projIcc 0 1 zero_le_one (2 * y 1 - 1)] v) := by
  -- The points `a y` and `b y` of the squares of `w₁` and `w₂` that `w` runs through at `y`.
  set a : (Fin 2 → I) → Fin 2 → I := fun y ↦ ![y 0, projIcc 0 1 zero_le_one (2 * y 1)]
  set b : (Fin 2 → I) → Fin 2 → I := fun y ↦ ![y 0, projIcc 0 1 zero_le_one (2 * y 1 - 1)]
  have hmid' (y : Fin 2 → I) (hy : (y 1 : ℝ) = 1 / 2) (v : F) :
      TotalSpace.mk' F (w₁ (a y)) (Ψ₁ (a y) v) = TotalSpace.mk' F (w₂ (b y)) (Ψ₂ (b y) v) := by
    have ha : a y = ![y 0, 1] := by
      simp only [a, hy]
      norm_num
    have hb : b y = ![y 0, 0] := by
      simp only [b, hy]
      norm_num
    rw [ha, hb]
    exact hmid (y 0) v
  let Ψ : ∀ y, F ≃L[ℂ] E (w y) := fun y ↦
    if hy : (y 1 : ℝ) ≤ 1 / 2 then (Ψ₁ (a y)).trans (fiberCast (hw₁ y hy).symm)
    else (Ψ₂ (b y)).trans (fiberCast (hw₂ y (le_of_not_ge hy)).symm)
  have hΨ₁ (y : Fin 2 → I) (hy : (y 1 : ℝ) ≤ 1 / 2) (v : F) :
      TotalSpace.mk' F (w y) (Ψ y v) = TotalSpace.mk' F (w₁ (a y)) (Ψ₁ (a y) v) := by
    simp only [Ψ, dite_eq_left hy, ContinuousLinearEquiv.trans_apply, mk_fiberCast]
  have hΨ₂ (y : Fin 2 → I) (hy : 1 / 2 ≤ (y 1 : ℝ)) (v : F) :
      TotalSpace.mk' F (w y) (Ψ y v) = TotalSpace.mk' F (w₂ (b y)) (Ψ₂ (b y) v) := by
    by_cases hy' : (y 1 : ℝ) ≤ 1 / 2
    · rw [hΨ₁ y hy' v]
      exact hmid' y (le_antisymm hy' hy) v
    · simp only [Ψ, dite_eq_right hy', ContinuousLinearEquiv.trans_apply, mk_fiberCast]
  refine ⟨Ψ, ?_, hΨ₁, hΨ₂⟩
  have h : (fun q : (Fin 2 → I) × F ↦ TotalSpace.mk' F (w q.1) (Ψ q.1 q.2)) = fun q ↦
      if (q.1 1 : ℝ) ≤ 1 / 2 then TotalSpace.mk' F (w₁ (a q.1)) (Ψ₁ (a q.1) q.2)
      else TotalSpace.mk' F (w₂ (b q.1)) (Ψ₂ (b q.1) q.2) := by
    funext q
    split_ifs with hq
    · exact hΨ₁ q.1 hq q.2
    · exact hΨ₂ q.1 (le_of_not_ge hq) q.2
  rw [h]
  exact Continuous.if_le
    (hΨ₁c.comp (((by fun_prop : Continuous a).comp continuous_fst).prodMk continuous_snd))
    (hΨ₂c.comp (((by fun_prop : Continuous b).comp continuous_fst).prodMk continuous_snd))
    (by fun_prop) continuous_const fun q hq ↦ hmid' q.1 hq q.2

/-- The clutching number of a torus `w'` read off a frame `Ψ` of a map `w` of the square that
runs through `w'` along a reparametrization `r` of the second coordinate: if `Ψ` differs across
the vertical edges by `k` and agrees with a frame `Ψ'` along `w'` at the points `(j, r t)` and
`(j, t)` of these edges, and `Ψ'` takes the same values on the top and bottom edges, then `2π`
times the torus clutching number of `w'` is `θ (r 0) - θ (r 1)` for every lift `θ` of `det k`. -/
private theorem torusClutchingNumber_mul_two_pi_eq_of_reparam {w w' : C(Fin 2 → I, X)}
    {Ψ : ∀ y, F ≃L[ℂ] E (w y)} {Ψ' : ∀ y, F ≃L[ℂ] E (w' y)}
    (hΨ' : Continuous fun q : (Fin 2 → I) × F ↦ TotalSpace.mk' F (w' q.1) (Ψ' q.1 q.2))
    (hT : ∀ s v, TotalSpace.mk' F (w' ![s, 1]) (Ψ' ![s, 1] v) =
      TotalSpace.mk' F (w' ![s, 0]) (Ψ' ![s, 0] v))
    {k : I → F ≃L[ℂ] F}
    (hk : ∀ t v, TotalSpace.mk' F (w ![0, t]) (Ψ ![0, t] (k t v)) =
      TotalSpace.mk' F (w ![1, t]) (Ψ ![1, t] v))
    {r : I → I} (hr : Continuous r)
    (hrel : ∀ j t v, TotalSpace.mk' F (w ![j, r t]) (Ψ ![j, r t] v) =
      TotalSpace.mk' F (w' ![j, t]) (Ψ' ![j, t] v))
    {θ : I → ℝ} (hθ : Continuous θ) (hθk : ∀ t, Circle.exp (θ t) = (k t).normalizedDet) :
    (torusClutchingNumber F E w' : ℝ) * (2 * Real.pi) = θ (r 0) - θ (r 1) :=
  torusClutchingNumber_mul_two_pi_eq_of_frame hΨ' (k := fun t ↦ k (r t))
    (fun t v ↦ by rw [← hrel, ← hrel, hk]) hT (hθ.comp hr) fun t ↦ hθk (r t)

/-- The frames of the concatenation `w` of two maps of the torus `w₁` and `w₂` with a common bottom
edge, `w₁` with the second coordinate run at double speed on `t ≤ 1/2` and then `w₂` on
`t ≥ 1/2`: frames `Ψ₁` and `Ψ₂` along `w₁` and `w₂` that take the same values on their top and
bottom edges, and a frame `Ψ` along `w` that takes the same values on its top and bottom edges and
is `Ψ₁` on the half `t ≤ 1/2` and `Ψ₂` on the half `t ≥ 1/2`. -/
private theorem exists_frames_concat {w w₁ w₂ : C(Fin 2 → I, X)}
    (hT₂ : ∀ s, w₂ ![s, 1] = w₂ ![s, 0]) (h₂₁ : ∀ s, w₂ ![s, 0] = w₁ ![s, 0])
    (hw₁ : ∀ y : Fin 2 → I, (y 1 : ℝ) ≤ 1 / 2 →
      w y = w₁ ![y 0, projIcc 0 1 zero_le_one (2 * y 1)])
    (hw₂ : ∀ y : Fin 2 → I, 1 / 2 ≤ (y 1 : ℝ) →
      w y = w₂ ![y 0, projIcc 0 1 zero_le_one (2 * y 1 - 1)]) :
    ∃ (Ψ : ∀ y, F ≃L[ℂ] E (w y)) (Ψ₁ : ∀ y, F ≃L[ℂ] E (w₁ y)) (Ψ₂ : ∀ y, F ≃L[ℂ] E (w₂ y)),
      (Continuous fun q : (Fin 2 → I) × F ↦ TotalSpace.mk' F (w q.1) (Ψ q.1 q.2)) ∧
      (Continuous fun q : (Fin 2 → I) × F ↦ TotalSpace.mk' F (w₁ q.1) (Ψ₁ q.1 q.2)) ∧
      (Continuous fun q : (Fin 2 → I) × F ↦ TotalSpace.mk' F (w₂ q.1) (Ψ₂ q.1 q.2)) ∧
      (∀ s v, TotalSpace.mk' F (w ![s, 1]) (Ψ ![s, 1] v) =
        TotalSpace.mk' F (w ![s, 0]) (Ψ ![s, 0] v)) ∧
      (∀ s v, TotalSpace.mk' F (w₁ ![s, 1]) (Ψ₁ ![s, 1] v) =
        TotalSpace.mk' F (w₁ ![s, 0]) (Ψ₁ ![s, 0] v)) ∧
      (∀ s v, TotalSpace.mk' F (w₂ ![s, 1]) (Ψ₂ ![s, 1] v) =
        TotalSpace.mk' F (w₂ ![s, 0]) (Ψ₂ ![s, 0] v)) ∧
      (∀ y : Fin 2 → I, (y 1 : ℝ) ≤ 1 / 2 → ∀ v, TotalSpace.mk' F (w y) (Ψ y v) =
        TotalSpace.mk' F (w₁ ![y 0, projIcc 0 1 zero_le_one (2 * y 1)])
          (Ψ₁ ![y 0, projIcc 0 1 zero_le_one (2 * y 1)] v)) ∧
      ∀ y : Fin 2 → I, 1 / 2 ≤ (y 1 : ℝ) → ∀ v, TotalSpace.mk' F (w y) (Ψ y v) =
        TotalSpace.mk' F (w₂ ![y 0, projIcc 0 1 zero_le_one (2 * y 1 - 1)])
          (Ψ₂ ![y 0, projIcc 0 1 zero_le_one (2 * y 1 - 1)] v) := by
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  -- The middle line of `w` is both the top edge of `w₁` and the bottom edge of `w₂`, so the top
  -- and bottom edges of `w₁` agree.
  have hT₁ (s : I) : w₁ ![s, 1] = w₁ ![s, 0] := by
    obtain ⟨m, hm⟩ : ∃ m : I, (m : ℝ) = 1 / 2 := ⟨⟨1 / 2, by norm_num, by norm_num⟩, rfl⟩
    have e₁ : projIcc (0 : ℝ) 1 zero_le_one (2 * m) = 1 := Subtype.ext (by rw [hm]; norm_num)
    have e₀ : projIcc (0 : ℝ) 1 zero_le_one (2 * m - 1) = 0 :=
      Subtype.ext (by rw [hm]; norm_num)
    have h₁ := hw₁ ![s, m] hm.le
    have h₂ := hw₂ ![s, m] hm.ge
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, e₁] at h₁
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, e₀] at h₂
    exact h₁.symm.trans (h₂.trans (h₂₁ s))
  -- A frame `τ` along the common bottom edge, frames `Ψ₁` and `Ψ₂` over the squares of `w₁` and
  -- `w₂` that are `τ` on their bottom and top edges, and the frame `Ψ` along `w` glued from them.
  obtain ⟨τ, hτ⟩ := exists_continuous_frame (𝕜 := ℂ) (F := F) (E := E)
    (f := fun s : I ↦ w₁ ![s, 0]) (by fun_prop)
  obtain ⟨Ψ₁, hΨ₁c, hΨ₁B, hΨ₁T⟩ := exists_frame_bottom_eq_top_eq hT₁ hτ
  obtain ⟨Ψ₂, hΨ₂c, hΨ₂B, hΨ₂T⟩ := exists_frame_bottom_eq_top_eq (w := w₂) hT₂
    (τ := fun s ↦ (τ s).trans (fiberCast (h₂₁ s).symm))
    (hτ.congr fun q ↦ by simp [mk_fiberCast])
  obtain ⟨Ψ, hΨc, hΨ₁, hΨ₂⟩ := exists_frame_concat hw₁ hw₂ hΨ₁c hΨ₂c fun s v ↦ by
    rw [hΨ₁T, hΨ₂B]
    simp [mk_fiberCast]
  refine ⟨Ψ, Ψ₁, Ψ₂, hΨc, hΨ₁c, hΨ₂c, fun s v ↦ ?_, fun s v ↦ (hΨ₁T s v).trans (hΨ₁B s v).symm,
    fun s v ↦ (hΨ₂T s v).trans (hΨ₂B s v).symm, hΨ₁, hΨ₂⟩
  -- On the top edge `Ψ` is `Ψ₂` on its top edge, on the bottom edge `Ψ₁` on its bottom edge, and
  -- both are `τ` there.
  rw [hΨ₂ _ (by norm_num), hΨ₁ _ (by norm_num), totalSpaceMk_congr Ψ₂ (y' := ![s, 1]) (by norm_num),
    totalSpaceMk_congr Ψ₁ (y' := ![s, 0]) (by norm_num), hΨ₂T, hΨ₁B]
  simp [mk_fiberCast]

/-- **Additivity under concatenation.** Let `w₁` and `w₂` be maps of the torus with the same bottom
edge, `w₂ (s, 0) = w₁ (s, 0)`, and let `w` run through `w₁` and then `w₂` in the second coordinate,
each at double speed: `w (s, t) = w₁ (s, 2t)` for `t ≤ 1/2` and `w (s, t) = w₂ (s, 2t - 1)` for
`t ≥ 1/2`. Then the torus clutching number of `w` is the sum of those of `w₁` and `w₂`. -/
theorem torusClutchingNumber_eq_add {w w₁ w₂ : C(Fin 2 → I, X)}
    (hR₁ : ∀ t, w₁ ![1, t] = w₁ ![0, t]) (hR₂ : ∀ t, w₂ ![1, t] = w₂ ![0, t])
    (hT₂ : ∀ s, w₂ ![s, 1] = w₂ ![s, 0]) (h₂₁ : ∀ s, w₂ ![s, 0] = w₁ ![s, 0])
    (hw₁ : ∀ y : Fin 2 → I, (y 1 : ℝ) ≤ 1 / 2 →
      w y = w₁ ![y 0, projIcc 0 1 zero_le_one (2 * y 1)])
    (hw₂ : ∀ y : Fin 2 → I, 1 / 2 ≤ (y 1 : ℝ) →
      w y = w₂ ![y 0, projIcc 0 1 zero_le_one (2 * y 1 - 1)]) :
    torusClutchingNumber F E w = torusClutchingNumber F E w₁ + torusClutchingNumber F E w₂ := by
  obtain ⟨Ψ, Ψ₁, Ψ₂, hΨc, hΨ₁c, hΨ₂c, hΨT, hΨ₁T, hΨ₂T, hΨ₁, hΨ₂⟩ :=
    exists_frames_concat (F := F) (E := E) hT₂ h₂₁ hw₁ hw₂
  -- `Ψ` differs across the vertical edges of `w` by `k`, with a lift `θ` of `det k`.
  have hR (t : I) : w ![1, t] = w ![0, t] := by
    rcases le_total (t : ℝ) (1 / 2) with ht | ht
    · rw [hw₁ _ ht, hw₁ _ ht]
      exact hR₁ _
    · rw [hw₂ _ ht, hw₂ _ ht]
      exact hR₂ _
  have hedge (j : I) :
      Continuous fun q : I × F ↦ TotalSpace.mk' F (w ![j, q.1]) (Ψ ![j, q.1] q.2) :=
    hΨc.comp ((by fun_prop : Continuous fun t : I ↦ ![j, t]).prodMap continuous_id)
  obtain ⟨k, hkc, hk⟩ := exists_continuous_transition_of_continuous_frame
    (f := fun t : I ↦ w ![1, t]) (g := fun t ↦ w ![0, t]) hR (φ := fun t ↦ Ψ ![1, t])
    (ψ := fun t ↦ Ψ ![0, t]) (hedge 1) (hedge 0)
  obtain ⟨θ, hθ⟩ :=
    Circle.exists_lift (⟨⟨fun t ↦ (k t).normalizedDet, hkc.normalizedDet⟩, rfl, rfl⟩ : Path _ _)
  have hθ' (t : I) : Circle.exp (θ t) = (k t).normalizedDet := hθ t
  have hw := torusClutchingNumber_mul_two_pi_eq_of_frame hΨc (k := k)
    (fun t v ↦ (hk t v).symm) hΨT θ.continuous hθ'
  -- `w` runs through `w₁ (·, t)` at time `t / 2` and through `w₂ (·, t)` at time `(1 + t) / 2`.
  have hh₁ (t : I) : ((projIcc 0 1 zero_le_one ((t : ℝ) / 2) : I) : ℝ) = t / 2 :=
    congrArg Subtype.val (projIcc_of_mem _
      ⟨by linarith [unitInterval.nonneg t], by linarith [unitInterval.le_one t]⟩)
  have hh₂ (t : I) : ((projIcc 0 1 zero_le_one ((1 + t : ℝ) / 2) : I) : ℝ) = (1 + t) / 2 :=
    congrArg Subtype.val (projIcc_of_mem _
      ⟨by linarith [unitInterval.nonneg t], by linarith [unitInterval.le_one t]⟩)
  have hw₁' := torusClutchingNumber_mul_two_pi_eq_of_reparam hΨ₁c hΨ₁T hk
    (r := fun t ↦ projIcc 0 1 zero_le_one ((t : ℝ) / 2)) (by fun_prop) (fun j t v ↦ by
      rw [hΨ₁ _ (by simp [hh₁]; linarith [unitInterval.le_one t])]
      exact congrArg (fun y ↦ TotalSpace.mk' F (w₁ y) (Ψ₁ y v)) (by simp [hh₁, mul_div_cancel₀]))
    θ.continuous hθ'
  have hr₂ (t : I) :
      projIcc 0 1 zero_le_one (2 * (projIcc 0 1 zero_le_one ((1 + t : ℝ) / 2) : ℝ) - 1) = t := by
    rw [hh₂, show 2 * ((1 + (t : ℝ)) / 2) - 1 = t by ring, projIcc_val]
  have hw₂' := torusClutchingNumber_mul_two_pi_eq_of_reparam hΨ₂c hΨ₂T hk
    (r := fun t ↦ projIcc 0 1 zero_le_one ((1 + t : ℝ) / 2)) (by fun_prop) (fun j t v ↦ by
      rw [hΨ₂ _ (by simp [hh₂]; linarith [unitInterval.nonneg t])]
      exact congrArg (fun s ↦ TotalSpace.mk' F (w₂ ![j, s]) (Ψ₂ ![j, s] v)) (hr₂ t))
    θ.continuous hθ'
  -- The three lifts telescope: the times are `0`, `1/2` and `1`.
  have e₀ : projIcc 0 1 zero_le_one (((0 : I) : ℝ) / 2) = 0 := Subtype.ext (by norm_num)
  have e₁ : projIcc 0 1 zero_le_one (((1 : I) : ℝ) / 2) =
      projIcc 0 1 zero_le_one ((1 + ((0 : I) : ℝ)) / 2) := congrArg _ (by norm_num)
  have e₂ : projIcc 0 1 zero_le_one ((1 + ((1 : I) : ℝ)) / 2) = 1 := Subtype.ext (by norm_num)
  have h : (torusClutchingNumber F E w : ℝ) =
      torusClutchingNumber F E w₁ + torusClutchingNumber F E w₂ := by
    refine mul_right_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) ?_
    rw [hw, add_mul, hw₁', hw₂', e₀, e₁, e₂]
    ring
  exact_mod_cast h

/-- **Comparison with spheres.** A sphere `p` based at `x`, which sends the boundary of the square
to `x`, is a map of the torus, and its torus clutching number is its clutching number: the frame of
a trivialization of `E` near `x` is a torus frame along `p`. -/
theorem torusClutchingNumber_eq_clutchingNumber {x : X} (p : Ω^ (Fin 2) X x) :
    torusClutchingNumber F E p.val = clutchingNumber F E p := by
  classical
  set e := trivializationAt F E x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt F E x
  obtain ⟨φ, -⟩ := exists_continuous_frame (𝕜 := ℂ) (F := F) (E := E) (map_continuous p)
  -- The frame of `e`, where it is defined.
  let τ (y : Fin 2 → I) : F ≃L[ℂ] E (p y) :=
    if hy : p y ∈ e.baseSet then (e.continuousLinearEquivAt ℂ (p y) hy).symm else φ y
  have hτ (y : Fin 2 → I) (hy : y ∈ Cube.boundary (Fin 2)) (v : F) :
      TotalSpace.mk' F (p y) (τ y v) = e.toOpenPartialHomeomorph.symm (x, v) := by
    have hpy : p y = x := GenLoop.boundary p y hy
    have hy' : p y ∈ e.baseSet := mem_of_eq_of_mem hpy hx
    simp only [τ, dite_eq_left hy', Trivialization.symm_continuousLinearEquivAt_eq,
      Trivialization.symmL_apply e hy']
    refine (e.mk_symm hy' v).trans ?_
    rw [hpy]
  have hR (t : I) : ![(1 : I), t] ∈ Cube.boundary (Fin 2) := ⟨0, Or.inr rfl⟩
  have hL (t : I) : ![(0 : I), t] ∈ Cube.boundary (Fin 2) := ⟨0, Or.inl rfl⟩
  have hTop (s : I) : ![s, (1 : I)] ∈ Cube.boundary (Fin 2) := ⟨1, Or.inr rfl⟩
  have hBot (s : I) : ![s, (0 : I)] ∈ Cube.boundary (Fin 2) := ⟨1, Or.inl rfl⟩
  have hframe : IsTorusFrame p.val τ :=
    { continuousOn := by
        refine (e.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
          (continuous_const.prodMk continuous_snd)
            fun q ↦ e.mem_target.2 hx).continuousOn.congr fun q hq ↦ ?_
        exact hτ q.1 hq.1 q.2
      right_eq_left := fun t v ↦ (hτ _ (hR t) v).trans (hτ _ (hL t) v).symm
      top_eq_bottom := fun s v ↦ (hτ _ (hTop s) v).trans (hτ _ (hBot s) v).symm }
  rw [hframe.torusClutchingNumber_eq]
  refine (clutchingNumber_eq_relativeClutchingNumber p e hx fun y hy v ↦ ?_).symm
  rw [hτ y hy v]
  exact congrArg Prod.snd (e.apply_symm_apply' hx)

/-! ### Bundle maps -/

section Map

variable {Y : Type*} [TopologicalSpace Y]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F']
  {E' : Y → Type*} [∀ y, AddCommGroup (E' y)] [∀ y, Module ℂ (E' y)]
  [∀ y, TopologicalSpace (E' y)] [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E']
  [VectorBundle ℂ F' E'] [∀ y, IsTopologicalAddGroup (E' y)] [∀ y, ContinuousSMul ℂ (E' y)]

omit [FiniteDimensional ℂ F] [FiberBundle F E] [VectorBundle ℂ F E]
  [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℂ (E x)] [FiniteDimensional ℂ F']
  [FiberBundle F' E'] [VectorBundle ℂ F' E'] [∀ y, IsTopologicalAddGroup (E' y)]
  [∀ y, ContinuousSMul ℂ (E' y)] in
/-- **Bundle maps carry torus frames to torus frames.** Let `Φ x : E x ≃ E' (f x)` be
`σ₁₂`-semilinear isomorphisms covering a continuous map `f : X → Y`, continuous as a map of total
spaces, for instance complex-linear or conjugate-linear ones, and let `K : F ≃ F'` be a
`σ₁₂`-semilinear isomorphism of the model fibres. If `τ` is a torus
frame along `u`, then `Φ ∘ τ ∘ K⁻¹` is a torus frame along `f ∘ u`. -/
theorem IsTorusFrame.map {σ₁₂ σ₂₁ : ℂ →+* ℂ} [RingHomInvPair σ₁₂ σ₂₁] [RingHomInvPair σ₂₁ σ₁₂]
    {f : C(X, Y)} {Φ : ∀ x, E x ≃SL[σ₁₂] E' (f x)}
    (hΦ : Continuous fun v : TotalSpace F E ↦ TotalSpace.mk' F' (f v.proj) (Φ v.proj v.snd))
    (K : F ≃SL[σ₁₂] F') {u : C(Fin 2 → I, X)} {τ : ∀ y, F ≃L[ℂ] E (u y)}
    (hτ : IsTorusFrame u τ) :
    IsTorusFrame (f.comp u) fun y ↦ (K.symm.trans (τ y)).trans (Φ (u y)) where
  continuousOn := hΦ.comp_continuousOn (hτ.continuousOn.comp
    (continuousOn_fst.prodMk (K.symm.continuous.comp continuous_snd).continuousOn)
      fun q (hq : q ∈ Cube.boundary (Fin 2) ×ˢ univ) ↦ ⟨hq.1, mem_univ _⟩)
  right_eq_left t v := congrArg
    (fun w : TotalSpace F E ↦ TotalSpace.mk' F' (f w.proj) (Φ w.proj w.snd))
      (hτ.right_eq_left t (K.symm v))
  top_eq_bottom s v := congrArg
    (fun w : TotalSpace F E ↦ TotalSpace.mk' F' (f w.proj) (Φ w.proj w.snd))
      (hτ.top_eq_bottom s (K.symm v))

/-- **Complex-linear bundle maps preserve torus clutching numbers.** Let `Φ x : E x ≃ E' (f x)` be
complex-linear isomorphisms covering a continuous map `f : X → Y`, continuous as a map of total
spaces. The torus clutching number of `E'` on `f ∘ u` is that of `E` on `u`, for every map `u` of
the square which agrees on opposite edges whenever `f ∘ u` does, for instance a map of the torus,
or any `u` when `f` is injective. The model fibres `F` and `F'` may differ. -/
theorem torusClutchingNumber_map_of_continuousLinearEquiv (f : C(X, Y))
    (Φ : ∀ x, E x ≃L[ℂ] E' (f x))
    (hΦ : Continuous fun v : TotalSpace F E ↦ TotalSpace.mk' F' (f v.proj) (Φ v.proj v.snd))
    (u : C(Fin 2 → I, X))
    (hu : ((∀ t, f (u ![1, t]) = f (u ![0, t])) ∧ ∀ s, f (u ![s, 1]) = f (u ![s, 0])) →
      (∀ t, u ![1, t] = u ![0, t]) ∧ ∀ s, u ![s, 1] = u ![s, 0]) :
    torusClutchingNumber F' E' (f.comp u) = torusClutchingNumber F E u := by
  by_cases hfu : (∀ t, f (u ![1, t]) = f (u ![0, t])) ∧ ∀ s, f (u ![s, 1]) = f (u ![s, 0])
  swap
  · rw [torusClutchingNumber_eq_zero_of_not_periodic (u := f.comp u) hfu,
      torusClutchingNumber_eq_zero_of_not_periodic fun h ↦
        hfu ⟨fun t ↦ congrArg f (h.1 t), fun s ↦ congrArg f (h.2 s)⟩]
  obtain ⟨hR, hT⟩ := hu hfu
  obtain ⟨τ, hτ⟩ := exists_isTorusFrame (F := F) (E := E) u hR hT
  -- The model fibres are identified through `τ` and `Φ` at a point and a trivialization of `E'`.
  let L : F ≃L[ℂ] F' := ((τ 0).trans (Φ (u 0))).trans
    ((trivializationAt F' E' (f (u 0))).continuousLinearEquivAt ℂ (f (u 0))
      (mem_baseSet_trivializationAt F' E' (f (u 0))))
  rw [(hτ.map hΦ L).torusClutchingNumber_eq, hτ.torusClutchingNumber_eq]
  exact relativeClutchingNumber_map_of_continuousLinearEquiv f Φ hΦ L u τ

/-- **Conjugate-linear bundle maps reverse torus clutching numbers.** Let `Φ x : E x ≃ E' (f x)` be
conjugate-linear isomorphisms covering a continuous map `f : X → Y`, continuous as a map of total
spaces. The torus clutching number of `E'` on `f ∘ u` is the negative of that of `E` on `u`, for
every map `u` of the square which agrees on opposite edges whenever `f ∘ u` does, for instance a
map of the torus, or any `u` when `f` is injective. The model fibres `F` and `F'` may differ. -/
theorem torusClutchingNumber_map_of_conjugateLinear (f : C(X, Y))
    (Φ : ∀ x, E x ≃L⋆[ℂ] E' (f x))
    (hΦ : Continuous fun v : TotalSpace F E ↦ TotalSpace.mk' F' (f v.proj) (Φ v.proj v.snd))
    (u : C(Fin 2 → I, X))
    (hu : ((∀ t, f (u ![1, t]) = f (u ![0, t])) ∧ ∀ s, f (u ![s, 1]) = f (u ![s, 0])) →
      (∀ t, u ![1, t] = u ![0, t]) ∧ ∀ s, u ![s, 1] = u ![s, 0]) :
    torusClutchingNumber F' E' (f.comp u) = -torusClutchingNumber F E u := by
  by_cases hfu : (∀ t, f (u ![1, t]) = f (u ![0, t])) ∧ ∀ s, f (u ![s, 1]) = f (u ![s, 0])
  swap
  · rw [torusClutchingNumber_eq_zero_of_not_periodic (u := f.comp u) hfu,
      torusClutchingNumber_eq_zero_of_not_periodic fun h ↦
        hfu ⟨fun t ↦ congrArg f (h.1 t), fun s ↦ congrArg f (h.2 s)⟩, neg_zero]
  obtain ⟨hR, hT⟩ := hu hfu
  obtain ⟨τ, hτ⟩ := exists_isTorusFrame (F := F) (E := E) u hR hT
  -- The conjugate-linear isomorphism of the model fibres induced by `τ` and `Φ` at a point.
  let K : F ≃L⋆[ℂ] F' := ((τ 0).trans (Φ (u 0))).trans
    ((trivializationAt F' E' (f (u 0))).continuousLinearEquivAt ℂ (f (u 0))
      (mem_baseSet_trivializationAt F' E' (f (u 0))))
  rw [(hτ.map hΦ K).torusClutchingNumber_eq, hτ.torusClutchingNumber_eq]
  exact relativeClutchingNumber_map_of_conjugateLinear f Φ hΦ K u τ

end Map

section Iso

variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F']
  {E' : X → Type*} [∀ x, AddCommGroup (E' x)] [∀ x, Module ℂ (E' x)]
  [∀ x, TopologicalSpace (E' x)] [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E']
  [VectorBundle ℂ F' E'] [∀ x, IsTopologicalAddGroup (E' x)] [∀ x, ContinuousSMul ℂ (E' x)]

/-- **Isomorphic complex vector bundles have the same torus clutching numbers**, on every map `u` of
the square. The model fibres `F` and `F'` may differ. -/
theorem torusClutchingNumber_eq_of_continuousLinearEquiv (Φ : ∀ x, E x ≃L[ℂ] E' x)
    (hΦ : Continuous fun v : TotalSpace F E ↦ TotalSpace.mk' F' v.proj (Φ v.proj v.snd))
    (u : C(Fin 2 → I, X)) : torusClutchingNumber F' E' u = torusClutchingNumber F E u := by
  simpa using torusClutchingNumber_map_of_continuousLinearEquiv (ContinuousMap.id X) Φ hΦ u id

/-- **Conjugate complex vector bundles have opposite torus clutching numbers**, on every map `u` of
the square. The model fibres `F` and `F'` may differ. -/
theorem torusClutchingNumber_eq_neg_of_conjugateLinear (Φ : ∀ x, E x ≃L⋆[ℂ] E' x)
    (hΦ : Continuous fun v : TotalSpace F E ↦ TotalSpace.mk' F' v.proj (Φ v.proj v.snd))
    (u : C(Fin 2 → I, X)) : torusClutchingNumber F' E' u = -torusClutchingNumber F E u := by
  simpa using torusClutchingNumber_map_of_conjugateLinear (ContinuousMap.id X) Φ hΦ u id

end Iso

/-- **A real structure kills torus clutching numbers.** If `E` has a real structure, a family of
conjugate-linear automorphisms `κ x` of the fibres that is continuous on the total space, then its
torus clutching number vanishes on every map of the square. -/
theorem torusClutchingNumber_eq_zero_of_conjugateLinear (κ : ∀ x, E x ≃L⋆[ℂ] E x)
    (hκ : Continuous fun v : TotalSpace F E ↦ TotalSpace.mk' F v.proj (κ v.proj v.snd))
    (u : C(Fin 2 → I, X)) : torusClutchingNumber F E u = 0 := by
  have h := torusClutchingNumber_eq_neg_of_conjugateLinear κ hκ u
  omega

end TauCeti
