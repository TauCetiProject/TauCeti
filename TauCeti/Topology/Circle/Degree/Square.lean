/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Basic
public import TauCeti.Topology.Circle.Degree
public import TauCeti.Topology.Circle.FreeLoop
public import TauCeti.Topology.Circle.Normalize
public import TauCeti.Topology.Homotopy.Cube.Basic
public import TauCeti.Topology.Homotopy.Cube.Radius

import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Topology.Circle.Lift

/-!
# The degree of a circle-valued map around the boundary of the square

Let `Γ` be a map from the square `I^(Fin 2)` to the unit circle that is continuous on the boundary
`∂I² = Cube.boundary (Fin 2)`. Running once counterclockwise around the boundary, starting from
the corner `(0, 0)` (`TauCeti.squareBoundaryLoop`), turns `Γ` into a loop in the circle. Its
degree is `TauCeti.squareBoundaryDegree Γ`. When the square is the sphere `I² / ∂I²` underlying
the second homotopy group, this is the winding number of a clutching function along the boundary
of the disc, which is how the first Chern number of a complex vector bundle over a sphere is read
off.

The degree only sees `Γ` on the boundary (`TauCeti.squareBoundaryDegree_congr`), and it has the
laws of a winding number:

* **products:** for `Γ` and `Γ'` continuous on the boundary,
  `deg (Γ * Γ') = deg Γ + deg Γ'` (`TauCeti.squareBoundaryDegree_mul`), and hence
  `deg (Γ ^ n) = n deg Γ` (`TauCeti.squareBoundaryDegree_pow`);
* **inverses:** `deg Γ⁻¹ = -deg Γ` (`TauCeti.squareBoundaryDegree_inv`), and hence
  `deg (Γ ^ k) = k deg Γ` for an integer `k` (`TauCeti.squareBoundaryDegree_zpow`);
* **composition with circle maps:** for a continuous `g : S¹ → S¹`,
  `deg (g ∘ Γ) = deg g · deg Γ` (`TauCeti.squareBoundaryDegree_comp`), since degrees of circle
  maps multiply under composition (`ContinuousMap.circleDegree_comp`);
* **maps defined on the whole square:** if `Γ` is continuous on all of `I²`, its boundary loop is
  null-homotopic, so `deg Γ = 0` (`TauCeti.squareBoundaryDegree_eq_zero_of_continuous`), and
  multiplying any map by `Γ` does not change its degree
  (`TauCeti.squareBoundaryDegree_mul_of_continuous`);
* **homotopy:** a family `H (τ, ·)`, `τ ∈ I`, continuous on `I × ∂I²`, has constant degree
  (`TauCeti.squareBoundaryDegree_eq_of_homotopy`);
* **transposition:** the transposition `(s, t) ↦ (t, s)` of the square
  (`TauCeti.SingularCube.squareSwap`) runs the boundary clockwise, so
  `deg (Γ ∘ swap) = -deg Γ` (`TauCeti.squareBoundaryDegree_comp_squareSwap`);
* **reflection:** the reflection `(s, t) ↦ (1 - s, t)` of the square
  (`TauCeti.SingularCube.squareReflect`) also runs the boundary clockwise, so
  `deg (Γ ∘ reflect) = -deg Γ` (`TauCeti.squareBoundaryDegree_comp_squareReflect`);
* **subdivision:** if `Γ` is also continuous on the vertical segment `s = 1/2`, the degree of `Γ`
  is the sum of the degrees of its two halves, read through the affine maps
  `TauCeti.cubeLeftHalf 0` and `TauCeti.cubeRightHalf 0` of `I²` onto `s ≤ 1/2` and `s ≥ 1/2`
  (`TauCeti.squareBoundaryDegree_eq_add`). This is the subdivision along the first coordinate
  that Mathlib uses to multiply classes of `π₂` (`GenLoop.transAt 0`).

The proofs read the degree as the sum of the angles swept along the four edges
(`Circle.angleChange`): the shared edge `s = 1/2` of the two halves is run once in each
direction and cancels.

The basic map of nonzero degree is the direction `TauCeti.squareCenterDirection` of a point from
the centre of the square, the point `c / ‖c‖` of the circle for its offset
`c = (s - 1/2) + (t - 1/2) i` from the centre (`TauCeti.squareCenterOffset`). Its degree is `1`
(`TauCeti.squareBoundaryDegree_squareCenterDirection`): along each edge the direction sweeps a
quarter turn, as the arguments of the corners `(±1 ± i) / 2` show.

## Main definitions

* `TauCeti.squareBoundaryLoop`: the boundary of the square as a loop based at `(0, 0)`.
* `TauCeti.squareBoundaryDegree`: the degree of a circle-valued map around the boundary.
* `TauCeti.squareCenterOffset`, `TauCeti.squareCenterDirection`: the offset of a point of the
  square from the centre, as a complex number, and its direction.
* `TauCeti.squareOfOffset`: the point of the square with a given offset from the centre.

## Main results

* `TauCeti.continuousOn_boundary_of_edges`: a map on `P × I²` continuous on each closed edge of
  the square is continuous on `P × ∂I²`.
* `TauCeti.continuousOn_boundary_of_continuous_edges`: a map on the square whose restrictions
  `s ↦ (s, 0)`, `t ↦ (0, t)`, `t ↦ (1, t)` and `s ↦ (s, 1)` to the edges are continuous is
  continuous on `∂I²`.
* `TauCeti.exists_continuousOn_boundary_of_edges`: functions continuous on the four edges of the
  square and agreeing at the corners glue to a function continuous on `∂I²`.
* `TauCeti.squareBoundaryDegree_eq_degree`: the degree is that of the loop `Γ ∘ ∂I²`.
* `TauCeti.squareBoundaryDegree_mul_two_pi_eq_sweptAngle`: `2π` times the degree from the angles
  swept along the four edges.
* `TauCeti.squareBoundaryDegree_congr`, `TauCeti.squareBoundaryDegree_mul`,
  `TauCeti.squareBoundaryDegree_pow`, `TauCeti.squareBoundaryDegree_inv`,
  `TauCeti.squareBoundaryDegree_zpow`, `TauCeti.squareBoundaryDegree_comp`,
  `TauCeti.squareBoundaryDegree_eq_zero_of_continuous`,
  `TauCeti.squareBoundaryDegree_mul_of_continuous`,
  `TauCeti.squareBoundaryDegree_eq_of_homotopy`, `TauCeti.squareBoundaryDegree_comp_squareSwap`,
  `TauCeti.squareBoundaryDegree_comp_squareReflect`,
  `TauCeti.squareBoundaryDegree_eq_add`: the laws above.
* `TauCeti.SingularCube.squareSwap_mem_boundary`: the transposition `(s, t) ↦ (t, s)` of the
  square preserves its boundary.
* `TauCeti.SingularCube.squareReflect_mem_boundary`: so does the reflection `(s, t) ↦ (1 - s, t)`.
* `TauCeti.mapsTo_cubeLeftHalf`, `TauCeti.mapsTo_cubeRightHalf`: the affine maps onto the two
  halves send the boundary of the square into the boundary and the segment `s = 1/2`.
* `TauCeti.squareBoundaryDegree_mul_two_pi_eq`: the degree read from continuous lifts of `Γ`
  along the four edges.
* `TauCeti.squareBoundaryDegree_mul_two_pi_eq_of_edges`: a map constant on three edges and
  equal to `g` on the fourth has the winding of `g` as its degree.
* `TauCeti.squareBoundaryDegree_eq_zero_of_periodic`: a map that agrees on opposite edges, so
  that it factors through the torus, has degree `0`.
* `TauCeti.squareBoundaryDegree_mul_two_pi_eq_sweptAngle_sub`: a map that agrees on the top and
  bottom edges has the angle swept along the right edge minus that along the left edge as `2π`
  times its degree.
* `TauCeti.squareBoundaryDegree_squareCenterDirection`: the direction from the centre has
  degree `1`.

## References

* A. Hatcher, *Vector Bundles and K-Theory*, Section 1.2 (clutching functions and the winding
  number of a map from the boundary of a disc to the circle).
-/

public section

noncomputable section

open Set Function
open scoped unitInterval Topology.Homotopy

namespace TauCeti

/-! ### The boundary loop -/

/-- The bottom edge `s ↦ (s, 0)` of the square. -/
private def squareBottom : Path (![0, 0] : Fin 2 → I) ![1, 0] where
  toFun s := ![s, 0]
  continuous_toFun := by fun_prop
  source' := rfl
  target' := rfl

/-- The right edge `t ↦ (1, t)` of the square. -/
private def squareRight : Path (![1, 0] : Fin 2 → I) ![1, 1] where
  toFun t := ![1, t]
  continuous_toFun := by fun_prop
  source' := rfl
  target' := rfl

/-- The top edge `s ↦ (s, 1)` of the square. -/
private def squareTop : Path (![0, 1] : Fin 2 → I) ![1, 1] where
  toFun s := ![s, 1]
  continuous_toFun := by fun_prop
  source' := rfl
  target' := rfl

/-- The left edge `t ↦ (0, t)` of the square. -/
private def squareLeft : Path (![0, 0] : Fin 2 → I) ![0, 1] where
  toFun t := ![0, t]
  continuous_toFun := by fun_prop
  source' := rfl
  target' := rfl

private theorem range_squareBottom : range squareBottom ⊆ Cube.boundary (Fin 2) := by
  rintro _ ⟨s, rfl⟩
  exact ⟨1, Or.inl rfl⟩

private theorem range_squareRight : range squareRight ⊆ Cube.boundary (Fin 2) := by
  rintro _ ⟨t, rfl⟩
  exact ⟨0, Or.inr rfl⟩

private theorem range_squareTop : range squareTop ⊆ Cube.boundary (Fin 2) := by
  rintro _ ⟨s, rfl⟩
  exact ⟨1, Or.inr rfl⟩

private theorem range_squareLeft : range squareLeft ⊆ Cube.boundary (Fin 2) := by
  rintro _ ⟨t, rfl⟩
  exact ⟨0, Or.inl rfl⟩

/-- The boundary of the square `I^(Fin 2)` as a loop based at the corner `(0, 0)`, run once
counterclockwise: along the bottom edge, up the right edge, back along the top edge and down the
left edge. -/
def squareBoundaryLoop : Path (![0, 0] : Fin 2 → I) ![0, 0] :=
  squareBottom.trans (squareRight.trans (squareTop.symm.trans squareLeft.symm))

/-- The boundary loop of the square runs in the boundary of the square. -/
theorem range_squareBoundaryLoop_subset : range squareBoundaryLoop ⊆ Cube.boundary (Fin 2) := by
  simp only [squareBoundaryLoop, Path.trans_range, Path.symm_range, union_subset_iff]
  exact ⟨range_squareBottom, range_squareRight, range_squareTop, range_squareLeft⟩

/-- **Continuity along the boundary, edge by edge.** A map on `P × I²`, for a parameter space `P`,
that is continuous on each of the four closed edges `y₁ = 0`, `y₀ = 0`, `y₀ = 1` and `y₁ = 1` of
the square is continuous on `P × ∂I²`. -/
theorem continuousOn_boundary_of_edges {P Z : Type*} [TopologicalSpace P] [TopologicalSpace Z]
    {g : P × (Fin 2 → I) → Z} (hB : ContinuousOn g {q | q.2 1 = 0})
    (hL : ContinuousOn g {q | q.2 0 = 0}) (hR : ContinuousOn g {q | q.2 0 = 1})
    (hT : ContinuousOn g {q | q.2 1 = 1}) : ContinuousOn g (univ ×ˢ Cube.boundary (Fin 2)) := by
  have hclosed (i : Fin 2) (c : I) : IsClosed {q : P × (Fin 2 → I) | q.2 i = c} :=
    isClosed_eq (by fun_prop) continuous_const
  have hBL := hB.union_of_isClosed hL (hclosed 1 0) (hclosed 0 0)
  have hBLR := hBL.union_of_isClosed hR ((hclosed 1 0).union (hclosed 0 0)) (hclosed 0 1)
  refine ContinuousOn.mono (hBLR.union_of_isClosed hT
    (((hclosed 1 0).union (hclosed 0 0)).union (hclosed 0 1)) (hclosed 1 1)) ?_
  rintro q ⟨-, i, hi⟩
  fin_cases i <;> rcases hi with hi | hi <;> simp_all

/-- **Continuity along the boundary from the four edge paths.** A map on the square whose
restrictions to the bottom edge `s ↦ (s, 0)`, the left edge `t ↦ (0, t)`, the right edge
`t ↦ (1, t)` and the top edge `s ↦ (s, 1)` are continuous is continuous on the boundary `∂I²`. -/
theorem continuousOn_boundary_of_continuous_edges {Z : Type*} [TopologicalSpace Z]
    {f : (Fin 2 → I) → Z} (hB : Continuous fun s ↦ f ![s, 0]) (hL : Continuous fun t ↦ f ![0, t])
    (hR : Continuous fun t ↦ f ![1, t]) (hT : Continuous fun s ↦ f ![s, 1]) :
    ContinuousOn f (Cube.boundary (Fin 2)) := by
  have h0 : Continuous fun q : Unit × (Fin 2 → I) ↦ q.2 0 := by fun_prop
  have h1 : Continuous fun q : Unit × (Fin 2 → I) ↦ q.2 1 := by fun_prop
  have hy (y : Fin 2 → I) : f y = f ![y 0, y 1] := congrArg f (List.ofFn_injective rfl)
  have hfc := continuousOn_boundary_of_edges (P := Unit) (g := fun q ↦ f q.2)
    ((hB.comp h0).continuousOn.congr fun q (hq : q.2 1 = 0) ↦ by simp [hy q.2, hq])
    ((hL.comp h1).continuousOn.congr fun q (hq : q.2 0 = 0) ↦ by simp [hy q.2, hq])
    ((hR.comp h1).continuousOn.congr fun q (hq : q.2 0 = 1) ↦ by simp [hy q.2, hq])
    ((hT.comp h0).continuousOn.congr fun q (hq : q.2 1 = 1) ↦ by simp [hy q.2, hq])
  exact hfc.comp (continuous_const (y := ()).prodMk continuous_id).continuousOn
    fun y hy ↦ ⟨mem_univ _, hy⟩

/-- **Gluing along the edges of the square.** Functions `fB`, `fL`, `fR` and `fT` continuous on
the bottom edge `s ↦ (s, 0)`, the left edge `t ↦ (0, t)`, the right edge `t ↦ (1, t)` and the top
edge `s ↦ (s, 1)` of the square, agreeing at the four corners, are the restrictions of one function
continuous on the boundary `∂I²`. -/
theorem exists_continuousOn_boundary_of_edges {Z : Type*} [TopologicalSpace Z]
    {fB fL fR fT : I → Z} (hB : Continuous fB) (hL : Continuous fL) (hR : Continuous fR)
    (hT : Continuous fT) (h₀₀ : fB 0 = fL 0) (h₁₀ : fB 1 = fR 0) (h₀₁ : fL 1 = fT 0)
    (h₁₁ : fR 1 = fT 1) :
    ∃ f : (Fin 2 → I) → Z, ContinuousOn f (Cube.boundary (Fin 2)) ∧ (∀ s, f ![s, 0] = fB s) ∧
      (∀ t, f ![0, t] = fL t) ∧ (∀ t, f ![1, t] = fR t) ∧ ∀ s, f ![s, 1] = fT s := by
  classical
  let f (y : Fin 2 → I) : Z :=
    if y 1 = 0 then fB (y 0) else if y 0 = 0 then fL (y 1) else if y 0 = 1 then fR (y 1)
    else fT (y 0)
  have hfB : EqOn f (fun y ↦ fB (y 0)) {y | y 1 = 0} := fun y (hy : y 1 = 0) ↦ by simp [f, hy]
  have hfL : EqOn f (fun y ↦ fL (y 1)) {y | y 0 = 0} := fun y (hy : y 0 = 0) ↦ by
    by_cases h1 : y 1 = 0 <;> simp [f, h1, hy, h₀₀]
  have hfR : EqOn f (fun y ↦ fR (y 1)) {y | y 0 = 1} := fun y (hy : y 0 = 1) ↦ by
    by_cases h1 : y 1 = 0 <;> simp [f, h1, hy, h₁₀]
  have hfT : EqOn f (fun y ↦ fT (y 0)) {y | y 1 = 1} := fun y (hy : y 1 = 1) ↦ by
    by_cases h0 : y 0 = 0
    · simp [f, hy, h0, h₀₁]
    · by_cases h1 : y 0 = 1
      · simp [f, hy, h1, h₁₁]
      · simp [f, hy, h0, h1]
  have hB' (s : I) : f ![s, 0] = fB s := hfB (by simp)
  have hL' (t : I) : f ![0, t] = fL t := hfL (by simp)
  have hR' (t : I) : f ![1, t] = fR t := hfR (by simp)
  have hT' (s : I) : f ![s, 1] = fT s := hfT (by simp)
  exact ⟨f, continuousOn_boundary_of_continuous_edges (by simpa only [hB']) (by simpa only [hL'])
    (by simpa only [hR']) (by simpa only [hT']), hB', hL', hR', hT'⟩

/-! ### The degree around the boundary -/

open Classical in
/-- The **degree of a circle-valued map around the boundary of the square**: the degree of the
loop `t ↦ Γ (∂I² t)` obtained by running once counterclockwise around the boundary of the square
`I^(Fin 2)` (`TauCeti.squareBoundaryLoop`). It is defined when `Γ` is continuous on the boundary,
and is `0` otherwise. -/
def squareBoundaryDegree (Γ : (Fin 2 → I) → Circle) : ℤ :=
  if h : ContinuousOn Γ (Cube.boundary (Fin 2)) then
    Circle.degree (squareBoundaryLoop.map' (h.mono range_squareBoundaryLoop_subset))
  else 0

variable {Γ Γ' : (Fin 2 → I) → Circle}

/-- For a map continuous on the boundary of the square, `TauCeti.squareBoundaryDegree` is the
degree of its boundary loop. -/
theorem squareBoundaryDegree_eq_degree (h : ContinuousOn Γ (Cube.boundary (Fin 2))) :
    squareBoundaryDegree Γ =
      Circle.degree (squareBoundaryLoop.map' (h.mono range_squareBoundaryLoop_subset)) :=
  dite_eq_left h

/-- A map that is not continuous on the boundary of the square is given degree `0`. -/
theorem squareBoundaryDegree_of_not_continuousOn (h : ¬ContinuousOn Γ (Cube.boundary (Fin 2))) :
    squareBoundaryDegree Γ = 0 :=
  dite_eq_right h

/-- The degree around the boundary only depends on the values on the boundary. -/
theorem squareBoundaryDegree_congr (h : EqOn Γ Γ' (Cube.boundary (Fin 2))) :
    squareBoundaryDegree Γ = squareBoundaryDegree Γ' := by
  by_cases hΓ : ContinuousOn Γ (Cube.boundary (Fin 2))
  · have hΓ' : ContinuousOn Γ' (Cube.boundary (Fin 2)) := hΓ.congr h.symm
    rw [squareBoundaryDegree_eq_degree hΓ, squareBoundaryDegree_eq_degree hΓ']
    exact Circle.degree_congr _ _ fun t ↦ h (range_squareBoundaryLoop_subset (mem_range_self t))
  · have hΓ' : ¬ContinuousOn Γ' (Cube.boundary (Fin 2)) := fun hΓ' ↦ hΓ (hΓ'.congr h)
    rw [squareBoundaryDegree_of_not_continuousOn hΓ, squareBoundaryDegree_of_not_continuousOn hΓ']

/-- A constant map has degree `0` around the boundary of the square. -/
@[simp]
theorem squareBoundaryDegree_const (c : Circle) : squareBoundaryDegree (fun _ ↦ c) = 0 := by
  rw [squareBoundaryDegree_eq_degree continuousOn_const, ← Circle.degree_refl c]
  exact Circle.degree_congr _ _ fun _ ↦ rfl

/-- **Products.** The degree around the boundary of the square of a pointwise product of maps
continuous on the boundary is the sum of their degrees. -/
theorem squareBoundaryDegree_mul (hΓ : ContinuousOn Γ (Cube.boundary (Fin 2)))
    (hΓ' : ContinuousOn Γ' (Cube.boundary (Fin 2))) :
    squareBoundaryDegree (Γ * Γ') = squareBoundaryDegree Γ + squareBoundaryDegree Γ' := by
  rw [squareBoundaryDegree_eq_degree (hΓ.mul hΓ'), squareBoundaryDegree_eq_degree hΓ,
    squareBoundaryDegree_eq_degree hΓ', ← Circle.degree_mul]
  exact Circle.degree_congr _ _ fun _ ↦ rfl

/-- **Powers.** The degree around the boundary of the square of the `n`-th power of a map
continuous on the boundary is `n` times its degree. -/
theorem squareBoundaryDegree_pow (hΓ : ContinuousOn Γ (Cube.boundary (Fin 2))) (n : ℕ) :
    squareBoundaryDegree (Γ ^ n) = n * squareBoundaryDegree Γ := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul]; exact squareBoundaryDegree_const 1
  | succ n ih =>
    rw [pow_succ, squareBoundaryDegree_mul (hΓ.pow n) hΓ, ih]
    push_cast
    ring

/-- **Inverses.** The degree around the boundary of the square of the pointwise inverse of a map
is the negative of its degree. No continuity is assumed: if `Γ` is not continuous on the boundary,
neither is `Γ⁻¹`, and both degrees are `0`. -/
@[simp]
theorem squareBoundaryDegree_inv : squareBoundaryDegree Γ⁻¹ = -squareBoundaryDegree Γ := by
  by_cases hΓ : ContinuousOn Γ (Cube.boundary (Fin 2))
  · have h := squareBoundaryDegree_mul hΓ hΓ.inv
    rw [mul_inv_cancel, Pi.one_def, squareBoundaryDegree_const] at h
    omega
  · rw [squareBoundaryDegree_of_not_continuousOn hΓ,
      squareBoundaryDegree_of_not_continuousOn fun h ↦ hΓ (by simpa using h.inv), neg_zero]

/-- **Integer powers.** The degree around the boundary of the square of the `k`-th power of a map
continuous on the boundary is `k` times its degree, for an integer `k`. -/
theorem squareBoundaryDegree_zpow (hΓ : ContinuousOn Γ (Cube.boundary (Fin 2))) (k : ℤ) :
    squareBoundaryDegree (Γ ^ k) = k * squareBoundaryDegree Γ := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [zpow_natCast, squareBoundaryDegree_pow hΓ]
  · rw [zpow_neg, zpow_natCast, squareBoundaryDegree_inv, squareBoundaryDegree_pow hΓ]
    ring

/-- **Composition with circle maps.** For a continuous map `g` of the circle and a map `Γ`
continuous on the boundary of the square, the degree of `g ∘ Γ` around the boundary of the square
is the degree of `g` times that of `Γ`. -/
theorem squareBoundaryDegree_comp (g : C(Circle, Circle))
    (hΓ : ContinuousOn Γ (Cube.boundary (Fin 2))) :
    squareBoundaryDegree (g ∘ Γ) = g.circleDegree * squareBoundaryDegree Γ := by
  -- Both degrees are degrees of circle maps, and degrees of circle maps multiply.
  set ℓ := (squareBoundaryLoop.map' (hΓ.mono range_squareBoundaryLoop_subset)).toCircle
  rw [squareBoundaryDegree_eq_degree (g.continuous.comp_continuousOn hΓ),
    squareBoundaryDegree_eq_degree hΓ, ← (g.comp ℓ).circleDegree_eq_degree _ fun t ↦ ?_,
    ContinuousMap.circleDegree_comp, ContinuousMap.circleDegree_toCircle]
  rw [ContinuousMap.comp_apply, Path.toCircle_unitToCircle]
  simp only [Path.map', Path.coe_mk_mk, Function.comp_apply]

/-- **Homotopy invariance.** If `H` is continuous on `I × ∂I²`, the maps `H (0, ·)` and
`H (1, ·)` have the same degree around the boundary of the square. -/
theorem squareBoundaryDegree_eq_of_homotopy {H : I × (Fin 2 → I) → Circle}
    (hH : ContinuousOn H (univ ×ˢ Cube.boundary (Fin 2))) :
    squareBoundaryDegree (fun y ↦ H (0, y)) = squareBoundaryDegree (fun y ↦ H (1, y)) := by
  have hslice (τ : I) : ContinuousOn (fun y ↦ H (τ, y)) (Cube.boundary (Fin 2)) :=
    hH.comp (Continuous.prodMk_right τ).continuousOn fun _ hy ↦ ⟨mem_univ _, hy⟩
  rw [squareBoundaryDegree_eq_degree (hslice 0), squareBoundaryDegree_eq_degree (hslice 1)]
  -- The boundary loops of the slices `H (τ, ·)` form a homotopy of loops.
  have hcont : Continuous fun q : I × I ↦ H (q.1, squareBoundaryLoop q.2) :=
    hH.comp_continuous (by fun_prop) fun q ↦
      ⟨mem_univ _, range_squareBoundaryLoop_subset (mem_range_self _)⟩
  exact Circle.degree_eq_of_homotopy _ _ ⟨_, hcont⟩ (fun _ ↦ rfl) (fun _ ↦ rfl)
    fun τ ↦ by simp

/-- **Maps on the whole square.** A map continuous on the whole square has degree `0` around its
boundary: its boundary loop contracts within the image of the square. -/
theorem squareBoundaryDegree_eq_zero_of_continuous (h : Continuous Γ) :
    squareBoundaryDegree Γ = 0 := by
  -- Contract the square onto its corner `0`.
  have hH := squareBoundaryDegree_eq_of_homotopy
    (H := fun q ↦ Γ (cubeContraction (Fin 2) q)) (h.comp (map_continuous _)).continuousOn
  simp only [ContinuousMap.Homotopy.apply_zero, ContinuousMap.Homotopy.apply_one,
    ContinuousMap.const_apply, ContinuousMap.id_apply, squareBoundaryDegree_const] at hH
  exact hH.symm

/-- **Factors defined on the whole square.** Multiplying by a map continuous on the whole square
does not change the degree around the boundary. No continuity of `Γ` is assumed: if `Γ` is not
continuous on the boundary, neither is the product, and both degrees are `0`. -/
theorem squareBoundaryDegree_mul_of_continuous (hΓ' : Continuous Γ') :
    squareBoundaryDegree (Γ * Γ') = squareBoundaryDegree Γ := by
  by_cases hΓ : ContinuousOn Γ (Cube.boundary (Fin 2))
  · rw [squareBoundaryDegree_mul hΓ hΓ'.continuousOn,
      squareBoundaryDegree_eq_zero_of_continuous hΓ', add_zero]
  · refine (squareBoundaryDegree_of_not_continuousOn fun h ↦ hΓ ?_).trans
      (squareBoundaryDegree_of_not_continuousOn hΓ).symm
    simpa using h.mul hΓ'.inv.continuousOn

/-! ### Subdivision along the first coordinate -/

/-- Two points of the square agree when their coordinates agree as real numbers. -/
private theorem square_ext {y z : Fin 2 → I} (h₀ : (y 0 : ℝ) = z 0) (h₁ : (y 1 : ℝ) = z 1) :
    y = z := by
  ext i
  fin_cases i
  exacts [h₀, h₁]

/-- The affine map of the square onto its left half `s ≤ 1/2` maps the boundary of the square into
the boundary together with the vertical segment `s = 1/2`. -/
theorem mapsTo_cubeLeftHalf :
    MapsTo (cubeLeftHalf (0 : Fin 2)) (Cube.boundary (Fin 2))
      (Cube.boundary (Fin 2) ∪ {y | (y 0 : ℝ) = 1 / 2}) := by
  intro y hy
  simp only [Cube.boundary, mem_ofPred_eq, Fin.exists_fin_two] at hy
  rcases hy with (hi | hi) | hi
  · exact Or.inl ⟨0, Or.inl (Subtype.ext (by simp [hi]))⟩
  · exact Or.inr (by simp [hi])
  · exact Or.inl ⟨1, by simpa using hi⟩

/-- The affine map of the square onto its right half `s ≥ 1/2` maps the boundary of the square into
the boundary together with the vertical segment `s = 1/2`. -/
theorem mapsTo_cubeRightHalf :
    MapsTo (cubeRightHalf (0 : Fin 2)) (Cube.boundary (Fin 2))
      (Cube.boundary (Fin 2) ∪ {y | (y 0 : ℝ) = 1 / 2}) := by
  intro y hy
  simp only [Cube.boundary, mem_ofPred_eq, Fin.exists_fin_two] at hy
  rcases hy with (hi | hi) | hi
  · exact Or.inr (by simp [hi])
  · exact Or.inl ⟨0, Or.inr (Subtype.ext (by norm_num [hi]))⟩
  · exact Or.inl ⟨1, by simpa using hi⟩

/-- The angle swept by a map along a path of the square on which it is continuous, and `0` when it
is not continuous there. -/
private def pathAngle {a b : Fin 2 → I} (γ : Path a b) (Γ : (Fin 2 → I) → Circle) : ℝ :=
  open Classical in
  if h : ContinuousOn Γ (range γ) then Circle.angleChange (γ.map' h) else 0

private theorem pathAngle_eq {a b : Fin 2 → I} (γ : Path a b) (h : ContinuousOn Γ (range γ)) :
    pathAngle γ Γ = Circle.angleChange (γ.map' h) :=
  dite_eq_left h

/-- Two maps that agree along two paths, at corresponding times, sweep the same angle along
them. -/
private theorem pathAngle_congr {a b a' b' : Fin 2 → I} (γ : Path a b) (γ' : Path a' b')
    (h : ContinuousOn Γ (range γ)) (h' : ContinuousOn Γ' (range γ'))
    (hγ : ∀ t, Γ (γ t) = Γ' (γ' t)) : pathAngle γ Γ = pathAngle γ' Γ' := by
  rw [pathAngle_eq γ h, pathAngle_eq γ' h']
  exact Circle.angleChange_congr _ _ hγ

/-- The degree around the boundary of the square is the sum of the angles swept along the bottom
and right edges minus those swept along the top and left edges, over `2π`. -/
private theorem squareBoundaryDegree_mul_two_pi (h : ContinuousOn Γ (Cube.boundary (Fin 2))) :
    (squareBoundaryDegree Γ : ℝ) * (2 * Real.pi) = pathAngle squareBottom Γ +
      pathAngle squareRight Γ - pathAngle squareTop Γ - pathAngle squareLeft Γ := by
  rw [squareBoundaryDegree_eq_degree h, ← Circle.angleChange_eq_degree_mul,
    pathAngle_eq _ (h.mono range_squareBottom), pathAngle_eq _ (h.mono range_squareRight),
    pathAngle_eq _ (h.mono range_squareTop), pathAngle_eq _ (h.mono range_squareLeft),
    Circle.angleChange_congr _ ((squareBottom.map' (h.mono range_squareBottom)).trans
      ((squareRight.map' (h.mono range_squareRight)).trans
        ((squareTop.map' (h.mono range_squareTop)).symm.trans
          (squareLeft.map' (h.mono range_squareLeft)).symm))) fun t ↦ ?_]
  · simp only [Circle.angleChange_trans, Circle.angleChange_symm]
    ring
  · simp only [squareBoundaryLoop, Path.map', Path.trans_apply, Path.symm_apply, Path.coe_mk_mk,
      comp_apply]
    split_ifs <;> rfl

/-- Along a path of the square, the angle swept by a map is the change of any continuous lift of
it along `Circle.exp`. -/
private theorem pathAngle_eq_sub {a b : Fin 2 → I} (γ : Path a b) (h : ContinuousOn Γ (range γ))
    {θ : I → ℝ} (hθ : Continuous θ) (hθΓ : ∀ t, Circle.exp (θ t) = Γ (γ t)) :
    pathAngle γ Γ = θ 1 - θ 0 := by
  rw [pathAngle_eq γ h]
  exact Circle.angleChange_eq_sub _ hθ hθΓ

/-- **The degree from lifts along the edges.** If `θB`, `θR`, `θT`, `θL` are continuous lifts along
`Circle.exp` of `Γ` on the bottom edge `s ↦ (s, 0)`, the right edge `t ↦ (1, t)`, the top edge
`s ↦ (s, 1)` and the left edge `t ↦ (0, t)`, then `2π` times the degree of `Γ` around the boundary
of the square is the change of `θB` plus that of `θR` minus those of `θT` and `θL`. -/
theorem squareBoundaryDegree_mul_two_pi_eq
    {θB θR θT θL : I → ℝ} (hθB : Continuous θB) (hθR : Continuous θR) (hθT : Continuous θT)
    (hθL : Continuous θL) (hB : ∀ s, Circle.exp (θB s) = Γ ![s, 0])
    (hR : ∀ t, Circle.exp (θR t) = Γ ![1, t]) (hT : ∀ s, Circle.exp (θT s) = Γ ![s, 1])
    (hL : ∀ t, Circle.exp (θL t) = Γ ![0, t]) :
    (squareBoundaryDegree Γ : ℝ) * (2 * Real.pi) =
      (θB 1 - θB 0) + (θR 1 - θR 0) - (θT 1 - θT 0) - (θL 1 - θL 0) := by
  -- The lifts make `Γ` continuous along each edge.
  have h : ContinuousOn Γ (Cube.boundary (Fin 2)) := continuousOn_boundary_of_continuous_edges
    ((Circle.exp.continuous.comp hθB).congr hB) ((Circle.exp.continuous.comp hθL).congr hL)
    ((Circle.exp.continuous.comp hθR).congr hR) ((Circle.exp.continuous.comp hθT).congr hT)
  rw [squareBoundaryDegree_mul_two_pi h,
    pathAngle_eq_sub squareBottom (h.mono range_squareBottom) hθB hB,
    pathAngle_eq_sub squareRight (h.mono range_squareRight) hθR hR,
    pathAngle_eq_sub squareTop (h.mono range_squareTop) hθT hT,
    pathAngle_eq_sub squareLeft (h.mono range_squareLeft) hθL hL]

/-- The degree around the boundary of the square of a circle-valued map that is constant, equal
to `c`, on the bottom, top and left edges and equal to `g t` on the right edge, is the winding of
`g`: `2π` times it is `θ 1 - θ 0` for every continuous lift `θ` of `g`. -/
theorem squareBoundaryDegree_mul_two_pi_eq_of_edges
    {c : Circle} {g : I → Circle} (hB : ∀ s, Γ ![s, 0] = c) (hT : ∀ s, Γ ![s, 1] = c)
    (hL : ∀ t, Γ ![0, t] = c) (hR : ∀ t, Γ ![1, t] = g t) {θ : I → ℝ}
    (hθ : Continuous θ) (hθg : ∀ t, Circle.exp (θ t) = g t) :
    (squareBoundaryDegree Γ : ℝ) * (2 * Real.pi) = θ 1 - θ 0 := by
  obtain ⟨θc, hθc⟩ := Circle.exp_surjective c
  -- Lifts along the edges: constant on three of them, `θ` on the right edge.
  rw [squareBoundaryDegree_mul_two_pi_eq continuous_const hθ continuous_const continuous_const
    (θB := fun _ ↦ θc) (θR := θ) (θT := fun _ ↦ θc) (θL := fun _ ↦ θc)
    (fun s ↦ by rw [hB, hθc]) (fun t ↦ by rw [hR, hθg]) (fun s ↦ by rw [hT, hθc])
    (fun t ↦ by rw [hL, hθc])]
  ring

/-- Along a horizontal edge, the angle swept by `Γ` is the sum of the angles swept by its two
halves. -/
private theorem pathAngle_horizontal_eq_add {a b : Fin 2 → I} (γ : Path a b) (c : I)
    (hγ : ∀ s, γ s = ![s, c]) (h : ContinuousOn Γ (Cube.boundary (Fin 2) ∪ {y | (y 0 : ℝ) = 1 / 2}))
    (hrange : range γ ⊆ Cube.boundary (Fin 2)) :
    pathAngle γ Γ = pathAngle γ (Γ ∘ cubeLeftHalf 0) + pathAngle γ (Γ ∘ cubeRightHalf 0) := by
  have hL : ContinuousOn (Γ ∘ cubeLeftHalf 0) (range γ) :=
    (h.comp (map_continuous _).continuousOn mapsTo_cubeLeftHalf).mono hrange
  have hR : ContinuousOn (Γ ∘ cubeRightHalf 0) (range γ) :=
    (h.comp (map_continuous _).continuousOn mapsTo_cubeRightHalf).mono hrange
  have hΓ : ContinuousOn Γ (range γ) := (h.mono subset_union_left).mono hrange
  rw [pathAngle_eq γ hΓ, pathAngle_eq γ hL, pathAngle_eq γ hR]
  refine Circle.angleChange_eq_add_of_halves _ _ _ (fun s t ht ↦ ?_) fun s t ht ↦ ?_ <;>
    simp only [Path.map', Path.coe_mk_mk, comp_apply, hγ] <;>
    exact congrArg Γ (square_ext (by simp [ht]) (by simp))

/-- An integer is the degree of `Γ` around the boundary of the square once its multiple of `2π`
is the multiple `squareBoundaryDegree Γ * 2π`. -/
private theorem squareBoundaryDegree_eq_of_mul_two_pi {n : ℤ}
    (h : (squareBoundaryDegree Γ : ℝ) * (2 * Real.pi) = n * (2 * Real.pi)) :
    squareBoundaryDegree Γ = n := by
  exact_mod_cast mul_right_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) h

/-- **Maps that agree on opposite edges.** If `Γ` takes the same values on opposite edges of the
square, `Γ (1, t) = Γ (0, t)` and `Γ (s, 1) = Γ (s, 0)`, so that its restriction to the boundary
factors through the two circles of the torus obtained by identifying them, then its degree around
the boundary is `0`: the boundary loop runs along each of the two circles once in each direction.
No continuity of `Γ` is assumed: if `Γ` is not continuous on the boundary, its degree is `0` by
definition. -/
theorem squareBoundaryDegree_eq_zero_of_periodic
    (hR : ∀ t, Γ ![1, t] = Γ ![0, t]) (hT : ∀ s, Γ ![s, 1] = Γ ![s, 0]) :
    squareBoundaryDegree Γ = 0 := by
  by_cases h : ContinuousOn Γ (Cube.boundary (Fin 2))
  swap
  · exact squareBoundaryDegree_of_not_continuousOn h
  -- Lift `Γ` along the bottom and left edges, and reuse these lifts on the opposite edges.
  obtain ⟨θB, hθB⟩ := Circle.exists_lift (squareBottom.map' (h.mono range_squareBottom))
  obtain ⟨θL, hθL⟩ := Circle.exists_lift (squareLeft.map' (h.mono range_squareLeft))
  have hdeg := squareBoundaryDegree_mul_two_pi_eq θB.continuous θL.continuous θB.continuous
    θL.continuous hθB (fun t ↦ (hθL t).trans (hR t).symm) (fun s ↦ (hθB s).trans (hT s).symm) hθL
  refine squareBoundaryDegree_eq_of_mul_two_pi (n := 0) ?_
  rw [hdeg]
  push_cast
  ring

/-- **The degree from the angles swept along the edges.** If `Γ` is continuous on the boundary of
the square, `2π` times its degree around the boundary is the angle it sweeps along the bottom edge
`s ↦ (s, 0)` and the right edge `t ↦ (1, t)` minus the angles it sweeps along the top edge
`s ↦ (s, 1)` and the left edge `t ↦ (0, t)`. -/
theorem squareBoundaryDegree_mul_two_pi_eq_sweptAngle (h : ContinuousOn Γ (Cube.boundary (Fin 2))) :
    (squareBoundaryDegree Γ : ℝ) * (2 * Real.pi) =
      Circle.sweptAngle (fun s ↦ Γ ![s, 0]) + Circle.sweptAngle (fun t ↦ Γ ![1, t]) -
        Circle.sweptAngle (fun s ↦ Γ ![s, 1]) - Circle.sweptAngle (fun t ↦ Γ ![0, t]) := by
  obtain ⟨θB, hθB, hθBΓ, hB⟩ := Circle.exists_sweptAngle_eq_sub (w := fun s ↦ Γ ![s, 0])
    (h.comp_continuous (by fun_prop) fun _ ↦ ⟨1, Or.inl rfl⟩)
  obtain ⟨θR, hθR, hθRΓ, hR⟩ := Circle.exists_sweptAngle_eq_sub (w := fun t ↦ Γ ![1, t])
    (h.comp_continuous (by fun_prop) fun _ ↦ ⟨0, Or.inr rfl⟩)
  obtain ⟨θT, hθT, hθTΓ, hT⟩ := Circle.exists_sweptAngle_eq_sub (w := fun s ↦ Γ ![s, 1])
    (h.comp_continuous (by fun_prop) fun _ ↦ ⟨1, Or.inr rfl⟩)
  obtain ⟨θL, hθL, hθLΓ, hL⟩ := Circle.exists_sweptAngle_eq_sub (w := fun t ↦ Γ ![0, t])
    (h.comp_continuous (by fun_prop) fun _ ↦ ⟨0, Or.inl rfl⟩)
  rw [squareBoundaryDegree_mul_two_pi_eq hθB hθR hθT hθL hθBΓ hθRΓ hθTΓ hθLΓ, hB, hR, hT, hL]

/-- **Maps that agree on the top and bottom edges.** If `Γ` is continuous on the boundary of the
square and `Γ (s, 1) = Γ (s, 0)`, so that it factors through the boundary of the cylinder obtained
by identifying these edges, then `2π` times its degree around the boundary is the angle swept along
the right edge minus the angle swept along the left edge: the boundary loop runs along the seam
once in each direction. -/
theorem squareBoundaryDegree_mul_two_pi_eq_sweptAngle_sub
    (h : ContinuousOn Γ (Cube.boundary (Fin 2))) (hT : ∀ s, Γ ![s, 1] = Γ ![s, 0]) :
    (squareBoundaryDegree Γ : ℝ) * (2 * Real.pi) =
      Circle.sweptAngle (fun t ↦ Γ ![1, t]) - Circle.sweptAngle (fun t ↦ Γ ![0, t]) := by
  -- The angles swept along the top and bottom edges cancel.
  rw [squareBoundaryDegree_mul_two_pi_eq_sweptAngle h]
  simp only [hT]
  ring

/-- **Subdivision.** If `Γ` is continuous on the boundary of the square and on the vertical
segment `s = 1/2`, its degree around the boundary is the sum of the degrees of its restrictions
to the left and right halves of the square. -/
theorem squareBoundaryDegree_eq_add
    (h : ContinuousOn Γ (Cube.boundary (Fin 2) ∪ {y | (y 0 : ℝ) = 1 / 2})) :
    squareBoundaryDegree Γ =
      squareBoundaryDegree (Γ ∘ cubeLeftHalf 0) + squareBoundaryDegree (Γ ∘ cubeRightHalf 0) := by
  have hΓ : ContinuousOn Γ (Cube.boundary (Fin 2)) := h.mono subset_union_left
  have hL : ContinuousOn (Γ ∘ cubeLeftHalf 0) (Cube.boundary (Fin 2)) :=
    h.comp (map_continuous _).continuousOn mapsTo_cubeLeftHalf
  have hR : ContinuousOn (Γ ∘ cubeRightHalf 0) (Cube.boundary (Fin 2)) :=
    h.comp (map_continuous _).continuousOn mapsTo_cubeRightHalf
  -- The horizontal edges split into halves.
  have hbot := pathAngle_horizontal_eq_add squareBottom 0 (fun _ ↦ rfl) h range_squareBottom
  have htop := pathAngle_horizontal_eq_add squareTop 1 (fun _ ↦ rfl) h range_squareTop
  -- The outer vertical edges are those of the halves.
  have hright : pathAngle squareRight Γ = pathAngle squareRight (Γ ∘ cubeRightHalf 0) :=
    pathAngle_congr _ _ (hΓ.mono range_squareRight) (hR.mono range_squareRight) fun t ↦
      congrArg Γ (square_ext (by simp [squareRight]) (by simp [squareRight]))
  have hleft : pathAngle squareLeft Γ = pathAngle squareLeft (Γ ∘ cubeLeftHalf 0) :=
    pathAngle_congr _ _ (hΓ.mono range_squareLeft) (hL.mono range_squareLeft) fun t ↦
      congrArg Γ (square_ext (by simp [squareLeft]) (by simp [squareLeft]))
  -- The inner vertical edges are both the seam `s = 1/2`, and cancel.
  have hseam : pathAngle squareRight (Γ ∘ cubeLeftHalf 0) =
      pathAngle squareLeft (Γ ∘ cubeRightHalf 0) :=
    pathAngle_congr _ _ (hL.mono range_squareRight) (hR.mono range_squareLeft) fun t ↦
      congrArg Γ (square_ext (by simp [squareRight, squareLeft])
        (by simp [squareRight, squareLeft]))
  have key := squareBoundaryDegree_mul_two_pi hΓ
  rw [hbot, htop, hright, hleft] at key
  have hsum : ((squareBoundaryDegree (Γ ∘ cubeLeftHalf 0) +
      squareBoundaryDegree (Γ ∘ cubeRightHalf 0) : ℤ) : ℝ) * (2 * Real.pi) =
      (squareBoundaryDegree Γ : ℝ) * (2 * Real.pi) := by
    rw [Int.cast_add, add_mul, squareBoundaryDegree_mul_two_pi hL,
      squareBoundaryDegree_mul_two_pi hR, key, hseam]
    ring
  exact squareBoundaryDegree_eq_of_mul_two_pi hsum.symm

/-! ### The transposition of the square -/

/-- The transposition `(s, t) ↦ (t, s)` of the square preserves its boundary. -/
theorem SingularCube.squareSwap_mem_boundary {y : Fin 2 → I} :
    SingularCube.squareSwap y ∈ Cube.boundary (Fin 2) ↔ y ∈ Cube.boundary (Fin 2) :=
  ⟨fun ⟨i, hi⟩ ↦ ⟨Equiv.swap 0 1 i, by simpa using hi⟩,
    fun ⟨i, hi⟩ ↦ ⟨Equiv.swap 0 1 i, by simpa using hi⟩⟩

/-- **The transposition of the square reverses the degree.** For `Γ` on the square, the degree of
`(s, t) ↦ Γ (t, s)` around the boundary is minus that of `Γ`: the transposition runs the boundary
loop clockwise, through the left edge, the top edge, the right edge and the bottom edge. -/
theorem squareBoundaryDegree_comp_squareSwap (Γ : (Fin 2 → I) → Circle) :
    squareBoundaryDegree (Γ ∘ SingularCube.squareSwap) = -squareBoundaryDegree Γ := by
  have hmaps : MapsTo SingularCube.squareSwap (Cube.boundary (Fin 2)) (Cube.boundary (Fin 2)) :=
    fun _ hy ↦ SingularCube.squareSwap_mem_boundary.2 hy
  by_cases h : ContinuousOn Γ (Cube.boundary (Fin 2))
  · obtain ⟨θB, hθB⟩ := Circle.exists_lift (squareBottom.map' (h.mono range_squareBottom))
    obtain ⟨θR, hθR⟩ := Circle.exists_lift (squareRight.map' (h.mono range_squareRight))
    obtain ⟨θT, hθT⟩ := Circle.exists_lift (squareTop.map' (h.mono range_squareTop))
    obtain ⟨θL, hθL⟩ := Circle.exists_lift (squareLeft.map' (h.mono range_squareLeft))
    have hdeg := squareBoundaryDegree_mul_two_pi_eq θB.continuous θR.continuous θT.continuous
      θL.continuous hθB hθR hθT hθL
    -- The edges of the transposed map are the left, top, right and bottom edges of `Γ`.
    have hdeg' := squareBoundaryDegree_mul_two_pi_eq (Γ := Γ ∘ SingularCube.squareSwap)
      θL.continuous θT.continuous θR.continuous θB.continuous
      (fun s ↦ (hθL s).trans (congrArg Γ (by simp : ![0, s] = SingularCube.squareSwap ![s, 0])))
      (fun t ↦ (hθT t).trans (congrArg Γ (by simp : ![t, 1] = SingularCube.squareSwap ![1, t])))
      (fun s ↦ (hθR s).trans (congrArg Γ (by simp : ![1, s] = SingularCube.squareSwap ![s, 1])))
      (fun t ↦ (hθB t).trans (congrArg Γ (by simp : ![t, 0] = SingularCube.squareSwap ![0, t])))
    refine squareBoundaryDegree_eq_of_mul_two_pi ?_
    rw [hdeg', Int.cast_neg, neg_mul, hdeg]
    ring
  · have h' : ¬ContinuousOn (Γ ∘ SingularCube.squareSwap) (Cube.boundary (Fin 2)) := fun h' ↦
      h <| by
        have hss (y : Fin 2 → I) : SingularCube.squareSwap (SingularCube.squareSwap y) = y :=
          funext fun i ↦ by simp
        simpa [comp_def, hss] using h'.comp SingularCube.squareSwap.continuous.continuousOn hmaps
    rw [squareBoundaryDegree_of_not_continuousOn h, squareBoundaryDegree_of_not_continuousOn h',
      neg_zero]

/-! ### The reflection of the square -/

/-- The reflection `(s, t) ↦ (1 - s, t)` of the square preserves its boundary. -/
theorem SingularCube.squareReflect_mem_boundary {y : Fin 2 → I} :
    squareReflect y ∈ Cube.boundary (Fin 2) ↔ y ∈ Cube.boundary (Fin 2) := by
  have h (y : Fin 2 → I) (hy : y ∈ Cube.boundary (Fin 2)) :
      squareReflect y ∈ Cube.boundary (Fin 2) := by
    obtain ⟨i, hi⟩ := hy
    fin_cases i
    · exact ⟨0, by rcases hi with hi | hi <;> simp_all⟩
    · exact ⟨1, by simpa using hi⟩
  exact ⟨fun hy ↦ squareReflect_squareReflect y ▸ h _ hy, h y⟩

open SingularCube in
/-- **The reflection of the square reverses the degree.** For `Γ` on the square, the degree of
`(s, t) ↦ Γ (1 - s, t)` around the boundary is minus that of `Γ`: the reflection runs the
boundary loop clockwise, along the bottom edge backwards, up the left edge, back along the top
edge and down the right edge. -/
theorem squareBoundaryDegree_comp_squareReflect (Γ : (Fin 2 → I) → Circle) :
    squareBoundaryDegree (Γ ∘ squareReflect) = -squareBoundaryDegree Γ := by
  have hmaps : MapsTo squareReflect (Cube.boundary (Fin 2)) (Cube.boundary (Fin 2)) :=
    fun _ hy ↦ squareReflect_mem_boundary.2 hy
  by_cases h : ContinuousOn Γ (Cube.boundary (Fin 2))
  · obtain ⟨θB, hθB⟩ := Circle.exists_lift (squareBottom.map' (h.mono range_squareBottom))
    obtain ⟨θR, hθR⟩ := Circle.exists_lift (squareRight.map' (h.mono range_squareRight))
    obtain ⟨θT, hθT⟩ := Circle.exists_lift (squareTop.map' (h.mono range_squareTop))
    obtain ⟨θL, hθL⟩ := Circle.exists_lift (squareLeft.map' (h.mono range_squareLeft))
    have hdeg := squareBoundaryDegree_mul_two_pi_eq θB.continuous θR.continuous θT.continuous
      θL.continuous hθB hθR hθT hθL
    -- The horizontal edges of the reflected map are those of `Γ` run backwards, and its right and
    -- left edges are the left and right edges of `Γ`.
    have hdeg' := squareBoundaryDegree_mul_two_pi_eq (Γ := Γ ∘ squareReflect)
      (θB.continuous.comp unitInterval.continuous_symm) θL.continuous
      (θT.continuous.comp unitInterval.continuous_symm) θR.continuous
      (fun s ↦ (hθB (σ s)).trans (congrArg Γ (by simp : ![σ s, 0] = squareReflect ![s, 0])))
      (fun t ↦ (hθL t).trans (congrArg Γ (by simp : ![0, t] = squareReflect ![1, t])))
      (fun s ↦ (hθT (σ s)).trans (congrArg Γ (by simp : ![σ s, 1] = squareReflect ![s, 1])))
      (fun t ↦ (hθR t).trans (congrArg Γ (by simp : ![1, t] = squareReflect ![0, t])))
    refine squareBoundaryDegree_eq_of_mul_two_pi ?_
    rw [hdeg', Int.cast_neg, neg_mul, hdeg]
    simp only [comp_apply, unitInterval.symm_zero, unitInterval.symm_one]
    ring
  · have h' : ¬ContinuousOn (Γ ∘ squareReflect) (Cube.boundary (Fin 2)) := fun h' ↦
      h <| by
        simpa only [comp_def, squareReflect_squareReflect] using
          h'.comp squareReflect.continuous.continuousOn hmaps
    rw [squareBoundaryDegree_of_not_continuousOn h, squareBoundaryDegree_of_not_continuousOn h',
      neg_zero]

/-! ### The direction from the centre -/

/-- The position of a point `(s, t)` of the square relative to the centre `(1/2, 1/2)`, as the
complex number `(s - 1/2) + (t - 1/2) i`. -/
def squareCenterOffset (y : Fin 2 → I) : ℂ :=
  ((y 0 : ℝ) - 1 / 2 : ℝ) + ((y 1 : ℝ) - 1 / 2 : ℝ) * Complex.I

/-- The real part of the offset from the centre is `s - 1/2`. -/
@[simp]
theorem re_squareCenterOffset (y : Fin 2 → I) : (squareCenterOffset y).re = (y 0 : ℝ) - 1 / 2 := by
  simp [squareCenterOffset]

/-- The imaginary part of the offset from the centre is `t - 1/2`. -/
@[simp]
theorem im_squareCenterOffset (y : Fin 2 → I) : (squareCenterOffset y).im = (y 1 : ℝ) - 1 / 2 := by
  simp [squareCenterOffset]

@[fun_prop]
theorem continuous_squareCenterOffset : Continuous squareCenterOffset := by
  unfold squareCenterOffset
  fun_prop

/-- Shrinking the square towards its centre by a factor `s ∈ [0, 1]` scales the offset from the
centre by `s`. -/
theorem squareCenterOffset_cubeScale {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) (y : Fin 2 → I) :
    squareCenterOffset (cubeScale s y) = (s : ℂ) * squareCenterOffset y := by
  apply Complex.ext <;> simp [cubeScale_apply_coe_of_le_one hs₀ hs₁] <;> ring

/-- The centre of the square is not on its boundary. -/
theorem squareCenterOffset_ne_zero_of_mem {y : Fin 2 → I} (hy : y ∈ Cube.boundary (Fin 2)) :
    squareCenterOffset y ≠ 0 := by
  intro h0
  simp only [Complex.ext_iff, re_squareCenterOffset, im_squareCenterOffset, Complex.zero_re,
    Complex.zero_im, sub_eq_zero] at h0
  obtain ⟨i, hi | hi⟩ := hy <;> fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] at hi <;>
    norm_num [hi] at h0

/-- The point of the square with offset `w` from the centre: the inverse of
`TauCeti.squareCenterOffset` on offsets with `|re w| ≤ 1 / 2` and `|im w| ≤ 1 / 2`
(`TauCeti.squareCenterOffset_squareOfOffset`). Other offsets are clamped to the square. -/
def squareOfOffset (w : ℂ) : Fin 2 → I :=
  ![Set.projIcc 0 1 zero_le_one (1 / 2 + w.re), Set.projIcc 0 1 zero_le_one (1 / 2 + w.im)]

/-- The first coordinate of the point with offset `w` from the centre is `1 / 2 + re w`, clamped
to `[0, 1]`. -/
theorem squareOfOffset_apply_zero (w : ℂ) :
    squareOfOffset w 0 = Set.projIcc 0 1 zero_le_one (1 / 2 + w.re) :=
  (rfl)

/-- The second coordinate of the point with offset `w` from the centre is `1 / 2 + im w`, clamped
to `[0, 1]`. -/
theorem squareOfOffset_apply_one (w : ℂ) :
    squareOfOffset w 1 = Set.projIcc 0 1 zero_le_one (1 / 2 + w.im) :=
  (rfl)

@[fun_prop]
theorem continuous_squareOfOffset : Continuous squareOfOffset := by
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · exact (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).comp
      (continuous_const.add Complex.continuous_re)
  · exact (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).comp
      (continuous_const.add Complex.continuous_im)

private theorem coe_projIcc_half_add {x : ℝ} (hx : |x| ≤ 1 / 2) :
    (Set.projIcc (0 : ℝ) 1 zero_le_one (2⁻¹ + x) : ℝ) = 2⁻¹ + x := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hx
  rw [Set.coe_projIcc, min_eq_right (by linarith), max_eq_right (by linarith)]

/-- The point with offset `w` from the centre has offset `w`, when `w` lies in the square
`|re w| ≤ 1 / 2`, `|im w| ≤ 1 / 2`. -/
theorem squareCenterOffset_squareOfOffset {w : ℂ} (hre : |w.re| ≤ 1 / 2)
    (him : |w.im| ≤ 1 / 2) : squareCenterOffset (squareOfOffset w) = w := by
  apply Complex.ext
  · simp [squareOfOffset, coe_projIcc_half_add hre]
  · simp [squareOfOffset, coe_projIcc_half_add him]

/-- Every point of the square is the point with its own offset from the centre. -/
@[simp]
theorem squareOfOffset_squareCenterOffset (y : Fin 2 → I) :
    squareOfOffset (squareCenterOffset y) = y := by
  funext i
  fin_cases i <;> simp [squareOfOffset]

/-- The point with offset `0` is the centre `(1 / 2, 1 / 2)` of the square. -/
@[simp]
theorem squareOfOffset_zero :
    squareOfOffset 0 = fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩ := by
  funext i
  fin_cases i <;> norm_num [squareOfOffset, Set.projIcc, Subtype.ext_iff]

/-- The offset from the centre has the same norm at the two ends of a horizontal segment. -/
theorem norm_squareCenterOffset_right_eq_left (t : I) :
    ‖squareCenterOffset ![1, t]‖ = ‖squareCenterOffset ![0, t]‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [re_squareCenterOffset, im_squareCenterOffset, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Icc.coe_one, Icc.coe_zero]
  ring

/-- The offset from the centre has the same norm at the two ends of a vertical segment. -/
theorem norm_squareCenterOffset_top_eq_bottom (s : I) :
    ‖squareCenterOffset ![s, 1]‖ = ‖squareCenterOffset ![s, 0]‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [re_squareCenterOffset, im_squareCenterOffset, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Icc.coe_one, Icc.coe_zero]
  ring

/-- The direction of a point of the square from its centre, the point `c / ‖c‖` of the circle for
`c = squareCenterOffset y` (`TauCeti.coe_squareCenterDirection`), that is, the direction
`Complex.circleDirection c`. It is `1` at the centre. -/
def squareCenterDirection (y : Fin 2 → I) : Circle :=
  (squareCenterOffset y).circleDirection

/-- Away from the centre, the direction from the centre is `c / ‖c‖` for the offset `c`. -/
theorem coe_squareCenterDirection {y : Fin 2 → I} (hy : squareCenterOffset y ≠ 0) :
    (squareCenterDirection y : ℂ) = squareCenterOffset y / ‖squareCenterOffset y‖ :=
  Complex.coe_circleDirection hy

/-- The direction from the centre is continuous on the boundary of the square. -/
theorem continuousOn_squareCenterDirection :
    ContinuousOn squareCenterDirection (Cube.boundary (Fin 2)) :=
  continuous_squareCenterOffset.continuousOn.circleDirection fun _ ↦
    squareCenterOffset_ne_zero_of_mem

/-- Along an edge of the square that avoids the closed negative real axis, as seen from the
centre, the direction from the centre sweeps the angle between the arguments of the ends. -/
private theorem pathAngle_squareCenterDirection_eq_arg_sub {a b : Fin 2 → I} (γ : Path a b)
    (hrange : range γ ⊆ Cube.boundary (Fin 2))
    (hslit : ∀ t, squareCenterOffset (γ t) ∈ Complex.slitPlane) :
    pathAngle γ squareCenterDirection =
      Complex.arg (squareCenterOffset b) - Complex.arg (squareCenterOffset a) := by
  rw [pathAngle_eq_sub γ (continuousOn_squareCenterDirection.mono hrange)
    (continuous_iff_continuousAt.2 fun t ↦ (Complex.continuousAt_arg (hslit t)).comp
      (f := fun s ↦ squareCenterOffset (γ s)) (by fun_prop))
    fun t ↦ (Complex.circleDirection_eq_exp_arg _).symm]
  simp only [comp_apply, Path.source, Path.target]

/-- Along an edge of the square that avoids the closed positive real axis, as seen from the
centre, the direction from the centre sweeps the angle between the arguments of the negated
ends. -/
private theorem pathAngle_squareCenterDirection_eq_arg_neg_sub {a b : Fin 2 → I} (γ : Path a b)
    (hrange : range γ ⊆ Cube.boundary (Fin 2))
    (hslit : ∀ t, -squareCenterOffset (γ t) ∈ Complex.slitPlane) :
    pathAngle γ squareCenterDirection =
      Complex.arg (-squareCenterOffset b) - Complex.arg (-squareCenterOffset a) := by
  have hθ : Continuous fun t ↦ Complex.arg (-squareCenterOffset (γ t)) + Real.pi :=
    (continuous_iff_continuousAt.2 fun t ↦ (Complex.continuousAt_arg (hslit t)).comp
      (f := fun s ↦ -squareCenterOffset (γ s)) (by fun_prop)).add continuous_const
  rw [pathAngle_eq_sub γ (continuousOn_squareCenterDirection.mono hrange) hθ
    fun t ↦ Circle.ext ?_]
  · simp only [Path.source, Path.target]
    ring
  have hne := squareCenterOffset_ne_zero_of_mem (hrange (mem_range_self t))
  rw [Circle.exp_add, Circle.coe_mul, Circle.coe_exp, Complex.exp_arg_mul_I (neg_ne_zero.2 hne),
    coe_squareCenterDirection hne, Circle.coe_exp, Complex.exp_pi_mul_I, norm_neg]
  ring

/-- **The direction from the centre has degree one.** Running once counterclockwise around the
boundary of the square, the direction of the point from the centre of the square turns once
counterclockwise around the circle. -/
theorem squareBoundaryDegree_squareCenterDirection :
    squareBoundaryDegree squareCenterDirection = 1 := by
  -- The four edges, read through the arguments of the corners as seen from the centre.
  have hbot := pathAngle_squareCenterDirection_eq_arg_sub squareBottom range_squareBottom
    fun t ↦ Complex.mem_slitPlane_iff.2 (Or.inr (by norm_num [squareBottom]))
  have hright := pathAngle_squareCenterDirection_eq_arg_sub squareRight range_squareRight
    fun t ↦ Complex.mem_slitPlane_iff.2 (Or.inl (by norm_num [squareRight]))
  have htop := pathAngle_squareCenterDirection_eq_arg_sub squareTop range_squareTop
    fun t ↦ Complex.mem_slitPlane_iff.2 (Or.inr (by norm_num [squareTop]))
  have hleft := pathAngle_squareCenterDirection_eq_arg_neg_sub squareLeft range_squareLeft
    fun t ↦ Complex.mem_slitPlane_iff.2 (Or.inl (by norm_num [squareLeft]))
  -- Every corner is `±z` or `±conj z` for the upper right corner `z = (1 + i) / 2`.
  set z : ℂ := squareCenterOffset ![1, 1]
  have hz : 0 < z.im := by norm_num [z]
  have h00 : squareCenterOffset ![0, 0] = -z := by apply Complex.ext <;> norm_num [z]
  have h10 : squareCenterOffset ![1, 0] = (starRingEnd ℂ) z := by
    apply Complex.ext <;> norm_num [z]
  have h01 : squareCenterOffset ![0, 1] = -(starRingEnd ℂ) z := by
    apply Complex.ext <;> norm_num [z]
  have hconj : Complex.arg ((starRingEnd ℂ) z) = -Complex.arg z := by
    have hπ : Complex.arg z ≠ Real.pi := fun h ↦ hz.ne' (Complex.arg_eq_pi_iff.1 h).2
    simp [Complex.arg_conj, hπ]
  have key := squareBoundaryDegree_mul_two_pi continuousOn_squareCenterDirection
  rw [hbot, hright, htop, hleft, h00, h10, h01, neg_neg, neg_neg,
    Complex.arg_neg_eq_arg_sub_pi_of_im_pos hz,
    Complex.arg_neg_eq_arg_add_pi_of_im_neg (by simpa using hz), hconj] at key
  exact squareBoundaryDegree_eq_of_mul_two_pi (by rw [key]; push_cast; ring)

end TauCeti
