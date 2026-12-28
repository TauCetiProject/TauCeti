/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.HomotopyGroup
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Topology.PiCurry

/-!
# The cube and its boundary

Mathlib's higher homotopy groups `π_ n X x` are built from generalized loops `Ω^ N X x`,
continuous maps `I^N → X` sending the cube boundary `Cube.boundary N`
(`{y | ∃ i, y i = 0 ∨ y i = 1}`) to the base point. Reasoning about `π_ n` for `n ≥ 2`
needs to know how the cube and, crucially, its *boundary* are connected: the boundary of an
`n`-cube is the topological sphere `S^{n-1}`, which is connected precisely when `n ≥ 2`.
Mathlib records the cube boundary set but proves nothing about its connectivity.

This file supplies that missing input:

* the whole cube `I^N` is path connected (`TauCeti.isPathConnected_cube`);
* its boundary is path connected as soon as the index type has at least two elements
  (`TauCeti.isPathConnected_cubeBoundary`).

It also records how the boundary of a cube with one extra direction splits, mirroring Mathlib's
`Cube.boundary_sum_iff`: a point of `I^(Option N)` is on the boundary exactly when its `none`
coordinate is `0` or `1` or its remaining coordinates are on the boundary of `I^N`
(`Cube.boundary_option_iff`), and likewise for the first coordinate of `I^(Fin (n + 1))`
(`Cube.boundary_fin_succ_iff`). This is how a cube `I × I^N` with a distinguished first direction,
as used for relative homotopy groups, is compared with the absolute cube `I^(Option N)` along
`TauCeti.piOptionEquivProdHomeomorph` (`TauCeti.piOptionEquivProdHomeomorph_symm_mem_boundary`),
or with `I^(Fin (n + 1))` along `TauCeti.cubeSplitHomeomorph`
(`TauCeti.cubeSplitHomeomorph_symm_mem_boundary`).

The resulting path-connectedness declarations expose `JoinedIn` witnesses through their
`.joinedIn` methods, so callers can use the generic connectedness API directly.

The paths are elementary: a coordinate is dragged to `0` along the straight line
`pathTowardZero`, and any boundary point is joined to the corner `0` in two phases that each
keep one coordinate pinned at an endpoint, so the whole journey stays inside the boundary.
The two-element hypothesis is exactly what lets the second phase pin a *different* coordinate
at `0` while releasing the first.

## Main declarations

* `TauCeti.pathTowardZero`: the straight-line path in `I` from `a` to `0`.
* `TauCeti.cubeContraction`: the straight-line homotopy from the corner `0` to the identity; so
  the cube is contractible.
* `TauCeti.cubeLeftHalf`, `TauCeti.cubeRightHalf`: the affine maps of the cube onto its halves
  `tᵢ ≤ 1/2` and `tᵢ ≥ 1/2`, along which `GenLoop.transAt i` concatenates.
* `TauCeti.mapsTo_cubeLeftHalf`, `TauCeti.mapsTo_cubeRightHalf`: these maps send the boundary of
  the cube into the boundary and the wall `tᵢ = 1/2`.
* `TauCeti.isPathConnected_cube`: `I^N` is path connected.
* `TauCeti.zero_mem_cubeBoundary`: the corner `0` lies on the boundary.
* `TauCeti.cubeBoundarySetoid`: the equivalence relation identifying all boundary points, whose
  quotient is the cube modulo its boundary.
* `TauCeti.isPathConnected_cubeBoundary`: for `[Nontrivial N]`, `Cube.boundary N` is path
  connected.
* `Cube.boundary_option_iff`, `Cube.boundary_fin_succ_iff`, `Cube.boundary_fin_two_iff`: the
  boundaries of `I^(Option N)`, `I^(Fin (n + 1))`, and `I^(Fin 2)`.
* `Cube.vecCons_comp_mem_boundary`: a reparametrization `(s, t) ↦ (g s, t)` of the square with
  `g 0 = 0` and `g 1 = 1` sends the boundary into the boundary.
* `Cube.append_mem_boundary_iff`, `Cube.preimage_appendHomeomorph_boundary`: the boundary of
  `I^(Fin (m + n))` is `∂Iᵐ × Iⁿ ∪ Iᵐ × ∂Iⁿ`.
* `Cube.snoc_mem_boundary_iff`: appending a last coordinate lands on the boundary of the cube
  exactly when the first coordinates or the last one do.
* `Cube.dense_boundary`: for an infinite index set the boundary of `I^N` is dense.
* `Cube.boundary_eq_empty`: the boundary of the cube over an empty index type is empty.
* `Cube.update_mem_boundary`: changing an endpoint coordinate of a boundary point to an endpoint
  value stays on the boundary.
* `TauCeti.piOptionEquivProdHomeomorph_symm_mem_boundary`: a point of `I × I^N` whose first
  coordinate is `0` or `1`, or whose second lies on the boundary of `I^N`, is sent to the boundary
  of `I^(Option N)`.
* `TauCeti.Cube.prodBoundary`: the boundary of the cube `I × I^N`, matching the boundary of
  `I^(Option N)` by `TauCeti.piOptionEquivProdHomeomorph_mem_prodBoundary_iff`.
* `TauCeti.squareBoundary`, `TauCeti.squareBoundary_eq_preimage_cubeBoundary`,
  `TauCeti.isClosed_squareBoundary`: the four sides of the unit square `I × I`, identified with
  `Cube.boundary (Fin 2)`.
* `TauCeti.continuousOn_boundary_of_edges`: a map on `P × I²` continuous on each closed edge of
  the square is continuous on `P × ∂I²`.
* `TauCeti.continuousOn_boundary_of_continuous_edges`: a map on the square whose restrictions
  `s ↦ (s, 0)`, `t ↦ (0, t)`, `t ↦ (1, t)` and `s ↦ (s, 1)` to the edges are continuous is
  continuous on `∂I²`.
* `TauCeti.exists_continuousOn_boundary_of_edges`: functions continuous on the four edges of the
  square and agreeing at the corners glue to a function continuous on `∂I²`.
* `TauCeti.Cube.update_mem_prodBoundary`: changing a coordinate of the second component of a
  boundary point of `I × I^N`, keeping its endpoint values, stays on the boundary.
* `GenLoop.ofProd`: a map `I × I^N → X` taking the value `x` on `TauCeti.Cube.prodBoundary N`,
  read as a generalized loop in `Ω^ (Option N) X x`; conversely
  `GenLoop.apply_symm_of_mem_prodBoundary` evaluates such a loop on that boundary.
* `TauCeti.cubeSplitHomeomorph`: the homeomorphism `I^(Fin (n + 1)) ≃ₜ I × I^(Fin n)` splitting
  off the first coordinate, matching the boundaries by
  `TauCeti.cubeSplitHomeomorph_mem_prodBoundary_iff`.
-/

public section

open scoped Topology unitInterval in
/-- A point of the cube `I^(Option N)` lies on its boundary exactly when its `none` coordinate is
`0` or `1`, or its remaining coordinates lie on the boundary of `I^N`. -/
theorem Cube.boundary_option_iff {N : Type*} {y : I^(Option N)} :
    y ∈ Cube.boundary (Option N) ↔
      (y none = 0 ∨ y none = 1) ∨ (fun k => y (some k)) ∈ Cube.boundary N := by
  constructor
  · rintro ⟨_ | k, hk⟩
    exacts [Or.inl hk, Or.inr ⟨k, hk⟩]
  · rintro (h | ⟨k, hk⟩)
    exacts [⟨none, h⟩, ⟨some k, hk⟩]

open scoped Topology unitInterval in
/-- Changing the coordinate `j` of a point on the boundary of `I^N` keeps it on the boundary,
provided an endpoint value of that coordinate is changed to an endpoint value. -/
theorem Cube.update_mem_boundary {N : Type*} [DecidableEq N] {t : I^N}
    (ht : t ∈ Cube.boundary N) {j : N} {v : I} (hv : t j = 0 ∨ t j = 1 → v = 0 ∨ v = 1) :
    Function.update t j v ∈ Cube.boundary N := by
  obtain ⟨k, hk⟩ := ht
  by_cases hkj : k = j
  · subst hkj
    exact ⟨k, by simpa using hv hk⟩
  · exact ⟨k, by simpa [Function.update_of_ne hkj] using hk⟩

open scoped Topology unitInterval in
/-- The cube over an empty index type is a point, and its boundary is empty. -/
@[simp]
theorem Cube.boundary_eq_empty {N : Type*} [IsEmpty N] : Cube.boundary N = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨i, _⟩ ↦ isEmptyElim i

open scoped Topology unitInterval in
/-- The boundary of a cube over a finite index type is closed: it is the finite union of the
faces `{y | y i = 0}` and `{y | y i = 1}`. -/
theorem Cube.isClosed_boundary {N : Type*} [Finite N] : IsClosed (Cube.boundary N) := by
  have h : Cube.boundary N = ⋃ i, ({y : I^N | y i = 0} ∪ {y | y i = 1}) := by
    ext y
    simp [Cube.boundary]
  rw [h]
  exact isClosed_iUnion_of_finite fun i ↦
    (isClosed_eq (continuous_apply i) continuous_const).union
      (isClosed_eq (continuous_apply i) continuous_const)

open scoped Topology unitInterval in
/-- A point of the cube `I^(Fin (n + 1))` lies on its boundary exactly when its first coordinate
is `0` or `1`, or its remaining coordinates `Fin.tail y` lie on the boundary of `I^(Fin n)`. -/
theorem Cube.boundary_fin_succ_iff {n : ℕ} {y : I^(Fin (n + 1))} :
    y ∈ Cube.boundary (Fin (n + 1)) ↔
      (y 0 = 0 ∨ y 0 = 1) ∨ Fin.tail y ∈ Cube.boundary (Fin n) := by
  constructor
  · rintro ⟨j, hj⟩
    cases j using Fin.cases with
    | zero => exact Or.inl hj
    | succ k => exact Or.inr ⟨k, hj⟩
  · rintro (h | ⟨k, hk⟩)
    exacts [⟨0, h⟩, ⟨k.succ, hk⟩]

open scoped Topology unitInterval in
/-- A point of the cube `I^(Fin 1)` lies on its boundary exactly when its coordinate is `0` or
`1`. -/
theorem Cube.boundary_fin_one_iff {y : I^(Fin 1)} :
    y ∈ Cube.boundary (Fin 1) ↔ y 0 = 0 ∨ y 0 = 1 := by
  rw [Cube.boundary_fin_succ_iff]
  simp

open scoped Topology unitInterval in
/-- A point of the cube `I^(Fin 2)` lies on its boundary exactly when either of its coordinates is
`0` or `1`. -/
theorem Cube.boundary_fin_two_iff {y : I^(Fin 2)} :
    y ∈ Cube.boundary (Fin 2) ↔ y 0 = 0 ∨ y 0 = 1 ∨ y 1 = 0 ∨ y 1 = 1 := by
  rw [Cube.boundary_fin_succ_iff, Cube.boundary_fin_one_iff]
  simp [Fin.tail, or_assoc]

open scoped unitInterval in
/-- A reparametrization `(s, t) ↦ (g s, t)` of the square with `g 0 = 0` and `g 1 = 1` sends its
boundary into its boundary. -/
theorem Cube.vecCons_comp_mem_boundary {g : I → I} (hg₀ : g 0 = 0) (hg₁ : g 1 = 1)
    {y : Fin 2 → I} (hy : y ∈ Cube.boundary (Fin 2)) :
    ![g (y 0), y 1] ∈ Cube.boundary (Fin 2) := by
  rw [Cube.boundary_fin_two_iff] at hy ⊢
  rcases hy with hy | hy | hy
  · simp [hy, hg₀]
  · simp [hy, hg₁]
  · simp [hy]

open scoped Topology unitInterval in
/-- A point `Fin.append x y` of the cube `I^(Fin (m + n))` lies on its boundary exactly when `x`
lies on the boundary of `I^(Fin m)` or `y` lies on the boundary of `I^(Fin n)`. This is the
`Fin`-indexed form of Mathlib's `Cube.boundary_sum_iff`. -/
theorem Cube.append_mem_boundary_iff {m n : ℕ} {x : I^(Fin m)} {y : I^(Fin n)} :
    Fin.append x y ∈ Cube.boundary (Fin (m + n)) ↔
      x ∈ Cube.boundary (Fin m) ∨ y ∈ Cube.boundary (Fin n) := by
  constructor
  · rintro ⟨j, hj⟩
    induction j using Fin.addCases with
    | left i => exact Or.inl ⟨i, by simpa using hj⟩
    | right i => exact Or.inr ⟨i, by simpa using hj⟩
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact ⟨Fin.castAdd n i, by simpa using hi⟩
    · exact ⟨Fin.natAdd m i, by simpa using hi⟩

open scoped Topology unitInterval in
/-- **Appending a last coordinate to a point of the cube.** The point `Fin.snoc y t` of
`I^(Fin (n + 1))` lies on its boundary exactly when `y` lies on the boundary of `I^(Fin n)` or `t`
is `0` or `1`. -/
theorem Cube.snoc_mem_boundary_iff {n : ℕ} {y : I^(Fin n)} {t : I} :
    (Fin.snoc y t : I^(Fin (n + 1))) ∈ Cube.boundary (Fin (n + 1)) ↔
      y ∈ Cube.boundary (Fin n) ∨ t = 0 ∨ t = 1 := by
  simp only [Cube.boundary, Set.mem_ofPred_eq, Fin.exists_fin_succ', Fin.snoc_castSucc,
    Fin.snoc_last]

open scoped Topology unitInterval in
/-- **The boundary of a product of cubes**: under the homeomorphism
`Fin.appendHomeomorph : I^(Fin m) × I^(Fin n) ≃ₜ I^(Fin (m + n))`, the boundary of `I^(Fin (m + n))`
is `∂Iᵐ × Iⁿ ∪ Iᵐ × ∂Iⁿ`. -/
theorem Cube.preimage_appendHomeomorph_boundary (m n : ℕ) :
    Fin.appendHomeomorph (X := I) m n ⁻¹' Cube.boundary (Fin (m + n)) =
      Cube.boundary (Fin m) ×ˢ Set.univ ∪ Set.univ ×ˢ Cube.boundary (Fin n) := by
  ext ⟨x, y⟩
  simp only [Set.mem_preimage, Set.mem_union, Set.mem_prod, Set.mem_univ, and_true, true_and]
  exact Cube.append_mem_boundary_iff

open scoped Topology unitInterval in
/-- **The boundary of a cube indexed by an infinite set is dense.** -/
theorem Cube.dense_boundary (N : Type*) [Infinite N] : Dense (Cube.boundary N) := fun y ↦ by
  -- A basic open set constrains only finitely many coordinates, so it meets the boundary through
  -- a free coordinate set to `0`.
  rw [mem_closure_iff]
  intro U hU hyU
  obtain ⟨s, u, hu, hsU⟩ := isOpen_pi_iff.1 hU y hyU
  classical
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset s
  refine ⟨Function.update y i 0, hsU fun a ha ↦ ?_, i, Or.inl (by simp)⟩
  rw [Function.update_of_ne (by rintro rfl; exact hi (Finset.mem_coe.1 ha))]
  exact (hu a ha).2

namespace TauCeti

open scoped Topology Topology.Homotopy
open unitInterval

variable {N : Type*}

/-- The boundary of the cube `I × I^N`: the points whose first coordinate is `0` or `1`, or whose
second coordinate lies on the boundary of `I^N`. -/
def Cube.prodBoundary (N : Type*) : Set (I × I^N) :=
  {y | (y.1 = 0 ∨ y.1 = 1) ∨ y.2 ∈ Cube.boundary N}

@[simp]
theorem Cube.mem_prodBoundary_iff {y : I × I^N} :
    y ∈ Cube.prodBoundary N ↔ (y.1 = 0 ∨ y.1 = 1) ∨ y.2 ∈ Cube.boundary N :=
  Iff.rfl

theorem Cube.mk_zero_mem_prodBoundary (t : I^N) : ((0, t) : I × I^N) ∈ Cube.prodBoundary N :=
  .inl (.inl rfl)

theorem Cube.mk_mem_prodBoundary {s : I} {t : I^N} (h : s = 1 ∨ t ∈ Cube.boundary N) :
    ((s, t) : I × I^N) ∈ Cube.prodBoundary N :=
  h.elim (fun hs => .inl (.inr hs)) .inr

/-- The boundary of the unit square `I × I`, consisting of its four sides. -/
def squareBoundary : Set (I × I) :=
  {p | p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1}

@[simp]
theorem mem_squareBoundary_iff {p : I × I} :
    p ∈ squareBoundary ↔ p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1 :=
  Iff.rfl

/-- Under `Homeomorph.finTwoArrow.symm : I × I ≃ₜ I^(Fin 2)`, `TauCeti.squareBoundary` is the
preimage of `Cube.boundary (Fin 2)`. -/
theorem squareBoundary_eq_preimage_cubeBoundary :
    squareBoundary = Homeomorph.finTwoArrow.symm ⁻¹' Cube.boundary (Fin 2) := by
  ext p
  rw [Set.mem_preimage, Cube.boundary_fin_two_iff, mem_squareBoundary_iff]
  have hp : (Homeomorph.finTwoArrow.symm p 0, Homeomorph.finTwoArrow.symm p 1) = p :=
    (congrFun Homeomorph.finTwoArrow_apply _).symm.trans (Homeomorph.finTwoArrow.apply_symm_apply p)
  have hp₀ : Homeomorph.finTwoArrow.symm p 0 = p.1 := congrArg Prod.fst hp
  have hp₁ : Homeomorph.finTwoArrow.symm p 1 = p.2 := congrArg Prod.snd hp
  rw [hp₀, hp₁]

/-- The boundary of the unit square `I × I` is closed. -/
theorem isClosed_squareBoundary : IsClosed squareBoundary :=
  squareBoundary_eq_preimage_cubeBoundary ▸
    Cube.isClosed_boundary.preimage Homeomorph.finTwoArrow.symm.continuous

/-- **Continuity along the boundary, edge by edge.** A map on `P × I²`, for a parameter space `P`,
that is continuous on each of the four closed edges `y₁ = 0`, `y₀ = 0`, `y₀ = 1` and `y₁ = 1` of
the square is continuous on `P × ∂I²`. -/
theorem continuousOn_boundary_of_edges {P Z : Type*} [TopologicalSpace P] [TopologicalSpace Z]
    {g : P × (Fin 2 → I) → Z} (hB : ContinuousOn g {q | q.2 1 = 0})
    (hL : ContinuousOn g {q | q.2 0 = 0}) (hR : ContinuousOn g {q | q.2 0 = 1})
    (hT : ContinuousOn g {q | q.2 1 = 1}) : ContinuousOn g (Set.univ ×ˢ Cube.boundary (Fin 2)) := by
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
  have hy (y : Fin 2 → I) : f y = f ![y 0, y 1] :=
    congrArg f (by ext i; fin_cases i <;> rfl)
  have hfc := continuousOn_boundary_of_edges (P := Unit) (g := fun q ↦ f q.2)
    ((hB.comp h0).continuousOn.congr fun q (hq : q.2 1 = 0) ↦ by simp [hy q.2, hq])
    ((hL.comp h1).continuousOn.congr fun q (hq : q.2 0 = 0) ↦ by simp [hy q.2, hq])
    ((hR.comp h1).continuousOn.congr fun q (hq : q.2 0 = 1) ↦ by simp [hy q.2, hq])
    ((hT.comp h0).continuousOn.congr fun q (hq : q.2 1 = 1) ↦ by simp [hy q.2, hq])
  exact hfc.comp (continuous_const (y := ()).prodMk continuous_id).continuousOn
    fun y hy ↦ ⟨Set.mem_univ _, hy⟩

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
  have hfB : Set.EqOn f (fun y ↦ fB (y 0)) {y | y 1 = 0} := fun y (hy : y 1 = 0) ↦ by simp [f, hy]
  have hfL : Set.EqOn f (fun y ↦ fL (y 1)) {y | y 0 = 0} := fun y (hy : y 0 = 0) ↦ by
    by_cases h1 : y 1 = 0 <;> simp [f, h1, hy, h₀₀]
  have hfR : Set.EqOn f (fun y ↦ fR (y 1)) {y | y 0 = 1} := fun y (hy : y 0 = 1) ↦ by
    by_cases h1 : y 1 = 0 <;> simp [f, h1, hy, h₁₀]
  have hfT : Set.EqOn f (fun y ↦ fT (y 0)) {y | y 1 = 1} := fun y (hy : y 1 = 1) ↦ by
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

/-- Changing the coordinate `j` of the second component of a point on the boundary of `I × I^N`
keeps it on the boundary, provided an endpoint value of that coordinate is left unchanged. -/
theorem Cube.update_mem_prodBoundary [DecidableEq N] {j : N} {w : I × I^N}
    (hw : w ∈ Cube.prodBoundary N) {a : I} (ha : w.2 j = 0 ∨ w.2 j = 1 → a = w.2 j) :
    (w.1, Function.update w.2 j a) ∈ Cube.prodBoundary N := by
  rcases Cube.mem_prodBoundary_iff.1 hw with hs | ⟨i, hi⟩
  · exact Cube.mem_prodBoundary_iff.2 (.inl hs)
  refine Cube.mem_prodBoundary_iff.2 (.inr ⟨i, ?_⟩)
  dsimp only
  by_cases hij : i = j
  · subst hij
    rwa [Function.update_self, ha hi]
  · rwa [Function.update_of_ne hij]

/-- `TauCeti.piOptionEquivProdHomeomorph` identifies the boundary of `I^(Option N)` with the
boundary of `I × I^N`. -/
theorem piOptionEquivProdHomeomorph_mem_prodBoundary_iff {y : I^(Option N)} :
    piOptionEquivProdHomeomorph (fun _ => I) y ∈ Cube.prodBoundary N ↔
      y ∈ Cube.boundary (Option N) := by
  simp [Cube.boundary_option_iff]

/-- A point on the boundary of `I × I^N` corresponds to a point on the boundary of
`I^(Option N)`. -/
theorem piOptionEquivProdHomeomorph_symm_mem_boundary {y : I × I^N}
    (h : y ∈ Cube.prodBoundary N) :
    (piOptionEquivProdHomeomorph fun _ : Option N => I).symm y ∈ Cube.boundary (Option N) :=
  piOptionEquivProdHomeomorph_mem_prodBoundary_iff.1 (by rwa [Homeomorph.apply_symm_apply])

/-- A generalized loop on `I^(Option N)` takes its basepoint at every point `(s, t)` of `I × I^N`
with `s = 0`, `s = 1` or `t` on the boundary of `I^N`. -/
theorem _root_.GenLoop.apply_symm_of_mem_prodBoundary {X : Type*} [TopologicalSpace X] {x : X}
    (γ : Ω^ (Option N) X x) {y : I × I^N} (hy : y ∈ Cube.prodBoundary N) :
    γ ((piOptionEquivProdHomeomorph fun _ => I).symm y) = x :=
  GenLoop.boundary γ _ (piOptionEquivProdHomeomorph_symm_mem_boundary hy)

/-- A map `I × I^N → X` taking the value `x` on the boundary of `I × I^N`, read as a generalized
loop on `I^(Option N)` through `TauCeti.piOptionEquivProdHomeomorph`. -/
def _root_.GenLoop.ofProd {X : Type*} [TopologicalSpace X] {x : X} (c : C(I × I^N, X))
    (hc : ∀ y ∈ Cube.prodBoundary N, c y = x) : Ω^ (Option N) X x :=
  ⟨c.comp (piOptionEquivProdHomeomorph fun _ : Option N => I).toContinuousMap, fun _ hz =>
    hc _ (piOptionEquivProdHomeomorph_mem_prodBoundary_iff.2 hz)⟩

@[simp]
theorem _root_.GenLoop.ofProd_apply {X : Type*} [TopologicalSpace X] {x : X} (c : C(I × I^N, X))
    (hc : ∀ y ∈ Cube.prodBoundary N, c y = x) (z : I^(Option N)) :
    GenLoop.ofProd c hc z = c (piOptionEquivProdHomeomorph (fun _ => I) z) :=
  (rfl)

/-- The homeomorphism `Iⁿ⁺¹ ≃ₜ I × Iⁿ` splitting a point into its first coordinate and the
remaining ones, `Fin.consEquiv` as a homeomorphism. -/
def cubeSplitHomeomorph (n : ℕ) : (I^(Fin (n + 1))) ≃ₜ I × (I^(Fin n)) where
  toEquiv := (Fin.consEquiv fun _ ↦ I).symm
  continuous_toFun := (continuous_apply 0).prodMk continuous_id.finTail
  continuous_invFun := continuous_fst.finCons (A := fun _ ↦ I) continuous_snd

@[simp]
theorem cubeSplitHomeomorph_apply {n : ℕ} (z : I^(Fin (n + 1))) :
    cubeSplitHomeomorph n z = (z 0, Fin.tail z) :=
  (rfl)

@[simp]
theorem cubeSplitHomeomorph_symm_apply {n : ℕ} (x : I × (I^(Fin n))) :
    (cubeSplitHomeomorph n).symm x = Fin.cons x.1 x.2 :=
  (rfl)

/-- `TauCeti.cubeSplitHomeomorph` identifies the boundary of `I^(Fin (n + 1))` with the boundary
of `I × I^(Fin n)`. -/
theorem cubeSplitHomeomorph_mem_prodBoundary_iff {n : ℕ} {y : I^(Fin (n + 1))} :
    cubeSplitHomeomorph n y ∈ Cube.prodBoundary (Fin n) ↔ y ∈ Cube.boundary (Fin (n + 1)) :=
  Cube.boundary_fin_succ_iff.symm

/-- A point on the boundary of `I × I^(Fin n)` corresponds to a point on the boundary of
`I^(Fin (n + 1))`. -/
theorem cubeSplitHomeomorph_symm_mem_boundary {n : ℕ} {y : I × I^(Fin n)}
    (h : y ∈ Cube.prodBoundary (Fin n)) :
    (cubeSplitHomeomorph n).symm y ∈ Cube.boundary (Fin (n + 1)) :=
  cubeSplitHomeomorph_mem_prodBoundary_iff.1 (by rwa [Homeomorph.apply_symm_apply])

/-- The straight-line path in the unit interval `I` from `a` to `0`, given by `t ↦ a * σ t`
where `σ` is the interval symmetry `t ↦ 1 - t`. -/
@[expose] def pathTowardZero (a : I) : Path a 0 where
  toFun t := a * σ t
  continuous_toFun := by
    rw [continuous_induced_rng]
    simp only [Function.comp_def, Set.Icc.coe_mul, coe_symm_eq]
    fun_prop
  source' := by simp [symm_zero]
  target' := by simp [symm_one]

@[simp]
theorem pathTowardZero_apply (a t : I) : pathTowardZero a t = a * σ t := rfl

/-- The straight-line homotopy from the zero vertex to the identity on a standard cube. -/
def cubeContraction (N : Type*) :
    ContinuousMap.Homotopy (ContinuousMap.const (N → I) (fun _ ↦ 0))
      (ContinuousMap.id (N → I)) where
  toFun p i := Set.Icc.convexComb 0 (p.2 i) p.1
  continuous_toFun := by
    apply continuous_pi
    intro i
    have hc : Continuous (fun p : I × (N → I) ↦ ((0 : I), p.2 i, p.1)) := by fun_prop
    exact Set.Icc.continuous_convexComb_prod.comp hc
  map_zero_left := by intro x; ext i; simp
  map_one_left := by intro x; ext i; simp

@[simp]
theorem cubeContraction_apply (N : Type*) (t : I) (x : N → I) (i : N) :
    cubeContraction N (t, x) i = Set.Icc.convexComb 0 (x i) t :=
  (rfl)

/-- The straight-line contraction of the cube fixes its corner `0` at all times. -/
@[simp]
theorem cubeContraction_apply_zero (N : Type*) (t : I) : cubeContraction N (t, 0) = 0 :=
  funext fun _ => by rw [cubeContraction_apply]; exact Set.Icc.convexComb_eq _ _

/-- The cube `I^N` is contractible, by the straight-line contraction onto its corner `0`. -/
instance (N : Type*) : ContractibleSpace (N → I) :=
  (contractible_iff_id_nullhomotopic _).2 ⟨fun _ ↦ 0, ⟨(cubeContraction N).symm⟩⟩

section Halves

variable [DecidableEq N]

/-- The affine map of the cube onto its half `tᵢ ≤ 1/2`, rescaling the `i`-th coordinate by
`tᵢ ↦ tᵢ / 2`. -/
noncomputable def cubeLeftHalf (i : N) : C(I^N, I^N) where
  toFun y := Function.update y i ⟨(y i : ℝ) / 2, by linarith [nonneg (y i)],
    by linarith [le_one (y i)]⟩
  continuous_toFun := by fun_prop

/-- The affine map of the cube onto its half `tᵢ ≥ 1/2`, rescaling the `i`-th coordinate by
`tᵢ ↦ (tᵢ + 1) / 2`. -/
noncomputable def cubeRightHalf (i : N) : C(I^N, I^N) where
  toFun y := Function.update y i ⟨((y i : ℝ) + 1) / 2, by linarith [nonneg (y i)],
    by linarith [le_one (y i)]⟩
  continuous_toFun := by fun_prop

@[simp]
theorem coe_cubeLeftHalf_apply_self (i : N) (y : I^N) : (cubeLeftHalf i y i : ℝ) = y i / 2 := by
  simp [cubeLeftHalf]

@[simp]
theorem cubeLeftHalf_apply_of_ne {i j : N} (h : j ≠ i) (y : I^N) : cubeLeftHalf i y j = y j := by
  simp [cubeLeftHalf, h]

@[simp]
theorem coe_cubeRightHalf_apply_self (i : N) (y : I^N) :
    (cubeRightHalf i y i : ℝ) = (y i + 1) / 2 := by
  simp [cubeRightHalf]

@[simp]
theorem cubeRightHalf_apply_of_ne {i j : N} (h : j ≠ i) (y : I^N) : cubeRightHalf i y j = y j := by
  simp [cubeRightHalf, h]

/-- Restoring the `i`-th coordinate undoes `cubeLeftHalf i`. -/
@[simp]
theorem update_cubeLeftHalf_self (i : N) (y : I^N) :
    Function.update (cubeLeftHalf i y) i (y i) = y := by
  ext j
  rcases eq_or_ne j i with rfl | h
  · simp
  · simp [h]

/-- Restoring the `i`-th coordinate undoes `cubeRightHalf i`. -/
@[simp]
theorem update_cubeRightHalf_self (i : N) (y : I^N) :
    Function.update (cubeRightHalf i y) i (y i) = y := by
  ext j
  rcases eq_or_ne j i with rfl | h
  · simp
  · simp [h]

/-- `cubeLeftHalf i` halves the `i`-th coordinate and keeps the others. -/
theorem cubeLeftHalf_update {i : N} {u v : I} (h : (u : ℝ) / 2 = v) (y : I^N) :
    cubeLeftHalf i (Function.update y i u) = Function.update y i v := by
  ext j
  rcases eq_or_ne j i with rfl | hj
  · simp [h]
  · simp [hj]

/-- `cubeRightHalf i` sends the `i`-th coordinate `u` to `(u + 1) / 2` and keeps the others. -/
theorem cubeRightHalf_update {i : N} {u v : I} (h : ((u : ℝ) + 1) / 2 = v) (y : I^N) :
    cubeRightHalf i (Function.update y i u) = Function.update y i v := by
  ext j
  rcases eq_or_ne j i with rfl | hj
  · simp [h]
  · simp [hj]

/-- Reindexing the coordinates along an injective map `f` intertwines `cubeLeftHalf (f k)` with
`cubeLeftHalf k`. -/
theorem cubeLeftHalf_comp_of_injective {M : Type*} [DecidableEq M] {f : M → N}
    (hf : Function.Injective f) (k : M) (y : I^N) :
    cubeLeftHalf (f k) y ∘ f = cubeLeftHalf k (y ∘ f) := by
  ext l
  rcases eq_or_ne l k with rfl | hl
  · simp
  · simp [hl, hf.ne hl]

/-- Reindexing the coordinates along an injective map `f` intertwines `cubeRightHalf (f k)` with
`cubeRightHalf k`. -/
theorem cubeRightHalf_comp_of_injective {M : Type*} [DecidableEq M] {f : M → N}
    (hf : Function.Injective f) (k : M) (y : I^N) :
    cubeRightHalf (f k) y ∘ f = cubeRightHalf k (y ∘ f) := by
  ext l
  rcases eq_or_ne l k with rfl | hl
  · simp
  · simp [hl, hf.ne hl]

/-- `cubeLeftHalf i` maps the boundary of the cube into the boundary together with the wall
`tᵢ = 1/2`. -/
theorem mapsTo_cubeLeftHalf (i : N) :
    Set.MapsTo (cubeLeftHalf i) (Cube.boundary N)
      (Cube.boundary N ∪ {y | (y i : ℝ) = 1 / 2}) := by
  rintro y ⟨j, hj⟩
  rcases eq_or_ne j i with rfl | hji
  · rcases hj with hj | hj
    · exact .inl ⟨j, .inl (Subtype.ext (by simp [hj]))⟩
    · exact .inr (by simp [hj])
  · exact .inl ⟨j, by rwa [cubeLeftHalf_apply_of_ne hji]⟩

/-- `cubeRightHalf i` maps the boundary of the cube into the boundary together with the wall
`tᵢ = 1/2`. -/
theorem mapsTo_cubeRightHalf (i : N) :
    Set.MapsTo (cubeRightHalf i) (Cube.boundary N)
      (Cube.boundary N ∪ {y | (y i : ℝ) = 1 / 2}) := by
  rintro y ⟨j, hj⟩
  rcases eq_or_ne j i with rfl | hji
  · rcases hj with hj | hj
    · exact .inr (by simp [hj])
    · exact .inl ⟨j, .inr (Subtype.ext (by norm_num [hj]))⟩
  · exact .inl ⟨j, by rwa [cubeRightHalf_apply_of_ne hji]⟩

end Halves

/-- The cube `I^N` is path connected: every point is joined to the corner `0` by the pointwise
product of the coordinate paths `pathTowardZero`. -/
theorem isPathConnected_cube : IsPathConnected (Set.univ : Set (I^N)) :=
  ⟨fun _ => 0, Set.mem_univ _, fun {y} _ =>
    ⟨(Path.pi fun j => pathTowardZero (y j)).symm, fun _ => Set.mem_univ _⟩⟩

/-- The corner `0` lies on the boundary of the cube (any coordinate is `0`). -/
theorem zero_mem_cubeBoundary [Nonempty N] : (0 : I^N) ∈ Cube.boundary N :=
  ⟨Classical.arbitrary N, Or.inl rfl⟩

variable (N) in
/-- The equivalence relation on the cube `I^N` identifying all points of its boundary with each
other, and no other points.  The quotient is the cube modulo its boundary. -/
def cubeBoundarySetoid : Setoid (I^N) where
  r y z := y = z ∨ y ∈ Cube.boundary N ∧ z ∈ Cube.boundary N
  iseqv :=
    { refl := fun _ ↦ .inl rfl
      symm := fun h ↦ h.elim (fun h ↦ .inl h.symm) fun h ↦ .inr h.symm
      trans := by
        rintro _ _ _ (rfl | ⟨hy, hz⟩) (rfl | ⟨hz', hw⟩)
        exacts [.inl rfl, .inr ⟨hz', hw⟩, .inr ⟨hy, hz⟩, .inr ⟨hy, hw⟩] }

lemma cubeBoundarySetoid_iff {y z : I^N} :
    cubeBoundarySetoid N y z ↔ y = z ∨ y ∈ Cube.boundary N ∧ z ∈ Cube.boundary N :=
  Iff.rfl

section Paths

variable [DecidableEq N]

/-- The path in `I^N` dragging every coordinate other than `i₀` to `0`, while holding the
`i₀`-coordinate fixed at `y i₀`. Its endpoint is supported on `i₀`. -/
private def cubeCollapseComplement (i₀ : N) (y : I^N) :
    Path y (Function.update (0 : I^N) i₀ (y i₀)) where
  toFun t := Function.update (fun j => pathTowardZero (y j) t) i₀ (y i₀)
  continuous_toFun :=
    (continuous_pi fun j => (pathTowardZero (y j)).continuous).update i₀ continuous_const
  source' := by
    simp only [Path.source]
    exact Function.update_eq_self i₀ y
  target' := by
    simp only [Path.target]
    rfl

@[simp]
private theorem cubeCollapseComplement_apply (i₀ : N) (y : I^N) (t : I) :
    cubeCollapseComplement i₀ y t
      = Function.update (fun j => pathTowardZero (y j) t) i₀ (y i₀) := rfl

/-- The path in `I^N` dragging the `i₀`-coordinate from `a` to `0`, with every other
coordinate held at `0`. It runs from the point supported on `i₀` back to the corner `0`. -/
private def cubeCollapseCoord (i₀ : N) (a : I) : Path (Function.update (0 : I^N) i₀ a) 0 where
  toFun t := Function.update (0 : I^N) i₀ (pathTowardZero a t)
  continuous_toFun := continuous_const.update i₀ (pathTowardZero a).continuous
  source' := by simp only [Path.source]
  target' := by
    simp only [Path.target]
    exact Function.update_eq_self i₀ (0 : I^N)

@[simp]
private theorem cubeCollapseCoord_apply (i₀ : N) (a t : I) :
    cubeCollapseCoord i₀ a t = Function.update (0 : I^N) i₀ (pathTowardZero a t) := rfl

end Paths

/-- The boundary of the cube `I^N` is path connected once the index type has at least two
elements. Any boundary point `y`, extreme in some coordinate `i₀`, is joined to the corner `0`
in two phases: first collapse every other coordinate to `0` (keeping `i₀` extreme), then
collapse the `i₀`-coordinate (keeping a *different* coordinate `j₀` at `0`). The two-element
hypothesis provides the index `j₀ ≠ i₀`. -/
theorem isPathConnected_cubeBoundary [Nontrivial N] : IsPathConnected (Cube.boundary N) := by
  classical
  refine ⟨0, zero_mem_cubeBoundary, fun {y} hy => ?_⟩
  obtain ⟨i₀, hi₀⟩ := hy
  obtain ⟨j₀, hj₀⟩ := exists_ne i₀
  have h1 : JoinedIn (Cube.boundary N) y (Function.update (0 : I^N) i₀ (y i₀)) :=
    ⟨cubeCollapseComplement i₀ y, fun t =>
      ⟨i₀, by rw [cubeCollapseComplement_apply, Function.update_self]; exact hi₀⟩⟩
  have h2 : JoinedIn (Cube.boundary N) (Function.update (0 : I^N) i₀ (y i₀)) 0 :=
    ⟨cubeCollapseCoord i₀ (y i₀), fun t =>
      ⟨j₀, Or.inl <| by rw [cubeCollapseCoord_apply, Function.update_of_ne hj₀]; rfl⟩⟩
  exact (h1.trans h2).symm

end TauCeti
