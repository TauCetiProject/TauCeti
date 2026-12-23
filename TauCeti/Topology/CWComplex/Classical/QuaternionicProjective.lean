/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.CWComplex.Classical.Finite
public import TauCeti.Analysis.Normed.Lp.PiLp.HemispherePoint
public import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
public import TauCeti.Topology.CWComplex.Classical.FiniteCWType
public import TauCeti.Topology.CWComplex.Classical.Skeleton.Basic
public import TauCeti.Topology.QuaternionicProjectiveSpace.Homogeneous

/-!
# The CW structure on quaternionic projective space

Quaternionic projective space `HPⁿ`, the quotient of the unit sphere `S⁴ⁿ⁺³ ⊆ ℍⁿ⁺¹` by right
multiplication by the unit quaternions (`TauCeti.QuaternionicProjectiveSpace`), is a finite CW
complex with one cell in each dimension `0, 4, …, 4n` and no other cells
(`TauCeti.QuaternionicProjectiveSpace.cwComplex`).

Write `HPⁱ ⊆ HPⁿ` for the classes of unit vectors whose coordinates beyond `i` vanish. The open
`4i`-cell is `HPⁱ ∖ HPⁱ⁻¹`, the classes of unit vectors `y` with `yᵢ ≠ 0` and `yⱼ = 0` for `j > i`
(`TauCeti.QuaternionicProjectiveSpace.openCell`). Its characteristic map
(`TauCeti.QuaternionicProjectiveSpace.cellMap`) sends a point `v` of the closed unit disk
`D⁴ⁱ ⊆ ℍⁱ` to the class of `(v, √(1 - ‖v‖²), 0, …, 0)` (`TauCeti.hemispherePoint`), a unit
vector whose coordinate `i` is real and nonnegative. Every class in the open cell has exactly one
representative with `yᵢ` real and positive, obtained by multiplying on the right by the unit
quaternion `‖yᵢ‖⁻¹ yᵢ*` (`Quaternion.mul_inv_norm_smul_star`), so the map is a bijection from
the open disk onto the open cell. On the boundary sphere `S⁴ⁱ⁻¹` it is the quotient map
`S⁴ⁱ⁻¹ → HPⁱ⁻¹`, which lands in the cells of lower dimension. The domains of the characteristic
maps of Mathlib's `Topology.CWComplex` are closed balls of the sup norm on
`Fin (4i) → ℝ`; they are carried onto the Euclidean disks of `ℍⁱ` by the radial homeomorphism
`ContinuousLinearEquiv.unitBallHomeomorph` of the real coordinates
`TauCeti.quaternionPiLpRealCoords`, which list the coordinates `re, imI, imJ, imK` of each
quaternionic coordinate in turn.

The `0`-cell is the base point `[e₀]`
(`TauCeti.QuaternionicProjectiveSpace.basePoint_mem_skeletonLT_one_cwComplex`), so `HPⁿ` is a
CW complex based at a `0`-cell.

## Main declarations

* `TauCeti.QuaternionicProjectiveSpace.openCell`: the open `4i`-cell `HPⁱ ∖ HPⁱ⁻¹`.
* `TauCeti.QuaternionicProjectiveSpace.cellMap`: the characteristic map of the `4i`-cell, with
  `TauCeti.QuaternionicProjectiveSpace.cellMap_apply` its formula on the closed ball and
  `TauCeti.QuaternionicProjectiveSpace.cellMap_symm_mk` the formula for its inverse.
* `TauCeti.QuaternionicProjectiveSpace.cwComplex`: the CW structure on `HPⁿ`, with characteristic
  maps `cellMap` (`TauCeti.QuaternionicProjectiveSpace.map_cwComplex`); it is finite
  (`TauCeti.QuaternionicProjectiveSpace.finite_cwComplex`) with one cell in each dimension
  `m ≤ 4n` divisible by `4` and none otherwise
  (`TauCeti.QuaternionicProjectiveSpace.nat_card_cell_cwComplex`).
* `TauCeti.QuaternionicProjectiveSpace.exists_openCell_cwComplex_eq`,
  `TauCeti.QuaternionicProjectiveSpace.exists_openCell_cwComplex_eq_openCell`: the cells of
  `cwComplex n` are exactly the open cells `openCell n i`, in dimension `4i`.
* `TauCeti.QuaternionicProjectiveSpace.skeletonLT_cwComplex_eq_univ`: there are no cells above
  dimension `4n`.
* `TauCeti.QuaternionicProjectiveSpace.mk_mem_skeletonLT_cwComplex_iff`: the `4m`-skeleton is
  `HPᵐ`, the classes of the unit vectors whose coordinates beyond `m` vanish.
* `TauCeti.QuaternionicProjectiveSpace.finiteCWType`: `HPⁿ` has finite CW type.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.2, p. 222 (the CW structure `e⁰ ∪ e⁴ ∪ ⋯ ∪ e⁴ⁿ` on `HPⁿ`), following the
  construction of the cells of `CPⁿ` in Chapter 0, Example 0.6.
* The construction adapts Tau Ceti's CW structure on complex projective space in
  `TauCeti/Topology/CWComplex/Classical/ComplexProjective.lean`, with right multiplication by unit
  quaternions in place of multiplication by unit complex scalars.
-/

public section

noncomputable section

open Metric Set Topology Topology.RelCWComplex MulOpposite
open scoped RightActions Quaternion

namespace TauCeti

namespace QuaternionicProjectiveSpace

variable {n : ℕ}

variable (n) in
/-- The open `4i`-cell of `HPⁿ`: the classes of the unit vectors whose coordinate `i` is nonzero
and whose later coordinates vanish. -/
def openCell (i : Fin (n + 1)) : Set (QuaternionicProjectiveSpace n) :=
  mk n '' {y | (y : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) i ≠ 0 ∧
    ∀ j : Fin (n + 1), i < j → (y : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) j = 0}

/-- The class of a unit vector `y` lies in the open `4i`-cell exactly when `yᵢ ≠ 0` and the
coordinates of `y` beyond `i` vanish. -/
@[simp]
theorem mk_mem_openCell_iff {i : Fin (n + 1)}
    {y : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1} :
    mk n y ∈ openCell n i ↔ (y : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) i ≠ 0 ∧
      ∀ j : Fin (n + 1), i < j → (y : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) j = 0 := by
  refine ⟨?_, fun hy => ⟨y, hy, rfl⟩⟩
  rintro ⟨y', hy', h⟩
  obtain ⟨q, rfl⟩ := (mk_eq_mk_iff n y' y).1 h
  have hq : (q : ℍ) ≠ 0 := ne_zero_of_mem_unit_sphere q
  simpa [hq] using hy'

/-- Distinct open cells of `HPⁿ` are disjoint. -/
theorem disjoint_openCell {i i' : Fin (n + 1)} (h : i ≠ i') :
    Disjoint (openCell n i) (openCell n i') := by
  wlog hlt : i < i' generalizing i i'
  · exact (this h.symm (lt_of_le_of_ne (not_lt.1 hlt) h.symm)).symm
  refine Set.disjoint_left.2 fun p hp hp' => ?_
  obtain ⟨y, rfl⟩ := mk_surjective n p
  exact (mk_mem_openCell_iff.1 hp').1 ((mk_mem_openCell_iff.1 hp).2 i' hlt)

/-- The class of a unit vector whose coordinates from `k` on vanish lies in an open cell `4i` with
`i < k`: the one indexed by its last nonzero coordinate. -/
theorem exists_lt_mk_mem_openCell (y : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1) {k : ℕ}
    (hy : ∀ j : Fin (n + 1), k ≤ j → (y : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) j = 0) :
    ∃ i : Fin (n + 1), (i : ℕ) < k ∧ mk n y ∈ openCell n i := by
  classical
  set S := Finset.univ.filter fun j : Fin (n + 1) => (y : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) j ≠ 0
  have hS : S.Nonempty := by
    by_contra hS
    have h0 : (y : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) = 0 := by
      refine PiLp.ext fun j => ?_
      by_contra hj
      exact hS ⟨j, by simpa [S] using hj⟩
    simpa [h0] using norm_eq_of_mem_sphere y
  have hmem := Finset.mem_filter.1 (S.max'_mem hS)
  refine ⟨S.max' hS, ?_, mk_mem_openCell_iff.2 ⟨hmem.2, fun j hj => ?_⟩⟩
  · by_contra hk
    exact hmem.2 (hy _ (not_lt.1 hk))
  · by_contra hj'
    exact (S.le_max' j (by simpa [S] using hj')).not_gt hj

/-- The first `i` coordinates of the representative of `[y]` whose coordinate `i` is real and
nonnegative, read in the sup-norm ball through the radial homeomorphism of the real
coordinates. -/
private def cellChart (i : Fin (n + 1)) {m : ℕ} (hm : 4 * (i : ℕ) = m)
    (y : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1) : Fin m → ℝ :=
  (quaternionPiLpRealCoords 2 hm).unitBallHomeomorph
    (EuclideanSpace.take i.is_lt.le y.val <• ((‖y.val i‖⁻¹ : ℝ) • star (y.val i)))

private theorem cellChart_op_smul (i : Fin (n + 1)) {m : ℕ} (hm : 4 * (i : ℕ) = m)
    (c : sphere (0 : ℍ) 1) (y : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1) :
    cellChart i hm (y <• c) = cellChart i hm y := by
  have hc : ‖(c : ℍ)‖ = 1 := norm_eq_of_mem_sphere c
  simp only [cellChart]
  congr 1
  refine PiLp.ext fun j => ?_
  simp only [PiLp.smul_apply, EuclideanSpace.take_apply, op_smul_eq_mul, Sphere.coe_op_sphere_smul,
    unop_op]
  rw [mul_assoc, Quaternion.mul_inv_norm_smul_star_mul hc]

/-- The inverse of the characteristic map of the `4i`-cell on the open cell. -/
private def cellMapInv (i : Fin (n + 1)) {m : ℕ} (hm : 4 * (i : ℕ) = m) :
    QuaternionicProjectiveSpace n → (Fin m → ℝ) :=
  QuaternionicProjectiveSpace.lift n (cellChart i hm) (cellChart_op_smul i hm)

private theorem cellMapInv_mk (i : Fin (n + 1)) {m : ℕ} (hm : 4 * (i : ℕ) = m)
    (y : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1) :
    cellMapInv i hm (mk n y) =
      (quaternionPiLpRealCoords 2 hm).unitBallHomeomorph
        (EuclideanSpace.take i.is_lt.le y.val <• ((‖y.val i‖⁻¹ : ℝ) • star (y.val i))) :=
  QuaternionicProjectiveSpace.lift_mk n _ (cellChart_op_smul i hm) y

/-- The point of `S⁴ⁿ⁺³` over a point `x` of the closed sup-norm ball of `Fin (4i) → ℝ`: the
radial homeomorphism onto the Euclidean disk of `ℍⁱ`, followed by `hemispherePoint`. -/
private def cellSpherePoint (i : Fin (n + 1)) {m : ℕ} (hm : 4 * (i : ℕ) = m)
    (x : closedBall (0 : Fin m → ℝ) 1) : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1 :=
  ⟨hemispherePoint n ((quaternionPiLpRealCoords 2 hm).unitBallHomeomorph.symm x),
    mem_sphere_zero_iff_norm.2 (norm_hemispherePoint i.is_le
      ((quaternionPiLpRealCoords 2 hm).norm_unitBallHomeomorph_symm_le_one_iff.2
        (mem_closedBall_zero_iff.1 x.property)))⟩

/-- On the open cell, `hemispherePoint` of the truncated rotated representative recovers the
rotated unit vector. -/
private theorem hemispherePoint_take_op_smul {i : Fin (n + 1)}
    {y : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1} (hyi : y.val i ≠ 0)
    (hy : ∀ j : Fin (n + 1), i < j → y.val j = 0) :
    hemispherePoint n
        (EuclideanSpace.take i.is_lt.le y.val <• ((‖y.val i‖⁻¹ : ℝ) • star (y.val i))) =
      y.val <• ((‖y.val i‖⁻¹ : ℝ) • star (y.val i)) := by
  have hnorm := norm_take_sq_add_sq hy
  rw [norm_eq_of_mem_sphere y, one_pow] at hnorm
  have hw : ‖EuclideanSpace.take i.is_lt.le y.val <• ((‖y.val i‖⁻¹ : ℝ) • star (y.val i))‖ =
      ‖EuclideanSpace.take i.is_lt.le y.val‖ := by
    rw [norm_smul, norm_op, Quaternion.norm_inv_norm_smul_star hyi, one_mul]
  refine PiLp.ext fun j => ?_
  rcases lt_trichotomy (j : ℕ) i with h | h | h
  · rw [hemispherePoint_apply_of_lt _ h]
    simp
  · have hji : j = i := Fin.ext h
    have hsq : 1 - ‖EuclideanSpace.take i.is_lt.le y.val‖ ^ 2 = ‖y.val i‖ ^ 2 := by linarith
    rw [hemispherePoint_apply_of_eq _ h, Quaternion.algebraMap_def, hw, hji, PiLp.smul_apply,
      op_smul_eq_mul, Quaternion.mul_inv_norm_smul_star, hsq, Real.sqrt_sq (norm_nonneg _)]
  · rw [hemispherePoint_apply_of_gt _ h, PiLp.smul_apply, hy j (Fin.lt_def.2 h), smul_zero]

/-- On the open cell, the inverse of the characteristic map lands in the open unit ball. -/
private theorem cellMapInv_mk_mem_ball (i : Fin (n + 1)) {m : ℕ} (hm : 4 * (i : ℕ) = m)
    {y : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1} (hyi : y.val i ≠ 0)
    (hy : ∀ j : Fin (n + 1), i < j → y.val j = 0) : cellMapInv i hm (mk n y) ∈ ball 0 1 := by
  have hnorm := norm_take_sq_add_sq hy
  rw [norm_eq_of_mem_sphere y] at hnorm
  simp only [cellMapInv_mk, mem_ball_zero_iff,
    ContinuousLinearEquiv.norm_unitBallHomeomorph_lt_one_iff, norm_smul, norm_op,
    Quaternion.norm_inv_norm_smul_star hyi, one_mul]
  nlinarith [norm_nonneg (EuclideanSpace.take i.is_lt.le y.val), norm_pos_iff.2 hyi]

/-- On the open cell, the unit vector over the inverse of the characteristic map is the
representative of `[y]` whose coordinate `i` is real and positive. -/
private theorem cellSpherePoint_cellMapInv_mk {i : Fin (n + 1)} {m : ℕ} {hm : 4 * (i : ℕ) = m}
    {y : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1} (hyi : y.val i ≠ 0)
    (hy : ∀ j : Fin (n + 1), i < j → y.val j = 0)
    (hx : cellMapInv i hm (mk n y) ∈ closedBall 0 1) :
    cellSpherePoint i hm ⟨_, hx⟩ =
      y <• (⟨(‖y.val i‖⁻¹ : ℝ) • star (y.val i),
        mem_sphere_zero_iff_norm.2 (Quaternion.norm_inv_norm_smul_star hyi)⟩ : sphere (0 : ℍ) 1) :=
  Subtype.ext <| by
    simp only [cellSpherePoint, cellMapInv_mk, Homeomorph.symm_apply_apply,
      Sphere.coe_op_sphere_smul, unop_op]
    exact hemispherePoint_take_op_smul hyi hy

open scoped Classical in
/-- The characteristic map of the `4i`-cell of `HPⁿ` (Hatcher, §3.2, p. 222), for `m = 4i`. On the
closed unit ball of `Fin m → ℝ` with the sup norm, it is the radial homeomorphism onto the
Euclidean disk of `ℍⁱ`, followed by `hemispherePoint` and the quotient map to `HPⁿ`
(`cellMap_apply`). It maps the open ball bijectively onto `openCell n i`. -/
def cellMap (i : Fin (n + 1)) {m : ℕ} (hm : 4 * (i : ℕ) = m) :
    PartialEquiv (Fin m → ℝ) (QuaternionicProjectiveSpace n) where
  toFun x := if hx : x ∈ closedBall 0 1 then mk n (cellSpherePoint i hm ⟨x, hx⟩)
    else Classical.arbitrary _
  invFun := cellMapInv i hm
  source := ball 0 1
  target := openCell n i
  map_source' x hx := by
    rw [dite_eq_left (ball_subset_closedBall hx), mk_mem_openCell_iff]
    refine ⟨?_, fun j hj => hemispherePoint_apply_of_gt _ hj⟩
    set v := (quaternionPiLpRealCoords 2 hm).unitBallHomeomorph.symm x
    have hv : ‖v‖ < 1 := by simpa [v] using hx
    rw [cellSpherePoint, hemispherePoint_apply_of_eq _ rfl]
    exact Quaternion.coe_injective.ne (Real.sqrt_pos.2 (by nlinarith [norm_nonneg v])).ne'
  map_target' p hp := by
    obtain ⟨y, rfl⟩ := mk_surjective n p
    obtain ⟨hyi, hy⟩ := mk_mem_openCell_iff.1 hp
    exact cellMapInv_mk_mem_ball i hm hyi hy
  left_inv' x hx := by
    set v := (quaternionPiLpRealCoords 2 hm).unitBallHomeomorph.symm x
    have hv : ‖v‖ < 1 := by simpa [v] using hx
    have hpos : 0 < √(1 - ‖v‖ ^ 2) := Real.sqrt_pos.2 (by nlinarith [norm_nonneg v])
    have hphase : (‖hemispherePoint n v i‖⁻¹ : ℝ) • star (hemispherePoint n v i) = 1 := by
      rw [hemispherePoint_apply_of_eq _ rfl]
      exact Quaternion.inv_norm_smul_star_coe hpos
    rw [dite_eq_left (ball_subset_closedBall hx), cellMapInv_mk, cellSpherePoint]
    simp only [hphase, op_one, one_smul, take_hemispherePoint, v,
      Homeomorph.apply_symm_apply]
  right_inv' p hp := by
    obtain ⟨y, rfl⟩ := mk_surjective n p
    obtain ⟨hyi, hy⟩ := mk_mem_openCell_iff.1 hp
    have hx := ball_subset_closedBall (cellMapInv_mk_mem_ball i hm hyi hy)
    rw [dite_eq_left hx, cellSpherePoint_cellMapInv_mk hyi hy hx, mk_op_smul]

/-- The source of the characteristic map of the `4i`-cell is the open unit ball. -/
@[simp]
theorem cellMap_source (i : Fin (n + 1)) {m : ℕ} (hm : 4 * (i : ℕ) = m) :
    (cellMap i hm).source = ball 0 1 :=
  (rfl)

/-- The target of the characteristic map of the `4i`-cell is the open `4i`-cell. -/
@[simp]
theorem cellMap_target (i : Fin (n + 1)) {m : ℕ} (hm : 4 * (i : ℕ) = m) :
    (cellMap i hm).target = openCell n i :=
  (rfl)

/-- On the closed unit ball, the characteristic map of the `4i`-cell is the radial homeomorphism
onto the Euclidean disk of `ℍⁱ` followed by `hemispherePoint` and the quotient map. -/
theorem cellMap_apply (i : Fin (n + 1)) {m : ℕ} (hm : 4 * (i : ℕ) = m) {x : Fin m → ℝ}
    (hx : x ∈ closedBall 0 1) :
    cellMap i hm x = mk n ⟨hemispherePoint n
      ((quaternionPiLpRealCoords 2 hm).unitBallHomeomorph.symm x),
      mem_sphere_zero_iff_norm.2 (norm_hemispherePoint i.is_le
        ((quaternionPiLpRealCoords 2 hm).norm_unitBallHomeomorph_symm_le_one_iff.2
          (mem_closedBall_zero_iff.1 hx)))⟩ :=
  dite_eq_left hx

/-- The inverse of the characteristic map of the `4i`-cell sends the class of a unit vector `y`
to its first `i` coordinates, multiplied on the right by the quaternion `‖yᵢ‖⁻¹ yᵢ*` and read in
the sup-norm ball through the radial homeomorphism of the real coordinates. On the open cell,
where `yᵢ ≠ 0`, this is the truncation of the representative of `[y]` whose coordinate `i` is real
and positive. -/
theorem cellMap_symm_mk (i : Fin (n + 1)) {m : ℕ} (hm : 4 * (i : ℕ) = m)
    (y : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1) :
    (cellMap i hm).symm (mk n y) = (quaternionPiLpRealCoords 2 hm).unitBallHomeomorph
      (WithLp.toLp 2 fun j => y.val (Fin.castLE i.is_lt.le j) *
        ((‖y.val i‖⁻¹ : ℝ) • star (y.val i))) := by
  refine (cellMapInv_mk i hm y).trans (congrArg _ (PiLp.ext fun j => ?_))
  simp

/-- The characteristic map of the `4i`-cell maps the open unit ball onto the open `4i`-cell. -/
theorem image_cellMap_ball (i : Fin (n + 1)) {m : ℕ} (hm : 4 * (i : ℕ) = m) :
    cellMap i hm '' ball 0 1 = openCell n i :=
  (cellMap i hm).image_source_eq_target

/-- The characteristic map of the `4i`-cell is continuous on the closed unit ball. -/
theorem continuousOn_cellMap (i : Fin (n + 1)) {m : ℕ} (hm : 4 * (i : ℕ) = m) :
    ContinuousOn (cellMap i hm) (closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hc : Continuous (cellSpherePoint i hm) := (continuous_hemispherePoint.comp
    ((Homeomorph.continuous _).comp continuous_subtypeVal)).subtype_mk _
  exact ((continuous_mk n).comp hc).congr fun x => (cellMap_apply i hm x.property).symm

/-- The inverse of the characteristic map of the `4i`-cell is continuous on the open cell. -/
theorem continuousOn_cellMap_symm (i : Fin (n + 1)) {m : ℕ} (hm : 4 * (i : ℕ) = m) :
    ContinuousOn (cellMap i hm).symm (cellMap i hm).target := by
  intro p hp
  obtain ⟨y, rfl⟩ := mk_surjective n p
  have hyi := (mk_mem_openCell_iff.1 hp).1
  have hc : Continuous fun y : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1 => y.val i :=
    (PiLp.continuous_apply _ _ _).comp continuous_subtypeVal
  refine (continuousAt_lift n (cellChart_op_smul i hm) ?_).continuousWithinAt
  exact (Homeomorph.continuous _).continuousAt.comp
    ((continuous_op.continuousAt.comp ((Quaternion.continuousAt_inv_norm_smul_star hyi).comp
        (f := fun y : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1 => y.val i)
        hc.continuousAt)).smul
      ((EuclideanSpace.continuous_take i.is_lt.le).comp continuous_subtypeVal).continuousAt)

/-- The characteristic map of the `4i`-cell sends the boundary sphere of the sup-norm ball into
the open cells `4i'` with `i' < i`. -/
theorem exists_lt_cellMap_mem_openCell (i : Fin (n + 1)) {m : ℕ} (hm : 4 * (i : ℕ) = m)
    {x : Fin m → ℝ} (hx : x ∈ sphere 0 1) :
    ∃ i' : Fin (n + 1), i' < i ∧ cellMap i hm x ∈ openCell n i' := by
  have hv : ‖(quaternionPiLpRealCoords 2 hm).unitBallHomeomorph.symm x‖ = 1 := by
    simpa using hx
  rw [cellMap_apply i hm (sphere_subset_closedBall hx)]
  refine exists_lt_mk_mem_openCell _ fun j hj => ?_
  rcases hj.eq_or_lt with h | h
  · rw [hemispherePoint_apply_of_eq _ h.symm, hv]
    simp
  · exact hemispherePoint_apply_of_gt _ h

variable (n) in
/-- The cells of dimension `m` of the CW structure on `HPⁿ`: the indices `i ≤ n` with
`4i = m`. -/
private abbrev Cell (m : ℕ) : Type := {i : Fin (n + 1) // 4 * (i : ℕ) = m}

private theorem pairwiseDisjoint_cellMap :
    (univ : Set (Σ m, Cell n m)).PairwiseDisjoint
      (fun c ↦ cellMap c.2.val c.2.property '' ball 0 1) := by
  rintro ⟨m, i, hi⟩ - ⟨m', i', hi'⟩ - hne
  simp only [Function.onFun, image_cellMap_ball]
  refine disjoint_openCell fun h => hne ?_
  subst h hi hi'
  rfl

private theorem mapsTo_cellMap (m : ℕ) (c : Cell n m) :
    MapsTo (cellMap c.val c.property) (sphere 0 1)
      (⋃ (k < m) (c' : Cell n k), cellMap c'.val c'.property '' closedBall 0 1) := by
  intro x hx
  obtain ⟨i', hi', hx'⟩ := exists_lt_cellMap_mem_openCell _ c.property hx
  rw [← image_cellMap_ball i' rfl] at hx'
  have : 4 * (i' : ℕ) < m := by have := Fin.lt_def.1 hi'; have := c.property; omega
  exact mem_iUnion₂.2 ⟨_, this, mem_iUnion.2 ⟨⟨i', rfl⟩, image_mono ball_subset_closedBall hx'⟩⟩

variable (n) in
/-- The CW structure on `HPⁿ` with one cell in each dimension `0, 4, …, 4n` (Hatcher, §3.2,
p. 222): the characteristic map of the `4i`-cell is `cellMap i`, which identifies the open
`4i`-cell with `HPⁱ ∖ HPⁱ⁻¹` and attaches it along the quotient map `S⁴ⁱ⁻¹ → HPⁱ⁻¹`. -/
@[instance_reducible]
def cwComplex : CWComplex (univ : Set (QuaternionicProjectiveSpace n)) :=
  CWComplex.mkFinite _ (Cell n) (fun _ c => cellMap c.val c.property)
    (Filter.eventually_atTop.2 ⟨4 * n + 1, fun _ hm =>
      ⟨fun c => absurd c.property (by have := c.val.is_lt; omega)⟩⟩)
    (fun _ => inferInstance) (fun _ _ => rfl) (fun _ c => continuousOn_cellMap c.val c.property)
    (fun _ c => continuousOn_cellMap_symm c.val c.property) pairwiseDisjoint_cellMap mapsTo_cellMap
        <| by
      refine eq_univ_of_forall fun p => ?_
      obtain ⟨y, rfl⟩ := mk_surjective n p
      obtain ⟨i, -, hi⟩ :=
        exists_lt_mk_mem_openCell y (k := n + 1) fun j hj => absurd j.is_lt hj.not_gt
      rw [← image_cellMap_ball i rfl] at hi
      exact mem_iUnion₂.2 ⟨_, ⟨i, rfl⟩, image_mono ball_subset_closedBall hi⟩

/-- The characteristic map of the `4i`-cell of `cwComplex n` is `cellMap i`. -/
theorem map_cwComplex (i : Fin (n + 1))
    (c : letI := cwComplex n; cell (univ : Set (QuaternionicProjectiveSpace n)) (4 * i)) :
    letI := cwComplex n
    map (C := univ) (4 * i) c = cellMap i rfl := by
  -- Unfolding the definition of `CWComplex.mkFinite`, the cells of `cwComplex n` in dimension
  -- `4 * i` are the indices `i'` with `4 * i' = 4 * i`, so `i' = i`.
  change Cell n (4 * i) at c
  obtain ⟨i', hi'⟩ := c
  obtain rfl : i' = i := Fin.ext (by omega)
  rfl

/-- The CW structure on `HPⁿ` is finite. -/
theorem finite_cwComplex :
    letI := cwComplex n
    RelCWComplex.Finite (univ : Set (QuaternionicProjectiveSpace n)) :=
  CWComplex.finite_mkFinite _ _ _ _ _ _ _ _ _ _ _

/-- The CW structure on `HPⁿ` has one cell in each dimension `m ≤ 4n` divisible by `4` and none
in other dimensions. -/
theorem nat_card_cell_cwComplex (m : ℕ) :
    letI := cwComplex n
    Nat.card (cell (univ : Set (QuaternionicProjectiveSpace n)) m) =
      if 4 ∣ m ∧ m ≤ 4 * n then 1 else 0 := by
  -- Unfolding the definition of `CWComplex.mkFinite`, the cells of `cwComplex n` in dimension `m`
  -- are `Cell n m`.
  change Nat.card (Cell n m) = _
  split_ifs with h
  · obtain ⟨⟨k, rfl⟩, hk⟩ := h
    exact Nat.card_eq_one_iff_exists.2 ⟨⟨⟨k, by omega⟩, rfl⟩,
      fun c => Subtype.ext (Fin.ext (by have := c.property; simp; omega))⟩
  · have : IsEmpty (Cell n m) := ⟨fun c => h ⟨⟨c.val, c.property.symm⟩, by
      have := c.val.is_lt; have := c.property; omega⟩⟩
    exact Nat.card_of_isEmpty

/-- **Every cell of `HPⁿ` is an open cell `openCell n i`**, in dimension `4i`. -/
theorem exists_openCell_cwComplex_eq {m : ℕ}
    (j : letI := cwComplex n; cell (univ : Set (QuaternionicProjectiveSpace n)) m) :
    ∃ i : Fin (n + 1), 4 * (i : ℕ) = m ∧
      (letI := cwComplex n; RelCWComplex.openCell (C := univ) m j) = openCell n i := by
  let := cwComplex n
  have hm : Nat.card (cell (univ : Set (QuaternionicProjectiveSpace n)) m) ≠ 0 :=
    Nat.card_ne_zero.2 ⟨⟨j⟩, finite_cwComplex.finite_cell m⟩
  rw [nat_card_cell_cwComplex, ne_eq, ite_eq_right_iff, not_forall] at hm
  obtain ⟨⟨⟨i, rfl⟩, hle⟩, -⟩ := hm
  refine ⟨⟨i, by omega⟩, rfl, ?_⟩
  rw [RelCWComplex.openCell, map_cwComplex ⟨i, by omega⟩ j, image_cellMap_ball]

/-- **Every open cell `openCell n i` is a cell of `HPⁿ`**, in dimension `4i`. -/
theorem exists_openCell_cwComplex_eq_openCell (i : Fin (n + 1)) :
    letI := cwComplex n
    ∃ j : cell (univ : Set (QuaternionicProjectiveSpace n)) (4 * i),
      RelCWComplex.openCell (C := univ) (4 * i) j = openCell n i := by
  let := cwComplex n
  have hm : Nat.card (cell (univ : Set (QuaternionicProjectiveSpace n)) (4 * i)) ≠ 0 := by
    rw [nat_card_cell_cwComplex]
    split_ifs with h
    · exact one_ne_zero
    · exact absurd ⟨dvd_mul_right 4 _, by omega⟩ h
  obtain ⟨j⟩ := (Nat.card_ne_zero.1 hm).1
  exact ⟨j, by rw [RelCWComplex.openCell, map_cwComplex i j, image_cellMap_ball]⟩

/-- The `4n`-skeleton (`skeletonLT` at `4n + 1`) of `HPⁿ` is all of `HPⁿ`: there are no cells of
dimension above `4n`. -/
theorem skeletonLT_cwComplex_eq_univ :
    letI := cwComplex n
    (skeletonLT (univ : Set (QuaternionicProjectiveSpace n)) ((4 * n + 1 : ℕ) : ℕ∞) :
      Set (QuaternionicProjectiveSpace n)) = univ :=
  letI := cwComplex n
  skeletonLT_eq_complex_of_isEmpty_cell _ (4 * n + 1) fun m hm ↦
    have := (finite_cwComplex (n := n)).finite_cell m
    Finite.card_eq_zero_iff.1 <| by
      rw [nat_card_cell_cwComplex, ite_eq_right_iff]
      exact fun h ↦ absurd h.2 (by omega)

/-- **The skeleta of `HPⁿ`.** The class of a unit vector `y` lies in `skeletonLT k`, the union of
the cells of dimension below `k`, exactly when the coordinates `yⱼ` with `k ≤ 4j` vanish. So the
`4m`-skeleton is `HPᵐ ⊆ HPⁿ`, the classes of the unit vectors whose coordinates beyond `m`
vanish. -/
theorem mk_mem_skeletonLT_cwComplex_iff (k : ℕ)
    (y : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1) :
    letI := cwComplex n
    mk n y ∈ (skeletonLT (univ : Set (QuaternionicProjectiveSpace n)) (k : ℕ∞) :
      Set (QuaternionicProjectiveSpace n)) ↔
      ∀ j : Fin (n + 1), k ≤ 4 * (j : ℕ) → (y : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) j = 0 := by
  let := cwComplex n
  rw [← CWComplex.iUnion_openCell_eq_skeletonLT]
  simp only [mem_iUnion]
  constructor
  · rintro ⟨m, hm, c, hc⟩ j hj
    obtain ⟨i, rfl, hci⟩ := exists_openCell_cwComplex_eq c
    rw [hci, mk_mem_openCell_iff] at hc
    exact hc.2 j (Fin.lt_def.2 (by norm_cast at hm; omega))
  · intro hy
    obtain ⟨i, hi, hyi⟩ := exists_lt_mk_mem_openCell y (k := (k + 3) / 4) fun j hj ↦ hy j (by omega)
    obtain ⟨c, hc⟩ := exists_openCell_cwComplex_eq_openCell i
    exact ⟨4 * i, by norm_cast; omega, c, hc ▸ hyi⟩

/-- **The base point `[e₀]` of `HPⁿ` is the `0`-cell** of `cwComplex n`, so `HPⁿ` is a CW complex
based at a `0`-cell. -/
theorem basePoint_mem_skeletonLT_one_cwComplex :
    letI := cwComplex n
    basePoint n ∈ (skeletonLT (univ : Set (QuaternionicProjectiveSpace n)) 1 :
      Set (QuaternionicProjectiveSpace n)) := by
  let := cwComplex n
  rw [basePoint_def, ← Nat.cast_one, mk_mem_skeletonLT_cwComplex_iff]
  intro j hj
  have : j ≠ 0 := by
    rintro rfl
    simp at hj
  simp [this]

/-- Quaternionic projective space has finite CW type. -/
instance finiteCWType : FiniteCWType (QuaternionicProjectiveSpace n) :=
  letI := cwComplex n
  have := finite_cwComplex (n := n)
  (Homeomorph.Set.univ _).symm.finiteCWType

end QuaternionicProjectiveSpace

end TauCeti
