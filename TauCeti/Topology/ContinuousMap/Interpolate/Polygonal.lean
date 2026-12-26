/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.LinearSplineCollocation
public import TauCeti.Topology.ContinuousMap.Interpolate
import TauCeti.Algebra.Order.Floor.UniformMesh
import TauCeti.LinearAlgebra.ExtendByZero
import TauCeti.Order.Interval.Set.Subdivision

/-!
# Polygonal paths

The interpolation `L_n x` of a continuous path `x` on `[0, 1]` is the path that agrees with `x` at
the grid points `k / n`, `k ≤ n`, and is affine between them. For a path starting at zero it is
determined by the values `q_n x = (x (1 / n), …, x (n / n))`. For `n ≠ 0` this identifies the space
`P_n` of the paths that start at zero and are affine between grid points, with the uniform norm,
and the space `ℝⁿ` with the supremum norm. In this way a functional of the path `L_n x` is a
function of finitely many coordinates.

## Main definitions

* `TauCeti.gridInterpolation`: the operator `L_n`, which is `TauCeti.pwLinearInterpolation` on the
  equal grid.
* `TauCeti.gridValues`: the coordinates `q_n`, as a continuous linear map.
* `TauCeti.polygonalPath`: the path in `P_n` with given coordinates, as a linear isometry.
* `TauCeti.polygonalSubmodule`: the space `P_n`.
* `TauCeti.polygonalEquiv`: the linear isometric equivalence of `ℝⁿ` and `P_n`, for `n ≠ 0`.

## Main results

* `TauCeti.gridInterpolation_apply`: the interpolation in terms of `TauCeti.interpolate`.
* `TauCeti.gridInterpolation_gridInterpolation_of_dvd`: if `m` divides `n ≠ 0`, then interpolating
  on the grid of `n` does not change the interpolation on the coarser grid of `m`.
* `TauCeti.iInter_preimage_gridInterpolation_two_pow_closedBall`: a path has norm at most `M` if and
  only if all its dyadic interpolations do.
* `TauCeti.gridValues_polygonalPath` and `TauCeti.polygonalPath_gridValues`: the coordinates of the
  path with coordinates `v` are `v`, and the path with the coordinates of `x` is `L_n x` if `x`
  starts at zero.
* `TauCeti.exists_continuous_comp_gridValues_eq`: a continuous functional of the interpolation of a
  path starting at zero is a continuous function of its coordinates.
* `TauCeti.mem_polygonalSubmodule_iff_gridInterpolation_eq`: for `n ≠ 0`, the paths in `P_n` are
  those that start at zero and are equal to their interpolation.

## References

* P. Mörters, Y. Peres, *Brownian Motion*, Cambridge University Press, 2010, Theorem 1.38 (the
  Cameron–Martin theorem, for which paths are approximated through finite grids).
-/

public section

noncomputable section

open Filter Function.ExtendByZero Metric Set unitInterval
open scoped Topology

namespace TauCeti

variable {m n : ℕ}

/-! ### The interpolation operator -/

/-- The operator `L_n` that maps a path `x` to the path that agrees with `x` at the grid points
`k / n`, `k ≤ n`, and is affine between them: `TauCeti.pwLinearInterpolation` on the equal grid. For
`n = 0` it is the constant path `x 0`. -/
def gridInterpolation (n : ℕ) : C(I, ℝ) →L[ℝ] C(I, ℝ) :=
  pwLinearInterpolation ℝ zero_le_one fun k : Fin (n + 1) ↦ (k : ℝ) / n

/-- The operator `L_n` is piecewise linear interpolation on the equal grid. -/
theorem gridInterpolation_def (n : ℕ) : gridInterpolation n =
    pwLinearInterpolation ℝ zero_le_one fun k : Fin (n + 1) ↦ (k : ℝ) / n := (rfl)

/-- The interpolation of a path is the linear interpolation of its values at the grid points. -/
theorem gridInterpolation_apply (n : ℕ) (x : C(I, ℝ)) :
    gridInterpolation n x = interpolate n fun k ↦ x (projIcc 0 1 zero_le_one ((k : ℝ) / n)) := by
  ext s
  -- The lemmas on meshes need a strictly increasing grid from `0` to `1`, that is `n ≠ 0`.
  rcases eq_or_ne n 0 with rfl | hn
  · simp [gridInterpolation_def, pwLinearInterpolation_apply]
  have hn0 : (0 : ℝ) < n := by positivity
  have ht : StrictMono fun k : Fin (n + 1) ↦ (k : ℝ) / n := fun i j h ↦
    div_lt_div_of_pos_right (Nat.cast_lt.2 h) hn0
  obtain ⟨i, h₁, h₂⟩ := exists_mem_Icc_castSucc_succ_of_map_zero_of_map_last
    (s := fun k : Fin (n + 1) ↦ (k : ℝ) / n) zero_ne_one (by simp) (by simp [hn]) s.property
  rw [gridInterpolation_def,
    (isPiecewiseLinearInterpolation_pwLinearInterpolation zero_le_one ht).apply x i s h₁ h₂]
  simp only [Fin.val_castSucc, Fin.val_succ, IccExtend_apply] at h₁ h₂ ⊢
  rw [div_le_iff₀' hn0] at h₁
  rw [le_div_iff₀' hn0, Nat.cast_succ] at h₂
  rw [interpolate_apply_of_mem_Icc _ ⟨h₁, h₂⟩]
  have hw : ((i + 1 : ℕ) : ℝ) / n - (i : ℝ) / n = 1 / n := by push_cast; ring
  simp only [hw, RCLike.ofReal_real_eq_id, id, projIcc]
  field_simp
  push_cast
  ring

/-- The interpolation of a path agrees with the path at the grid points `s = k / n`, for `n ≠ 0`. -/
theorem gridInterpolation_apply_of_mul_eq {k : ℕ} (hn : n ≠ 0) (x : C(I, ℝ)) {s : I}
    (hs : (n : ℝ) * s = k) : gridInterpolation n x s = x s := by
  rw [gridInterpolation_apply, interpolate_apply_of_mul_eq _ hs, ← hs,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hn), projIcc_val]

/-- The interpolation of a path starts where the path starts, also for `n = 0`. -/
@[simp]
theorem gridInterpolation_apply_zero (n : ℕ) (x : C(I, ℝ)) : gridInterpolation n x 0 = x 0 := by
  rw [gridInterpolation_apply, interpolate_apply_zero]
  simp

/-- Interpolation does not increase the uniform norm. -/
theorem norm_gridInterpolation_apply_le (n : ℕ) (x : C(I, ℝ)) : ‖gridInterpolation n x‖ ≤ ‖x‖ := by
  rw [gridInterpolation_apply]
  exact norm_interpolate_le fun _ _ ↦ x.norm_coe_le_norm _

/-- **Interpolation on nested grids.** If `m` divides `n ≠ 0`, then interpolating on the grid of `n`
and then on the coarser grid of `m` is interpolating on the grid of `m`. -/
theorem gridInterpolation_gridInterpolation_of_dvd (h : m ∣ n) (hn : n ≠ 0) (x : C(I, ℝ)) :
    gridInterpolation m (gridInterpolation n x) = gridInterpolation m x := by
  obtain ⟨d, rfl⟩ := h
  rw [gridInterpolation_apply m, gridInterpolation_apply m]
  refine interpolate_congr fun k hk ↦ gridInterpolation_apply_of_mul_eq (k := d * k) hn x ?_
  rw [Nat.cast_mul, Nat.cast_mul, mul_comm (m : ℝ), mul_assoc, natCast_mul_projIcc_div hk]

/-- If `m` divides `n ≠ 0`, the norm of the interpolation on the grid of `m` is at most the norm of
the interpolation on the finer grid of `n`. -/
theorem norm_gridInterpolation_apply_le_of_dvd (h : m ∣ n) (hn : n ≠ 0) (x : C(I, ℝ)) :
    ‖gridInterpolation m x‖ ≤ ‖gridInterpolation n x‖ := by
  rw [← gridInterpolation_gridInterpolation_of_dvd h hn]
  exact norm_gridInterpolation_apply_le m _

/-- The interpolations of a path converge to it uniformly. -/
theorem tendsto_gridInterpolation (x : C(I, ℝ)) :
    Tendsto (fun n ↦ gridInterpolation n x) atTop (𝓝 x) := by
  simpa only [gridInterpolation_apply] using tendsto_interpolate x

/-- The sets of paths whose dyadic interpolation of level `n` has norm at most `M` decrease in
`n`. -/
theorem antitone_preimage_gridInterpolation_two_pow_closedBall (M : ℝ) :
    Antitone fun n ↦ gridInterpolation (2 ^ n) ⁻¹' closedBall 0 M := fun _ _ h x hx ↦
  mem_closedBall_zero_iff.2 <| (norm_gridInterpolation_apply_le_of_dvd (pow_dvd_pow 2 h)
    (pow_ne_zero _ two_ne_zero) x).trans (mem_closedBall_zero_iff.1 hx)

/-- A path has norm at most `M` if and only if all its dyadic interpolations do. -/
theorem iInter_preimage_gridInterpolation_two_pow_closedBall (M : ℝ) :
    ⋂ n, gridInterpolation (2 ^ n) ⁻¹' closedBall 0 M = closedBall 0 M := by
  refine Subset.antisymm (fun x hx ↦ ?_) fun x hx ↦ mem_iInter.2 fun n ↦ ?_
  · exact isClosed_closedBall.mem_of_tendsto ((tendsto_gridInterpolation x).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)) (Eventually.of_forall (mem_iInter.1 hx))
  · exact mem_closedBall_zero_iff.2
      ((norm_gridInterpolation_apply_le _ x).trans (mem_closedBall_zero_iff.1 hx))

/-! ### Grid values and polygonal paths -/

/-- The values `x (1 / n), …, x (n / n)` of a path. -/
def gridValues (n : ℕ) : C(I, ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun k ↦
    ContinuousMap.evalCLM ℝ (projIcc 0 1 zero_le_one (((k : ℕ) + 1 : ℕ) / n : ℝ))

/-- The `k`-th coordinate, counted from zero, is the value at `(k + 1) / n`. -/
theorem gridValues_apply (x : C(I, ℝ)) (k : Fin n) :
    gridValues n x k = x (projIcc 0 1 zero_le_one (((k : ℕ) + 1 : ℕ) / n : ℝ)) := (rfl)

/-- The sequence `0, v 0, …, v (n - 1), 0, 0, …`, as a linear map: the extension of `v` by
zero along `k ↦ k + 1`. -/
private def basedSeq : (Fin n → ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
  linearMap ℝ ℝ fun k : Fin n ↦ (k : ℕ) + 1

/-- The term `k + 1` of the sequence is `v k`. -/
private theorem basedSeq_apply_succ (v : Fin n → ℝ) (k : Fin n) : basedSeq v (k + 1) = v k :=
  linearMap_apply_of_injective ℝ ((add_left_injective 1).comp Fin.val_injective) v k

/-- The sequence starts at zero. -/
private theorem basedSeq_apply_zero (v : Fin n → ℝ) : basedSeq v 0 = 0 :=
  linearMap_apply_of_notMem_range ℝ v (by simp)

/-- The terms of the sequence are bounded by the supremum norm of `v`. -/
private theorem abs_basedSeq_le (v : Fin n → ℝ) (j : ℕ) : |basedSeq v j| ≤ ‖v‖ := by
  by_cases h : j ∈ range fun k : Fin n ↦ (k : ℕ) + 1
  · obtain ⟨k, rfl⟩ := h
    rw [basedSeq_apply_succ]
    exact norm_le_pi_norm v k
  · rw [basedSeq, linearMap_apply_of_notMem_range ℝ v h, abs_zero]
    exact norm_nonneg v

/-- The interpolation of the sequence takes the value `v k` at `(k + 1) / n`. -/
private theorem interpolate_basedSeq_apply (v : Fin n → ℝ) (k : Fin n) :
    interpolate n (basedSeq v) (projIcc 0 1 zero_le_one (((k : ℕ) + 1 : ℕ) / n : ℝ)) = v k :=
  (interpolate_apply_of_mul_eq _ (natCast_mul_projIcc_div k.isLt)).trans (basedSeq_apply_succ v k)

/-- The path that starts at zero, takes the values `v 0, …, v (n - 1)` at `1 / n, …, n / n` and is
affine between grid points. Its uniform norm is the supremum norm of `v`. For `n = 0` it is the zero
path. -/
def polygonalPath (n : ℕ) : (Fin n → ℝ) →ₗᵢ[ℝ] C(I, ℝ) where
  toFun v := interpolate n (basedSeq v)
  map_add' v w := by
    ext s
    simp only [interpolate_apply, add_apply, map_add, Pi.add_apply, add_mul,
      Finset.sum_add_distrib]
  map_smul' c v := by
    ext s
    simp only [interpolate_apply, smul_apply, map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
      Finset.mul_sum, RingHom.id_apply]
  norm_map' v := by
    refine le_antisymm (norm_interpolate_le fun k _ ↦ abs_basedSeq_le v k) ?_
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k ↦ ?_
    rw [← interpolate_basedSeq_apply v k]
    exact ContinuousMap.norm_coe_le_norm _ _

/-- The path with coordinates `v` is the interpolation of the sequence `0, v 0, …, v (n - 1)`. -/
private theorem polygonalPath_eq_interpolate (v : Fin n → ℝ) :
    polygonalPath n v = interpolate n (basedSeq v) := rfl

/-- The path with given coordinates starts at zero. -/
@[simp]
theorem polygonalPath_apply_zero (v : Fin n → ℝ) : polygonalPath n v 0 = 0 := by
  rw [polygonalPath_eq_interpolate, interpolate_apply_zero, basedSeq_apply_zero]

/-- The path with coordinates `v` has the coordinates `v`. -/
@[simp]
theorem gridValues_polygonalPath (v : Fin n → ℝ) : gridValues n (polygonalPath n v) = v := by
  ext k
  rw [gridValues_apply, polygonalPath_eq_interpolate, interpolate_basedSeq_apply]

/-- For a path `x` that starts at zero, the path with the coordinates of `x` is the interpolation of
`x`. -/
theorem polygonalPath_gridValues {x : C(I, ℝ)} (hx : x 0 = 0) :
    polygonalPath n (gridValues n x) = gridInterpolation n x := by
  rw [polygonalPath_eq_interpolate, gridInterpolation_apply]
  refine interpolate_congr fun k hk ↦ ?_
  rcases k with _ | k
  · simp [basedSeq_apply_zero, hx]
  · exact (basedSeq_apply_succ _ ⟨k, hk⟩).trans (gridValues_apply x ⟨k, hk⟩)

/-- Interpolation does not change the path with given coordinates. -/
@[simp]
theorem gridInterpolation_polygonalPath (v : Fin n → ℝ) :
    gridInterpolation n (polygonalPath n v) = polygonalPath n v := by
  rw [← polygonalPath_gridValues (polygonalPath_apply_zero v), gridValues_polygonalPath]

/-- Interpolation does not change the coordinates of a path. -/
@[simp]
theorem gridValues_gridInterpolation (x : C(I, ℝ)) :
    gridValues n (gridInterpolation n x) = gridValues n x := by
  ext k
  rw [gridValues_apply, gridValues_apply]
  exact gridInterpolation_apply_of_mul_eq (Nat.ne_zero_of_lt k.isLt) x
    (natCast_mul_projIcc_div k.isLt)

/-- For a path that starts at zero, the supremum norm of its coordinates is the uniform norm of its
interpolation. -/
theorem norm_gridValues {x : C(I, ℝ)} (hx : x 0 = 0) :
    ‖gridValues n x‖ = ‖gridInterpolation n x‖ := by
  rw [← polygonalPath_gridValues hx, LinearIsometry.norm_map]

/-- **Functionals of the interpolated path.** If `F` is continuous on the paths that start at zero,
then `F (L_n x)` is, for these paths, a continuous function of the coordinates of `x`. -/
theorem exists_continuous_comp_gridValues_eq {Y : Type*} [TopologicalSpace Y] (n : ℕ)
    {F : C(I, ℝ) → Y} (hF : ContinuousOn F {x | x 0 = 0}) :
    ∃ H : (Fin n → ℝ) → Y, Continuous H ∧
      ∀ x : C(I, ℝ), x 0 = 0 → F (gridInterpolation n x) = H (gridValues n x) :=
  ⟨fun v ↦ F (polygonalPath n v),
    hF.comp_continuous (polygonalPath n).continuous polygonalPath_apply_zero,
    fun _ hx ↦ congrArg F (polygonalPath_gridValues hx).symm⟩

/-! ### The space of polygonal paths -/

/-- The space `P_n` of the paths that start at zero and are affine on each interval
`[k / n, (k + 1) / n]`, `k < n`. The space `P_0` consists of all paths that start at zero. -/
def polygonalSubmodule (n : ℕ) : Submodule ℝ C(I, ℝ) where
  carrier := {x | x 0 = 0 ∧ ∀ k < n, ∃ a b : ℝ, ∀ s : I, (n : ℝ) * s ∈ Icc (k : ℝ) (k + 1) →
    x s = a * s + b}
  zero_mem' := ⟨rfl, fun _ _ ↦ ⟨0, 0, by simp⟩⟩
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨by simp [hx, hy], fun k hk ↦ ?_⟩
    obtain ⟨a, b, h⟩ := hx' k hk
    obtain ⟨c, d, h'⟩ := hy' k hk
    exact ⟨a + c, b + d, fun s hs ↦ by rw [add_apply, h s hs, h' s hs]; ring⟩
  smul_mem' := by
    rintro c x ⟨hx, hx'⟩
    refine ⟨by simp [hx], fun k hk ↦ ?_⟩
    obtain ⟨a, b, h⟩ := hx' k hk
    exact ⟨c * a, c * b, fun s hs ↦ by rw [smul_apply, h s hs, smul_eq_mul]; ring⟩

/-- The paths in `P_n` are those that start at zero and are affine on each interval
`[k / n, (k + 1) / n]`, `k < n`. -/
theorem mem_polygonalSubmodule_iff {x : C(I, ℝ)} :
    x ∈ polygonalSubmodule n ↔ x 0 = 0 ∧ ∀ k < n, ∃ a b : ℝ, ∀ s : I,
      (n : ℝ) * s ∈ Icc (k : ℝ) (k + 1) → x s = a * s + b := Iff.rfl

/-- The path with given coordinates lies in `P_n`. -/
theorem polygonalPath_mem_polygonalSubmodule (v : Fin n → ℝ) :
    polygonalPath n v ∈ polygonalSubmodule n := by
  refine mem_polygonalSubmodule_iff.2 ⟨polygonalPath_apply_zero v, fun k _ ↦
    ⟨n * (basedSeq v (k + 1) - basedSeq v k),
      basedSeq v k - k * (basedSeq v (k + 1) - basedSeq v k), fun s hs ↦ ?_⟩⟩
  rw [polygonalPath_eq_interpolate, interpolate_apply_of_mem_Icc _ hs]
  ring

/-- The interpolation of a path that starts at zero lies in `P_n`. -/
theorem gridInterpolation_mem_polygonalSubmodule {x : C(I, ℝ)} (hx : x 0 = 0) :
    gridInterpolation n x ∈ polygonalSubmodule n := by
  rw [← polygonalPath_gridValues hx]
  exact polygonalPath_mem_polygonalSubmodule _

/-- For `n ≠ 0`, interpolation does not change the paths in `P_n`. -/
theorem gridInterpolation_eq_self_of_mem_polygonalSubmodule (hn : n ≠ 0) {x : C(I, ℝ)}
    (hx : x ∈ polygonalSubmodule n) : gridInterpolation n x = x := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [gridInterpolation_apply]
  ext s
  -- `s` lies in a cell `[k / n, (k + 1) / n]` with `k < n`.
  obtain ⟨k, hk, hs⟩ : ∃ k < n, (n : ℝ) * s ∈ Icc (k : ℝ) (k + 1) := by
    simpa using exists_lt_mem_Icc_add_natCast_mul (a := 0) (h := 1) hn (t := n * s)
      ⟨by simpa using mul_nonneg n.cast_nonneg s.property.1,
        by simpa using mul_le_of_le_one_right n.cast_nonneg s.property.2⟩
  obtain ⟨a, b, hab⟩ := (mem_polygonalSubmodule_iff.1 hx).2 k hk
  have hk0 := natCast_mul_projIcc_div hk.le
  have hk1 := natCast_mul_projIcc_div (Nat.succ_le_of_lt hk)
  rw [interpolate_apply_of_mem_Icc _ hs, hab s hs, hab _ (by rw [hk0]; simp),
    hab _ (by rw [hk1]; simp)]
  generalize (projIcc (0 : ℝ) 1 zero_le_one ((k : ℝ) / n) : ℝ) = u at hk0 ⊢
  generalize (projIcc (0 : ℝ) 1 zero_le_one (((k + 1 : ℕ) : ℝ) / n) : ℝ) = w at hk1 ⊢
  push_cast at hk1
  obtain rfl : u = k / n := by rw [← hk0, mul_div_cancel_left₀ _ hn0]
  obtain rfl : w = (k + 1) / n := by rw [← hk1, mul_div_cancel_left₀ _ hn0]
  field_simp
  ring

/-- For `n ≠ 0`, the paths in `P_n` are those that start at zero and are equal to their
interpolation. -/
theorem mem_polygonalSubmodule_iff_gridInterpolation_eq (hn : n ≠ 0) {x : C(I, ℝ)} :
    x ∈ polygonalSubmodule n ↔ x 0 = 0 ∧ gridInterpolation n x = x :=
  ⟨fun hx ↦ ⟨(mem_polygonalSubmodule_iff.1 hx).1,
    gridInterpolation_eq_self_of_mem_polygonalSubmodule hn hx⟩,
    fun ⟨h0, hx⟩ ↦ hx ▸ gridInterpolation_mem_polygonalSubmodule h0⟩

/-- For `n ≠ 0`, the path with given coordinates defines a linear isometric equivalence of `ℝⁿ`,
with the supremum norm, and the space `P_n`, with the uniform norm. -/
def polygonalEquiv (hn : n ≠ 0) : (Fin n → ℝ) ≃ₗᵢ[ℝ] polygonalSubmodule n where
  toFun v := ⟨polygonalPath n v, polygonalPath_mem_polygonalSubmodule v⟩
  invFun x := gridValues n x
  left_inv := gridValues_polygonalPath
  right_inv x := Subtype.ext <|
    (polygonalPath_gridValues (mem_polygonalSubmodule_iff.1 x.property).1).trans
      (gridInterpolation_eq_self_of_mem_polygonalSubmodule hn x.property)
  map_add' v w := Subtype.ext (map_add _ v w)
  map_smul' c v := Subtype.ext (map_smul _ c v)
  norm_map' v := (polygonalPath n).norm_map v

/-- The equivalence maps `v` to the path with coordinates `v`. -/
@[simp]
theorem coe_polygonalEquiv_apply (hn : n ≠ 0) (v : Fin n → ℝ) :
    (polygonalEquiv hn v : C(I, ℝ)) = polygonalPath n v := (rfl)

/-- The inverse of the equivalence maps a path in `P_n` to its coordinates. -/
@[simp]
theorem polygonalEquiv_symm_apply (hn : n ≠ 0) (x : polygonalSubmodule n) :
    (polygonalEquiv hn).symm x = gridValues n (x : C(I, ℝ)) := (rfl)

/-- For `n ≠ 0`, the paths in `P_n` are the paths with given coordinates. -/
theorem range_polygonalPath (hn : n ≠ 0) :
    (polygonalPath n).range = polygonalSubmodule n := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨gridValues n x,
    (polygonalPath_gridValues (mem_polygonalSubmodule_iff.1 hx).1).trans
      (gridInterpolation_eq_self_of_mem_polygonalSubmodule hn hx)⟩⟩
  rintro ⟨v, rfl⟩
  exact polygonalPath_mem_polygonalSubmodule v

end TauCeti
