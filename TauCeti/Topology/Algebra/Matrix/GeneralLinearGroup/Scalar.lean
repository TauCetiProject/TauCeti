/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix

/-!
# Scalar matrices in the topological general linear group

The scalar matrix `Matrix.GeneralLinearGroup.scalar n u`, with the unit `u` on the diagonal,
depends continuously on `u`.

Write `d = Fintype.card n`. An element `g` of `GL n R` is `scalar n z * s` with `s` of determinant
one as soon as `det g = z ^ d`, and `s = (scalar n z)⁻¹ * g` is then close to `1` when `g` and `z`
are. So when units of `R` near `1` have `d`-th roots near `1`, as in a nonarchimedean local field
in which `d` is nonzero, the products of scalar matrices near `1` with elements of `SL n R` near
`1` fill a neighbourhood of `1` in `GL n R`.

## Main results

* `Matrix.GeneralLinearGroup.continuous_scalar`: the map `scalar n : Rˣ → GL n R` is continuous.
* `Matrix.GeneralLinearGroup.image_scalar_mul_image_toGL_mem_nhds_one`: if the `d`-th power map of
  `Rˣ` sends neighbourhoods of `1` to neighbourhoods of `1`, then `scalar n '' W * toGL '' J` is a
  neighbourhood of `1` in `GL n R` for all neighbourhoods `W` of `1` in `Rˣ` and `J` of `1` in
  `SL n R`.
-/

public section

namespace Matrix.GeneralLinearGroup

/-- The scalar matrix `scalar n u` in `GL n R`, with the unit `u` on the diagonal, depends
continuously on `u`. -/
@[continuity, fun_prop]
theorem continuous_scalar {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R]
    [TopologicalSpace R] : Continuous (scalar n : Rˣ → GL n R) := by
  unfold scalar
  refine Continuous.units_map _ ?_
  simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
  exact (show Continuous fun a : R ↦ diagonal fun _ : n ↦ a by fun_prop).congr
    fun a ↦ (Matrix.scalar_apply a).symm

open Filter Topology Pointwise SpecialLinearGroup in
/-- If units of `R` near `1` have `Fintype.card n`-th roots near `1`, then the products of scalar
matrices near `1` with elements of `SL n R` near `1` form a neighbourhood of `1` in `GL n R`. -/
theorem image_scalar_mul_image_toGL_mem_nhds_one {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    (hpow : 𝓝 (1 : Rˣ) ≤ (𝓝 1).map (· ^ Fintype.card n)) {W : Set Rˣ} (hW : W ∈ 𝓝 1)
    {J : Set (SpecialLinearGroup n R)} (hJ : J ∈ 𝓝 1) :
    scalar n '' W * toGL '' J ∈ 𝓝 (1 : GL n R) := by
  -- `SL n R` carries the topology induced from `GL n R`, so `J` is cut out by some `N ∈ 𝓝 1`.
  rw [isInducing_toGL.nhds_eq_comap, map_one, mem_comap] at hJ
  obtain ⟨N, hN, hNJ⟩ := hJ
  have hc : Continuous fun p : Rˣ × GL n R ↦ (scalar n p.1)⁻¹ * p.2 := by fun_prop
  obtain ⟨W₁, hW₁, N₁, hN₁, hprod⟩ :=
    mem_nhds_prod_iff.1 (hc.continuousAt (x := (1, 1)) (by simpa using hN))
  have hdet : det ⁻¹' ((· ^ Fintype.card n) '' (W ∩ W₁)) ∈ 𝓝 (1 : GL n R) :=
    (GeneralLinearGroup.continuous_det.tendsto' 1 1 (map_one _))
      (hpow (image_mem_map (inter_mem hW hW₁)))
  filter_upwards [hN₁, hdet] with g hg ⟨z, ⟨hzW, hzW₁⟩, (hz : z ^ Fintype.card n = det g)⟩
  -- `(scalar n z)⁻¹ * g` has determinant one, so it comes from `SL n R`.
  obtain ⟨s, hs⟩ : (scalar n z)⁻¹ * g ∈ (toGL : SpecialLinearGroup n R →* GL n R).range := by
    rw [range_toGL_eq_ker_det, MonoidHom.mem_ker, map_mul, map_inv, det_scalar, hz,
      inv_mul_cancel]
  refine Set.mem_mul.2 ⟨scalar n z, ⟨z, hzW, rfl⟩, toGL s, ⟨s, hNJ ?_, rfl⟩, ?_⟩
  · rw [Set.mem_preimage, hs]
    exact hprod (Set.mk_mem_prod hzW₁ hg)
  · rw [hs, mul_inv_cancel_left]

end Matrix.GeneralLinearGroup
