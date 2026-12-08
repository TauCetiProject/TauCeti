/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Invertibility of a rank-one update of a continuous linear map

For a continuous linear functional `φ` on `E` and a vector `u` of `F`, the map
`φ.smulRight u : x ↦ φ x • u` has rank at most one. Adding it to an invertible continuous linear
map `B : E →L[𝕜] F` gives an invertible map exactly when the scalar `1 + φ (B⁻¹ u)` is nonzero.
This is the invertibility criterion in the Sherman–Morrison formula; in finite dimension the
scalar is `det (B + φ.smulRight u) / det B`.

## Main results

* `ContinuousLinearMap.isInvertible_id_add_smulRight_iff`: `id + φ.smulRight w` is invertible if
  and only if `1 + φ w ≠ 0`.
* `ContinuousLinearMap.IsInvertible.add_smulRight_iff`: for an invertible `B`, the update
  `B + φ.smulRight u` is invertible if and only if `1 + φ (B.inverse u) ≠ 0`.

## References

* C. T. Kelley, *Iterative Methods for Linear and Nonlinear Equations*, Frontiers in Applied
  Mathematics 16, SIAM, 1995, Proposition 7.3.1, p. 124.
-/

public section

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [DivisionRing 𝕜] [TopologicalSpace 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul 𝕜 E] [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F]

/-- **Sherman–Morrison criterion for the identity.** The rank-one perturbation
`x ↦ x + φ x • w` of the identity is invertible if and only if `1 + φ w ≠ 0`; its inverse is then
`x ↦ x - (1 + φ w)⁻¹ • φ x • w`. -/
theorem isInvertible_id_add_smulRight_iff (φ : E →L[𝕜] 𝕜) (w : E) :
    (ContinuousLinearMap.id 𝕜 E + φ.smulRight w).IsInvertible ↔ 1 + φ w ≠ 0 := by
  refine ⟨fun h h0 ↦ ?_, fun h ↦ ?_⟩
  · -- If `1 + φ w = 0`, the map kills `w`, so `w = 0` and `1 + φ w = 1`.
    have hw : (ContinuousLinearMap.id 𝕜 E + φ.smulRight w) w = 0 :=
      calc (ContinuousLinearMap.id 𝕜 E + φ.smulRight w) w
        _ = (1 + φ w) • w := by
          rw [_root_.add_apply, id_apply, smulRight_apply, add_smul, one_smul]
        _ = 0 := by rw [h0, zero_smul]
    have hw0 : w = 0 := h.injective (hw.trans (map_zero _).symm)
    rw [hw0, map_zero, add_zero] at h0
    exact one_ne_zero h0
  · -- The inverse is `x ↦ x - φ x • c • w` with `c = (1 + φ w)⁻¹`.
    have hc₁ : (1 + φ w)⁻¹ * (1 + φ w) = 1 := inv_mul_cancel₀ h
    have hc₂ : 1 - φ w * (1 + φ w)⁻¹ = (1 + φ w)⁻¹ :=
      sub_eq_iff_eq_add.2 (by rw [← one_add_mul, mul_inv_cancel₀ h])
    refine IsInvertible.of_inverse
      (g := ContinuousLinearMap.id 𝕜 E - φ.smulRight ((1 + φ w)⁻¹ • w)) ?_ ?_
    · ext x
      have hx : φ x * (1 + φ w)⁻¹ + φ x * (1 + φ w)⁻¹ * φ w = φ x := by
        rw [mul_assoc, ← mul_add, ← mul_one_add, hc₁, mul_one]
      simp only [coe_comp, Function.comp_apply, _root_.add_apply, _root_.sub_apply, id_apply,
        smulRight_apply, map_sub, map_smul, smul_smul]
      rw [smul_add, smul_smul, ← add_smul, hx, add_sub_cancel_right]
    · ext x
      have hx : φ x - φ x * (φ w * (1 + φ w)⁻¹) = φ x * (1 + φ w)⁻¹ := by
        rw [← mul_one_sub, hc₂]
      simp only [coe_comp, Function.comp_apply, _root_.add_apply, _root_.sub_apply, id_apply,
        smulRight_apply, map_add, map_smul, smul_smul]
      rw [smul_sub, smul_smul, ← sub_smul, hx, sub_add_cancel]

/-- **Sherman–Morrison criterion.** For an invertible continuous linear map `B`, the rank-one
update `x ↦ B x + φ x • u` is invertible if and only if `1 + φ (B⁻¹ u) ≠ 0`. -/
theorem IsInvertible.add_smulRight_iff {B : E →L[𝕜] F} (hB : B.IsInvertible) (φ : E →L[𝕜] 𝕜)
    (u : F) : (B + φ.smulRight u).IsInvertible ↔ 1 + φ (B.inverse u) ≠ 0 := by
  have hfac : B + φ.smulRight u =
      B ∘L (ContinuousLinearMap.id 𝕜 E + φ.smulRight (B.inverse u)) := by
    ext x
    simp only [coe_comp, Function.comp_apply, _root_.add_apply, id_apply, smulRight_apply,
      map_add, map_smul, hB.self_apply_inverse]
  rw [hfac, ← isInvertible_id_add_smulRight_iff]
  obtain ⟨e, rfl⟩ := hB
  exact isInvertible_equiv_comp

end ContinuousLinearMap
