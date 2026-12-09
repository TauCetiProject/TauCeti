/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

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
`x ↦ x - φ x • (1 + φ w)⁻¹ • w`. -/
theorem isInvertible_id_add_smulRight_iff (φ : E →L[𝕜] 𝕜) (w : E) :
    (ContinuousLinearMap.id 𝕜 E + φ.smulRight w).IsInvertible ↔ 1 + φ w ≠ 0 := by
  by_cases hφ : φ = 0
  · subst φ
    simp [isInvertible_id]
  -- A nonzero functional gives a continuous section, so scalar operations are continuous.
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp hφ
  change φ x ≠ 0 at hx
  let e := (φ x)⁻¹ • x
  have he : φ e = 1 := by simp [e, hx]
  let : IsTopologicalAddGroup 𝕜 :=
    { continuous_add := by
        simpa [Function.comp_def, map_add, map_smul, he, smul_eq_mul, hx] using
          φ.continuous.comp (((continuous_fst.smul continuous_const).add
            (continuous_snd.smul continuous_const)) :
              Continuous (fun p : 𝕜 × 𝕜 ↦ p.1 • e + p.2 • e))
      continuous_neg := by
        simpa [Function.comp_def, map_neg, map_smul, he, smul_eq_mul] using
          φ.continuous.comp ((continuous_id.smul continuous_const :
            Continuous (fun a : 𝕜 ↦ a • e)).neg) }
  let : ContinuousMul 𝕜 := ⟨by
    simpa [Function.comp_def, map_smul, he, smul_eq_mul] using
      φ.continuous.comp (continuous_fst.smul (continuous_snd.smul continuous_const) :
        Continuous (fun p : 𝕜 × 𝕜 ↦ p.1 • p.2 • e))⟩
  have hfac : ContinuousLinearMap.id 𝕜 E + φ.smulRight w =
      1 - (toSpanSingleton 𝕜 (-w)).comp φ := by
    ext x
    simp
  have hscalar : (1 : 𝕜 →L[𝕜] 𝕜) - φ.comp (toSpanSingleton 𝕜 (-w)) =
      toSpanSingleton 𝕜 (1 + φ w) := ext_ring (by simp)
  rw [hfac, isInvertible_iff_isUnit, isUnit_one_sub_comp_comm, hscalar,
    ← isInvertible_iff_isUnit]
  refine ⟨?_, fun hc ↦ .of_inverse (g := toSpanSingleton 𝕜 (1 + φ w)⁻¹) ?_ ?_⟩
  · rintro h hc
    rw [hc, toSpanSingleton_zero, isInvertible_zero_iff] at h
    exact not_subsingleton 𝕜 h.1
  all_goals ext; simp [hc]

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
