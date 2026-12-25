/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Rank-one updates of continuous linear maps

For a continuous linear functional `φ` on `E` and a vector `u` of `F`, the map
`φ.smulRight u : x ↦ φ x • u` has rank at most one. Adding it to an invertible continuous linear
map `B : E →L[𝕜] F` gives an invertible map exactly when the scalar `1 + φ (B⁻¹ u)` is nonzero.
This is the invertibility criterion in the Sherman–Morrison formula. For an endomorphism `B` of a
finite-dimensional vector space over a field, the scalar is `det (B + φ.smulRight u) / det B`.

A transverse dilation scales by `c` modulo the line through `u`. The same calculation after
conjugation gives the exact correction along the inverse image of `u`.

## Main results

* `ContinuousLinearMap.dilation_apply_sub_smul` and
  `ContinuousLinearMap.IsInvertible.inverse_dilation_apply_sub_smul` compute these corrections.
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

section Dilation

variable {R E X : Type*} [CommRing R] [TopologicalSpace R]
  [AddCommGroup E] [Module R E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul R E]

/-- The transverse dilation differs from multiplication by `c` by a multiple of `u`.
When `ℓ u = 1` it fixes `u`, but the formula holds without this normalization. -/
theorem dilation_apply_sub_smul (ℓ : E →L[R] R) (u : E) (c : R) (z : E) :
    (1 + (c - 1) • (1 - ℓ.smulRight u) : E →L[R] E) z - c • z = ((1 - c) * ℓ z) • u := by
  simp only [add_apply, smul_apply, sub_apply, smulRight_apply, one_apply_eq_self]
  module

/-- Conjugating a transverse dilation by `A` transports its correction term to the line
through `A.inverse u`. -/
theorem IsInvertible.inverse_dilation_apply_sub_smul [AddCommGroup X] [Module R X]
    [TopologicalSpace X] {A : X →L[R] E} (hA : A.IsInvertible)
    (ℓ : E →L[R] R) (u : E) (c : R) (z : X) :
    A.inverse ((1 + (c - 1) • (1 - ℓ.smulRight u)) (A z)) - c • z =
      ((1 - c) * ℓ (A z)) • A.inverse u := by
  simpa only [map_sub, map_smul, hA.inverse_apply_self] using
    congrArg A.inverse (ℓ.dilation_apply_sub_smul u c (A z))

end Dilation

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
  -- A nonzero functional `φ` has the continuous section `a ↦ a • e`, an embedding of `𝕜` into
  -- `E` along which the topological structure of `E` restricts to `𝕜`.
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp hφ
  rw [zero_apply] at hx
  let e := (φ x)⁻¹ • x
  have he : φ e = 1 := by simp [e, hx]
  have hind : Topology.IsInducing (toSpanSingleton 𝕜 e) :=
    (Function.LeftInverse.isEmbedding (f := φ) (fun a ↦ by simp [he]) φ.continuous
      (toSpanSingleton 𝕜 e).continuous).isInducing
  let : IsTopologicalAddGroup 𝕜 := Topology.IsInducing.isTopologicalAddGroup _ hind
  let : ContinuousSMul 𝕜 𝕜 := hind.continuousSMul continuous_id (by simp [smul_smul])
  let : ContinuousMul 𝕜 := ⟨continuous_smul⟩
  have hfac : ContinuousLinearMap.id 𝕜 E + φ.smulRight w =
      1 - (toSpanSingleton 𝕜 (-w)).comp φ := by
    rw [toSpanSingleton_neg, neg_comp, toSpanSingleton_comp, sub_neg_eq_add, one_def]
  have hscalar : (1 : 𝕜 →L[𝕜] 𝕜) - φ.comp (toSpanSingleton 𝕜 (-w)) =
      toSpanSingleton 𝕜 (1 + φ w) := ext_ring (by simp)
  rw [hfac, isInvertible_iff_isUnit, isUnit_one_sub_comp_comm, hscalar,
    ← isInvertible_iff_isUnit, isInvertible_toSpanSingleton_iff]

/-- **Sherman–Morrison criterion.** For an invertible continuous linear map `B`, the rank-one
update `x ↦ B x + φ x • u` is invertible if and only if `1 + φ (B⁻¹ u) ≠ 0`. -/
theorem IsInvertible.add_smulRight_iff {B : E →L[𝕜] F} (hB : B.IsInvertible) (φ : E →L[𝕜] 𝕜)
    (u : F) : (B + φ.smulRight u).IsInvertible ↔ 1 + φ (B.inverse u) ≠ 0 := by
  have hfac : B + φ.smulRight u =
      B ∘L (ContinuousLinearMap.id 𝕜 E + φ.smulRight (B.inverse u)) := by
    rw [comp_add, comp_id, ← toSpanSingleton_comp, ← toSpanSingleton_comp, ← comp_assoc,
      comp_toSpanSingleton, hB.self_apply_inverse]
  rw [hfac, ← isInvertible_id_add_smulRight_iff]
  obtain ⟨e, rfl⟩ := hB
  exact isInvertible_equiv_comp

end ContinuousLinearMap
