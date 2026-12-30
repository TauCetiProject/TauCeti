/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Projectivization.CrossRatio
public import TauCeti.Topology.Compactification.OnePoint.Division
import TauCeti.LinearAlgebra.Matrix.Determinant.FinTwo

/-!
# The projective cross-ratio of four plane vectors

Let `F` be a field and write `[u, v] = u₀ v₁ - u₁ v₀` for the determinant with rows
`u v : Fin 2 → F`. This file defines the cross-ratio of four vectors as a point of the projective
line `ℙ¹(F) = F ∪ {∞}`, here `OnePoint F`:

`projCrossRatio u v w z = ([z, u] [w, v]) / ([z, v] [w, u])`,

computed with the projective quotient `OnePoint.projDiv`. On vectors representing four points of
the projective line with `[u] ≠ [v]` and `[w] ≠ [z]`, and with nonzero denominator, it is the scalar
cross-ratio `Projectivization.crossRatio` (`TauCeti.projCrossRatio_eq_coe_crossRatio`), normalized
by `(0, ∞, 1, x) ↦ x` in column coordinates. Unlike the scalar, it also has the expected value when
two of the points coincide. If `u, v` are independent and `w, z` are independent, then the value is
`0` for `z ∥ u` or `w ∥ v`, and `∞` for `z ∥ v` or `w ∥ u`. If only one of these two pairs is
independent, and neither of its vectors is proportional to one of the other two, then the value is
`1`. These are the degenerate points `0`, `1` and `∞` which the projective presentations of Bloch
groups keep.

## Main definitions

* `TauCeti.projCrossRatio u v w z`: the cross-ratio in `OnePoint F` of four vectors of `F²`.

## Main results

* `TauCeti.projCrossRatio_eq_infty_iff`, `TauCeti.projCrossRatio_eq_zero_iff` and
  `TauCeti.projCrossRatio_eq_one_iff`: the degenerate values.
* `TauCeti.projCrossRatio_smul`, `TauCeti.projCrossRatio_mulVec`: invariance under rescaling the
  vectors and under invertible matrices.
* `TauCeti.projCrossRatio_swap_pairs`, `TauCeti.one_projDiv_projCrossRatio` and
  `TauCeti.map_one_sub_projCrossRatio`: exchanging the two pairs keeps the cross-ratio, exchanging
  the first two vectors inverts it, and exchanging the first and the third replaces it by one minus
  it.
* `TauCeti.projDiv_projCrossRatio_projCrossRatio`: the chain rule for quotients of cross-ratios.
* `TauCeti.map_projCrossRatio`: homomorphisms of fields commute with the cross-ratio.
-/

public section

open Matrix OnePoint

namespace TauCeti

variable {F : Type*} [Field F]

/-- The cross-ratio `([z, u] [w, v]) / ([z, v] [w, u])` of four vectors of `F²`, as a point of the
projective line `OnePoint F`. Here `[u, v]` is the determinant with rows `u` and `v` and the
quotient is `OnePoint.projDiv`, so the value is `∞` when the denominator vanishes. -/
noncomputable def projCrossRatio (u v w z : Fin 2 → F) : OnePoint F :=
  projDiv (((of ![z, u]).det * (of ![w, v]).det : F) : OnePoint F)
    (((of ![z, v]).det * (of ![w, u]).det : F) : OnePoint F)

theorem projCrossRatio_def (u v w z : Fin 2 → F) :
    projCrossRatio u v w z =
      projDiv (((of ![z, u]).det * (of ![w, v]).det : F) : OnePoint F)
        (((of ![z, v]).det * (of ![w, u]).det : F) : OnePoint F) :=
  (rfl)

/-- The cross-ratio of `u, v, w, z` is `∞` exactly when `z ∥ v` or `w ∥ u`. -/
theorem projCrossRatio_eq_infty_iff {u v w z : Fin 2 → F} :
    projCrossRatio u v w z = ∞ ↔ (of ![z, v]).det = 0 ∨ (of ![w, u]).det = 0 := by
  rw [projCrossRatio_def, coe_projDiv_coe_eq_infty_iff, mul_eq_zero]

/-- A finite cross-ratio of `u, v, w, z` is `0` exactly when `z ∥ u` or `w ∥ v`. -/
theorem projCrossRatio_eq_zero_iff {u v w z : Fin 2 → F} (hzv : (of ![z, v]).det ≠ 0)
    (hwu : (of ![w, u]).det ≠ 0) :
    projCrossRatio u v w z = ((0 : F) : OnePoint F) ↔
      (of ![z, u]).det = 0 ∨ (of ![w, v]).det = 0 := by
  have h := mul_ne_zero hzv hwu
  rw [projCrossRatio_def, coe_projDiv_coe _ h, OnePoint.coe_eq_coe, div_eq_zero_iff,
    or_iff_left h, mul_eq_zero]

/-- A finite cross-ratio of `u, v, w, z` is `1` exactly when `z ∥ w` or `v ∥ u`. -/
theorem projCrossRatio_eq_one_iff {u v w z : Fin 2 → F} (hzv : (of ![z, v]).det ≠ 0)
    (hwu : (of ![w, u]).det ≠ 0) :
    projCrossRatio u v w z = ((1 : F) : OnePoint F) ↔
      (of ![z, w]).det = 0 ∨ (of ![v, u]).det = 0 := by
  have h := mul_ne_zero hzv hwu
  rw [projCrossRatio_def, coe_projDiv_coe _ h, OnePoint.coe_eq_coe, div_eq_one_iff_eq h, eq_comm,
    ← sub_eq_zero, det_of_mul_det_of_sub, mul_eq_zero]

/-- On representatives of points of the projective line with `[u] ≠ [v]` and `[w] ≠ [z]`, and with
nonzero denominator, the projective cross-ratio is the scalar cross-ratio
`Projectivization.crossRatio`. -/
theorem projCrossRatio_eq_coe_crossRatio {u v w z : Fin 2 → F} (hu : u ≠ 0) (hv : v ≠ 0)
    (hw : w ≠ 0) (hz : z ≠ 0) (huv : Projectivization.mk F u hu ≠ Projectivization.mk F v hv)
    (hwz : Projectivization.mk F w hw ≠ Projectivization.mk F z hz)
    (hzv : (of ![z, v]).det ≠ 0) (hwu : (of ![w, u]).det ≠ 0) :
    projCrossRatio u v w z =
      ((Projectivization.crossRatio (Projectivization.mk F u hu) (Projectivization.mk F v hv)
        (Projectivization.mk F w hw) (Projectivization.mk F z hz) : F) : OnePoint F) := by
  rw [Projectivization.crossRatio_mk hu hv hw hz huv hwz, projCrossRatio_def,
    coe_projDiv_coe _ (mul_ne_zero hzv hwu)]

/-- The normalization of the cross-ratio: `(0, ∞, 1, x) ↦ x` in the column coordinates
`x = [1 : x]` and `∞ = [0 : 1]`. -/
@[simp]
theorem projCrossRatio_zero_infty_one (x : F) :
    projCrossRatio ![1, 0] ![0, 1] ![1, 1] ![1, x] = (x : OnePoint F) := by
  simp [projCrossRatio_def]

/-- The cross-ratio depends only on the lines spanned by the four vectors. -/
theorem projCrossRatio_smul {a b c d : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (u v w z : Fin 2 → F) :
    projCrossRatio (a • u) (b • v) (c • w) (d • z) = projCrossRatio u v w z := by
  have h : a * b * c * d ≠ 0 := by simp [ha, hb, hc, hd]
  simp only [projCrossRatio_def, det_of_smul_smul]
  rw [← coe_mul_projDiv_coe_mul h (_ * (of ![w, v]).det)]
  congr 2 <;> ring

/-- An invertible matrix, applied to the four vectors, keeps their cross-ratio. -/
theorem projCrossRatio_mulVec {A : Matrix (Fin 2) (Fin 2) F} (hA : A.det ≠ 0)
    (u v w z : Fin 2 → F) :
    projCrossRatio (A *ᵥ u) (A *ᵥ v) (A *ᵥ w) (A *ᵥ z) = projCrossRatio u v w z := by
  simp only [projCrossRatio_def, det_of_mulVec_mulVec]
  rw [← coe_mul_projDiv_coe_mul (pow_ne_zero 2 hA) (_ * (of ![w, v]).det)]
  congr 2 <;> ring

/-- Exchanging the first pair of vectors with the second pair keeps the cross-ratio. -/
theorem projCrossRatio_swap_pairs (u v w z : Fin 2 → F) :
    projCrossRatio w z u v = projCrossRatio u v w z := by
  simp only [projCrossRatio_def, det_fin_two, of_apply, cons_val_zero, cons_val_one]
  congr 2 <;> ring

/-- Exchanging the vectors within both pairs keeps the cross-ratio. -/
theorem projCrossRatio_swap_within_pairs (u v w z : Fin 2 → F) :
    projCrossRatio v u z w = projCrossRatio u v w z := by
  rw [projCrossRatio_def, projCrossRatio_def, mul_comm, mul_comm (of ![w, u]).det]

/-- Exchanging the first two vectors inverts the cross-ratio, unless its numerator and its
denominator both vanish. For `u, v` independent and `w, z` independent the hypothesis is
`Matrix.det_of_mul_det_of_ne_zero_or`. -/
theorem one_projDiv_projCrossRatio {u v w z : Fin 2 → F}
    (h : (of ![z, u]).det * (of ![w, v]).det ≠ 0 ∨ (of ![z, v]).det * (of ![w, u]).det ≠ 0) :
    projDiv ((1 : F) : OnePoint F) (projCrossRatio u v w z) = projCrossRatio v u w z := by
  rw [projCrossRatio_def, one_projDiv_projDiv h, projCrossRatio_def]

/-- **The chain rule for cross-ratios**: the quotient of the cross-ratios of `u, v, w, y` and
`u, v, w, z` is the cross-ratio of `u, v, z, y`. Here `w` is independent of `u` and of `v`, and `z`
is not proportional to both `u` and `v`. If the quotient is indeterminate, both sides are `∞`. -/
theorem projDiv_projCrossRatio_projCrossRatio {u v w z : Fin 2 → F} (hwu : (of ![w, u]).det ≠ 0)
    (hwv : (of ![w, v]).det ≠ 0) (hz : (of ![z, u]).det ≠ 0 ∨ (of ![z, v]).det ≠ 0)
    (y : Fin 2 → F) :
    projDiv (projCrossRatio u v w y) (projCrossRatio u v w z) = projCrossRatio u v z y := by
  simp only [projCrossRatio_def]
  rw [projDiv_projDiv_projDiv _ _ (by simpa [hwu, hwv] using hz),
    ← coe_mul_projDiv_coe_mul (mul_ne_zero hwu hwv) (_ * (of ![z, v]).det)]
  congr 2 <;> ring

/-- Exchanging the first and the third vector replaces the cross-ratio `X` by `1 - X`. -/
theorem map_one_sub_projCrossRatio (u v w z : Fin 2 → F) :
    (projCrossRatio u v w z).map (fun x : F => 1 - x) = projCrossRatio w v u z := by
  rw [projCrossRatio_def, map_one_sub_projDiv, det_of_mul_det_of_sub, projCrossRatio_def,
    ← coe_mul_projDiv_coe_mul (neg_ne_zero.2 (one_ne_zero (α := F))), det_of_swap u v,
    det_of_swap u w]
  congr 2 <;> ring

/-- A homomorphism of fields, applied to the entries of the four vectors, is applied to their
cross-ratio. -/
@[simp]
theorem map_projCrossRatio {K : Type*} [Field K] (f : F →+* K) (u v w z : Fin 2 → F) :
    (projCrossRatio u v w z).map f = projCrossRatio (f ∘ u) (f ∘ v) (f ∘ w) (f ∘ z) := by
  simp [projCrossRatio_def, det_fin_two]

end TauCeti
