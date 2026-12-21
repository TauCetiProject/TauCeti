/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Alternating.Basic
public import TauCeti.Topology.Grassmannian.Oriented.InnerProductSpace
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# The value of an alternating form on an oriented plane

Let `φ` be a continuous real-alternating `k`-form on a real inner product space `E`, with values in
any real topological vector space `F`. Two orthonormal frames spanning the same oriented `k`-plane
have the same wedge `v₁ ∧ ⋯ ∧ v_k`
(`TauCeti.OrientedGrassmannian.ofStiefel_eq_ofStiefel_iff_ιMulti_eq`), so `φ` takes the same value
on them. In positive degree, where every oriented plane is spanned by an orthonormal frame, this
defines the value `ContinuousAlternatingMap.orientedValue φ p` of `φ` on an oriented plane `p`, a
continuous function on the oriented Grassmannian. Reversing the orientation of the plane negates
the value.

For a real form of comass at most one, the oriented planes on which the value is one are its
equality planes (`ContinuousAlternatingMap.equalityLocus`). For a complex-valued form such as the
holomorphic volume form `dz₁ ∧ ⋯ ∧ dzₙ` of `ℂⁿ`, the value on an oriented Lagrangian plane is its
phase.

## Main definitions

* `ContinuousAlternatingMap.orientedValue`: the value of a form on an oriented plane.

## Main results

* `ContinuousAlternatingMap.apply_eq_apply_of_ofStiefel_eq`: a form takes the same value on two
  orthonormal frames spanning the same oriented plane.
* `ContinuousAlternatingMap.orientedValue_ofStiefel`: the value on the oriented span of an
  orthonormal frame is the value on the frame.
* `ContinuousAlternatingMap.continuous_orientedValue`: the value is continuous on the oriented
  Grassmannian.
* `ContinuousAlternatingMap.orientedValue_neg`: reversing the orientation negates the value.

## References

* R. Harvey and H. B. Lawson, *Calibrated geometries*, Acta Math. 148 (1982), §II.3.
-/

public section

noncomputable section

open TauCeti TauCeti.OrientedGrassmannian exteriorPower

namespace ContinuousAlternatingMap

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [AddCommGroup G] [Module ℝ G] [TopologicalSpace G] {k : ℕ}

/-- A form takes the same value on two orthonormal frames spanning the same oriented plane. -/
theorem apply_eq_apply_of_ofStiefel_eq (φ : E [⋀^Fin k]→L[ℝ] F) {v w : stiefel E k}
    (h : ofStiefel w = ofStiefel v) : φ w = φ v := by
  simpa using congr(alternatingMapLinearEquiv φ.toAlternatingMap
    $(ofStiefel_eq_ofStiefel_iff_ιMulti_eq.1 h))

variable [NeZero k]

/-- The **value of a form on an oriented plane**: the value of `φ` on a positively oriented
orthonormal frame of the plane, which does not depend on the frame
(`ContinuousAlternatingMap.orientedValue_ofStiefel`). -/
def orientedValue (φ : E [⋀^Fin k]→L[ℝ] F) (p : OrientedGrassmannian E k) : F :=
  φ (Function.surjInv ofStiefel_surjective p : stiefel E k)

/-- The value of a form on the oriented span of an orthonormal frame is its value on the frame. -/
@[simp]
theorem orientedValue_ofStiefel (φ : E [⋀^Fin k]→L[ℝ] F) (v : stiefel E k) :
    φ.orientedValue (ofStiefel v) = φ v :=
  φ.apply_eq_apply_of_ofStiefel_eq (Function.surjInv_eq ofStiefel_surjective (ofStiefel v))

/-- The value of a form on an oriented plane depends continuously on the plane. -/
@[fun_prop]
theorem continuous_orientedValue (φ : E [⋀^Fin k]→L[ℝ] F) : Continuous φ.orientedValue := by
  refine OrientedGrassmannian.continuous_iff.2 ?_
  have h : φ.orientedValue ∘ ofStiefel = fun v : stiefel E k ↦ φ v :=
    funext φ.orientedValue_ofStiefel
  rw [h]
  exact φ.cont.comp continuous_subtypeVal

/-- Reversing the orientation of a plane negates the value of a form on it. -/
@[simp]
theorem orientedValue_neg (φ : E [⋀^Fin k]→L[ℝ] F) (p : OrientedGrassmannian E k) :
    φ.orientedValue (-p) = -φ.orientedValue p := by
  classical
  obtain ⟨v, rfl⟩ := ofStiefel_surjective p
  let i : Fin k := ⟨0, Nat.pos_of_neZero k⟩
  rw [← ofStiefel_update_neg v i, orientedValue_ofStiefel, orientedValue_ofStiefel]
  have h := φ.toAlternatingMap.map_update_neg (v : Fin k → E) i ((v : Fin k → E) i)
  rwa [Function.update_eq_self] at h

/-- The value of the zero form on every oriented plane is zero. -/
@[simp]
theorem zero_orientedValue (p : OrientedGrassmannian E k) :
    (0 : E [⋀^Fin k]→L[ℝ] F).orientedValue p = 0 := by
  obtain ⟨v, rfl⟩ := ofStiefel_surjective p
  simp

/-- The value of a sum of forms is the sum of the values. -/
@[simp]
theorem add_orientedValue [ContinuousAdd F] (φ ψ : E [⋀^Fin k]→L[ℝ] F)
    (p : OrientedGrassmannian E k) :
    (φ + ψ).orientedValue p = φ.orientedValue p + ψ.orientedValue p := by
  obtain ⟨v, rfl⟩ := ofStiefel_surjective p
  simp

/-- The value of a scalar multiple of a form is the scalar multiple of the value. -/
@[simp]
theorem smul_orientedValue [ContinuousConstSMul ℝ F] (c : ℝ) (φ : E [⋀^Fin k]→L[ℝ] F)
    (p : OrientedGrassmannian E k) :
    (c • φ).orientedValue p = c • φ.orientedValue p := by
  obtain ⟨v, rfl⟩ := ofStiefel_surjective p
  simp

/-- The value of the negative of a form is the negative of the value. -/
@[simp]
theorem neg_orientedValue [IsTopologicalAddGroup F] (φ : E [⋀^Fin k]→L[ℝ] F)
    (p : OrientedGrassmannian E k) :
    (-φ).orientedValue p = -φ.orientedValue p := by
  obtain ⟨v, rfl⟩ := ofStiefel_surjective p
  simp

/-- Composing a form with a continuous linear map composes its values on oriented planes with the
map. -/
@[simp]
theorem _root_.ContinuousLinearMap.compContinuousAlternatingMap_orientedValue (L : F →L[ℝ] G)
    (φ : E [⋀^Fin k]→L[ℝ] F) (p : OrientedGrassmannian E k) :
    (L.compContinuousAlternatingMap φ).orientedValue p = L (φ.orientedValue p) := by
  obtain ⟨v, rfl⟩ := ofStiefel_surjective p
  simp

end ContinuousAlternatingMap
