/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Alternating.Basic
public import TauCeti.Topology.Grassmannian.Oriented.InnerProductSpace
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Basic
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
the value. In degree zero the empty frame gives the value on the positive ray and its
negative gives the value on the other ray. Applied to the wedge `v ↦ v₁ ∧ ⋯ ∧ v_k` itself,
this gives a continuous injection of the oriented Grassmannian into `⋀ᵏ E`, so the oriented
Grassmannian of a finite-dimensional space is Hausdorff.

For a real form of positive degree and comass at most one, the planes with value one are its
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
* The `T2Space` instance: the oriented Grassmannian of a finite-dimensional space is Hausdorff.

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

/-- The **value of a form on an oriented plane** is its value on a positive orthonormal
frame. In degree zero it is the constant of the form with the sign of the orientation. -/
def orientedValue (φ : E [⋀^Fin k]→L[ℝ] F) (p : OrientedGrassmannian E k) : F := by
  by_cases hk : k = 0
  · subst k
    exact if (boolHomeomorphZero E).symm p then φ ![] else -φ ![]
  · have : NeZero k := ⟨hk⟩
    exact φ (Function.surjInv ofStiefel_surjective p : stiefel E k)

/-- A zero-form evaluates on either ray according to the sign of that ray. -/
theorem orientedValue_zero_degree (φ : E [⋀^Fin 0]→L[ℝ] F) (p : OrientedGrassmannian E 0) :
    φ.orientedValue p = if (boolHomeomorphZero E).symm p then φ ![] else -φ ![] := by
  simp [orientedValue]

/-- On the canonical zero plane a zero-form takes its constant value. -/
@[simp]
theorem orientedValue_positiveZero (φ : E [⋀^Fin 0]→L[ℝ] F) :
    φ.orientedValue (positiveZero E) = φ ![] := by
  simp [orientedValue_zero_degree]

/-- The value of a form on the oriented span of an orthonormal frame is its value on the frame. -/
@[simp]
theorem orientedValue_ofStiefel (φ : E [⋀^Fin k]→L[ℝ] F) (v : stiefel E k) :
    φ.orientedValue (ofStiefel v) = φ v := by
  by_cases hk : k = 0
  · subst k
    rw [ofStiefel_zero, orientedValue_positiveZero, Subsingleton.elim (v : Fin 0 → E) ![]]
  · have : NeZero k := ⟨hk⟩
    simp only [orientedValue, dite_eq_right hk]
    exact φ.apply_eq_apply_of_ofStiefel_eq (Function.surjInv_eq ofStiefel_surjective (ofStiefel v))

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
  by_cases hk : k = 0
  · subst k
    cases h : (boolHomeomorphZero E).symm p <;> simp [orientedValue_zero_degree, h]
  have : NeZero k := ⟨hk⟩
  obtain ⟨v, rfl⟩ := ofStiefel_surjective p
  let i : Fin k := ⟨0, Nat.pos_of_neZero k⟩
  rw [← ofStiefel_update_neg v i, orientedValue_ofStiefel, orientedValue_ofStiefel]
  have h := φ.toAlternatingMap.map_update_neg (v : Fin k → E) i ((v : Fin k → E) i)
  rwa [Function.update_eq_self] at h

/-- The value of the zero form on every oriented plane is zero. -/
@[simp]
theorem zero_orientedValue (p : OrientedGrassmannian E k) :
    (0 : E [⋀^Fin k]→L[ℝ] F).orientedValue p = 0 := by
  obtain ⟨v, rfl | rfl⟩ := exists_eq_ofStiefel_or_eq_neg p <;> simp

/-- The value of a sum of forms is the sum of the values. -/
@[simp]
theorem add_orientedValue [ContinuousAdd F] (φ ψ : E [⋀^Fin k]→L[ℝ] F)
    (p : OrientedGrassmannian E k) :
    (φ + ψ).orientedValue p = φ.orientedValue p + ψ.orientedValue p := by
  obtain ⟨v, rfl | rfl⟩ := exists_eq_ofStiefel_or_eq_neg p <;> simp [add_comm]

/-- The value of a scalar multiple of a form is the scalar multiple of the value. -/
@[simp]
theorem smul_orientedValue [ContinuousConstSMul ℝ F] (c : ℝ) (φ : E [⋀^Fin k]→L[ℝ] F)
    (p : OrientedGrassmannian E k) :
    (c • φ).orientedValue p = c • φ.orientedValue p := by
  obtain ⟨v, rfl | rfl⟩ := exists_eq_ofStiefel_or_eq_neg p <;> simp

/-- The value of the negative of a form is the negative of the value. -/
@[simp]
theorem neg_orientedValue [IsTopologicalAddGroup F] (φ : E [⋀^Fin k]→L[ℝ] F)
    (p : OrientedGrassmannian E k) :
    (-φ).orientedValue p = -φ.orientedValue p := by
  obtain ⟨v, rfl | rfl⟩ := exists_eq_ofStiefel_or_eq_neg p <;> simp

/-- Composing a form with a continuous linear map composes its values on oriented planes with the
map. -/
@[simp]
theorem _root_.ContinuousLinearMap.compContinuousAlternatingMap_orientedValue (L : F →L[ℝ] G)
    (φ : E [⋀^Fin k]→L[ℝ] F) (p : OrientedGrassmannian E k) :
    (L.compContinuousAlternatingMap φ).orientedValue p = L (φ.orientedValue p) := by
  obtain ⟨v, rfl | rfl⟩ := exists_eq_ofStiefel_or_eq_neg p <;> simp

end ContinuousAlternatingMap

namespace TauCeti.OrientedGrassmannian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℕ}

/-- The oriented Grassmannian of a finite-dimensional space is Hausdorff. In positive degree the
value of the wedge `v ↦ v₁ ∧ ⋯ ∧ v_k` on an oriented plane is a continuous injection into `⋀ᵏ E`
(`TauCeti.OrientedGrassmannian.ofStiefel_eq_ofStiefel_iff_ιMulti_eq`); in degree zero the topology
is discrete. -/
instance [FiniteDimensional ℝ E] : T2Space (OrientedGrassmannian E k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · infer_instance
  · have : NeZero k := ⟨hk.ne'⟩
    let φ : E [⋀^Fin k]→L[ℝ] ⋀[ℝ]^k E :=
      (ιMulti ℝ k).mkContinuous 1 fun v ↦ by simpa using norm_ιMulti_le_prod_norm v
    refine T2Space.of_injective_continuous (f := φ.orientedValue) (fun p q h ↦ ?_)
      φ.continuous_orientedValue
    obtain ⟨v, rfl⟩ := ofStiefel_surjective p
    obtain ⟨w, rfl⟩ := ofStiefel_surjective q
    rw [φ.orientedValue_ofStiefel, φ.orientedValue_ofStiefel] at h
    exact ofStiefel_eq_ofStiefel_iff_ιMulti_eq.2 h

end TauCeti.OrientedGrassmannian
