/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.Orientation
public import TauCeti.Topology.VectorBundle.Orientation.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Complex.Determinant

/-!
# Oriented frames of an oriented bundle with fibre `ℂ`

An orientation of a vector bundle with model fibre `ℂ`, read in the trivialization at a point
`b₀`, is locally constant (`TauCeti.VectorBundleOrientation.eventually_mapOrientation_eq`), and at
`b₀` it is `Complex.orientation` or its opposite, the image of `Complex.orientation` under
conjugation (`Orientation.map_conjCLE_eq_neg`). So near `b₀` the inverses of the trivialization,
composed with the identity or with conjugation, are frames carrying `Complex.orientation` to the
orientation of the fibres (`TauCeti.VectorBundleOrientation.exists_isOpen_map_orientation`).
-/

public section

open Bundle Filter Module

namespace TauCeti.VectorBundleOrientation

/-- **Oriented frames of an oriented plane bundle.** Near every point `b₀` of the base of an
oriented bundle with fibre `ℂ`, the inverses of the trivialization at `b₀`, composed with one
fixed real-linear automorphism `σ` of `ℂ` (the identity or conjugation), carry `Complex.orientation`
to the orientation of the fibres. -/
theorem exists_isOpen_map_orientation {B : Type*} [TopologicalSpace B] {V : B → Type*}
    [∀ b, AddCommMonoid (V b)] [∀ b, Module ℝ (V b)] [∀ b, TopologicalSpace (V b)]
    [TopologicalSpace (TotalSpace ℂ V)] [FiberBundle ℂ V] [VectorBundle ℝ ℂ V]
    (o : VectorBundleOrientation ℂ V (Fin 2)) (b₀ : B) :
    ∃ t : Set B, IsOpen t ∧ b₀ ∈ t ∧ ∃ σ : ℂ ≃L[ℝ] ℂ,
      ∀ b (hb : b ∈ (trivializationAt ℂ V b₀).baseSet), b ∈ t →
        Complex.orientation.map (Fin 2)
          (σ.trans ((trivializationAt ℂ V b₀).continuousLinearEquivAt ℝ b hb).symm).toLinearEquiv =
            o b := by
  set e := trivializationAt ℂ V b₀
  have hb₀ : b₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' b₀
  obtain ⟨t, ht, hto, hb₀t⟩ :=
    eventually_nhds_iff.1 (o.eventually_mapOrientation_eq (by simp) e hb₀)
  -- The orientation read in `e` at `b₀` is `±Complex.orientation`, the image of
  -- `Complex.orientation` by the identity or by conjugation.
  obtain ⟨σ, hσ⟩ : ∃ σ : ℂ ≃L[ℝ] ℂ,
      Complex.orientation.map (Fin 2) σ.toLinearEquiv = e.mapOrientation (Fin 2) hb₀ (o b₀) := by
    rcases Orientation.eq_or_eq_neg (e.mapOrientation (Fin 2) hb₀ (o b₀)) Complex.orientation
      (by simp) with h | h <;> rw [h]
    · -- `(ContinuousLinearEquiv.refl ℝ ℂ).toLinearEquiv` is by definition `LinearEquiv.refl ℝ ℂ`.
      exact ⟨ContinuousLinearEquiv.refl ℝ ℂ, DFunLike.congr_fun (Orientation.map_refl (Fin 2)) _⟩
    · exact ⟨Complex.conjCLE, Orientation.map_conjCLE_eq_neg _ (by simp)⟩
  refine ⟨t, hto, hb₀t, σ, fun b hb hbt ↦ ?_⟩
  have h1 := ht b hbt hb
  rw [← hσ] at h1
  have hLb : (σ.trans (e.continuousLinearEquivAt ℝ b hb).symm).toLinearEquiv =
      σ.toLinearEquiv.trans (e.linearEquivAt ℝ b hb).symm :=
    LinearEquiv.ext fun ξ ↦ by simp [Trivialization.linearEquivAt_symm_apply]
  rw [hLb, Orientation.map_trans, ← h1, Trivialization.mapOrientation_apply,
    Orientation.map_symm_map]

end TauCeti.VectorBundleOrientation
