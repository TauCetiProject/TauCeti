/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Pow.Basic
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Covector

/-!
# Wedge powers in top degree against a covector

Let `ω` be a real two-form, `κ` a form vanishing as soon as one of its arguments is `X`, and `a` a
covector. If `ω ^ (m + 1) ∧ κ` has degree at least the dimension of the space, then `a ∧ ω ^ (m + 1)
∧ κ` vanishes for degree reasons, and contracting it with `X` gives

`a(X) ω ^ (m + 1) ∧ κ = (m + 1) a ∧ (ι_X ω ∧ (ω ^ m ∧ κ))`

(`ContinuousAlternatingMap.apply_mul_wedgePow_succ_pairedWedge_apply`). The contraction of
`ω ^ (m + 1) ∧ κ` itself is `ContinuousAlternatingMap.wedgePow_succ_pairedWedge_apply_vecCons`.

## Main results

* `ContinuousAlternatingMap.apply_mul_wedgePow_succ_pairedWedge_apply`: a multiple of a top-degree
  form `ω ^ (m + 1) ∧ κ` as a wedge with a covector.

## References

* N. Berline, E. Getzler, M. Vergne, *Heat Kernels and Dirac Operators*, Springer, 1992, Chapter 7.
-/

public section

open Module

namespace ContinuousAlternatingMap

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {m q : ℕ}

local notation:70 φ " ⋏ " ψ:71 =>
  pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.continuous₂ (ContinuousLinearMap.mul ℝ ℝ)) φ ψ

/-- **A multiple of a top-degree form as a wedge with a covector.** Let `ω` be a two-form, `κ` a
form vanishing as soon as one of its arguments is `X`, and `a` a covector. If `ω ^ (m + 1) ∧ κ` has
degree at least the dimension of the space, then
`a(X) ω ^ (m + 1) ∧ κ = (m + 1) a ∧ (ι_X ω ∧ (ω ^ m ∧ κ))`: contract the vanishing form
`a ∧ ω ^ (m + 1) ∧ κ` with `X`. -/
theorem apply_mul_wedgePow_succ_pairedWedge_apply [FiniteDimensional ℝ E]
    (a : E [⋀^Fin 1]→L[ℝ] ℝ) (ω : E [⋀^Fin 2]→L[ℝ] ℝ) (κ : E [⋀^Fin q]→L[ℝ] ℝ) {X : E}
    (hκ : ∀ v i, v i = X → κ v = 0) (hE : finrank ℝ E ≤ 2 * (m + 1) + q)
    (w : Fin (2 * (m + 1) + q) → E) :
    a ![X] * (ω.wedgePow (m + 1) ⋏ κ) w =
      (m + 1) * (a ⋏ (curryLeftTopological (n := 1) ω X ⋏ (ω.wedgePow m ⋏ κ)))
        (w ∘ Fin.cast (by omega)) := by
  -- Read `ω ^ (m + 1) ∧ κ` in degree `(2 m + 1 + q) + 1`.
  have hcast {b c : ℕ} (e : b = c) (θ : E [⋀^Fin b]→L[ℝ] ℝ) :
      ∃ ψ : E [⋀^Fin c]→L[ℝ] ℝ, ∀ u, ψ u = θ (u ∘ Fin.cast e) := by
    subst e
    exact ⟨θ, fun _ ↦ rfl⟩
  obtain ⟨ψ, hψ⟩ := hcast (show 2 * (m + 1) + q = 2 * m + 1 + q + 1 by omega)
    (ω.wedgePow (m + 1) ⋏ κ)
  have h := curryLeftTopological_pairedWedge_add_pairedWedge_curryLeftTopological a ψ X
    (w ∘ Fin.cast (by omega))
  rw [(a ⋏ ψ).eq_zero_of_finrank_lt (by simp; omega), curryLeftTopological_zero,
    LinearMap.zero_apply, FunLike.coe_zero, Pi.zero_apply, zero_add, hψ] at h
  refine Eq.trans ?_ (h.symm.trans ?_)
  · -- `•` on `ℝ` is `*`, and `(w ∘ Fin.cast _) ∘ Fin.cast _` is `w`, since casts preserve values.
    rfl
  · have := pairedWedge_apply_of_right_eq_smul_cast
      (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
      (show 1 + (2 * m + q) = 2 * m + 1 + q by omega) ((m : ℝ) + 1)
      (A := curryLeftTopological ψ X)
      (B := curryLeftTopological (n := 1) ω X ⋏ (ω.wedgePow m ⋏ κ))
      (fun u ↦ by
        rw [curryLeftTopological_apply_apply, hψ, wedgePow_succ_pairedWedge_apply_vecCons ω κ hκ,
          smul_eq_mul]) a (w ∘ Fin.cast (by omega))
    exact this

end ContinuousAlternatingMap
