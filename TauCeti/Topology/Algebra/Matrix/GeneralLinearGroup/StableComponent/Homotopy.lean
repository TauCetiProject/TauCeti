/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Homotopy.Basic
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.StableComponent.Basic
public import TauCeti.Topology.ContinuousMap.Algebra

/-!
# Homotopy invariance of the stable component group of continuous functions

Let `f₀, f₁ : Y → Z` be homotopic maps and let `u` be an invertible matrix of continuous functions
on `Z` with values in a topological ring `R`. A homotopy from `f₀` to `f₁` gives a path of
invertible matrices of functions on `Y` from `u ∘ f₀` to `u ∘ f₁`
(`ContinuousMap.Homotopic.joined_map_compRightAlgHom`). So these two matrices have the same class in
the stable component group of `C(Y, R)`
(`TauCeti.StableComponentGroup.mk_map_compRightAlgHom_eq_of_homotopic`). In particular `u ∘ f` has
trivial class if `f` is homotopic to a constant map and the stable component group of `R` is
trivial, for instance for `R = ℂ`
(`TauCeti.StableComponentGroup.mk_map_compRightAlgHom_eq_one_of_nullhomotopic`).

## References

* M. Rørdam, F. Larsen and N. Laustsen, *An Introduction to K-Theory for C⋆-Algebras*,
  Cambridge University Press (2000), Proposition 8.2.2 (homotopy invariance of `K₁`).
-/

public section

open Matrix

variable {R 𝕜 Y Z : Type*} [CommSemiring 𝕜] [Ring R] [TopologicalSpace R] [IsTopologicalRing R]
  [Algebra 𝕜 R] [TopologicalSpace Y] [TopologicalSpace Z] {f₀ f₁ f : C(Y, Z)}

/-- Composing an invertible matrix of functions with homotopic maps gives matrices joined by a path
of invertible matrices. -/
theorem ContinuousMap.Homotopic.joined_map_compRightAlgHom {n : Type*} [Fintype n] [DecidableEq n]
    (h : f₀.Homotopic f₁) (u : GL n C(Z, R)) :
    Joined (Units.map (compRightAlgHom 𝕜 R f₀).toRingHom.mapMatrix.toMonoidHom u)
      (Units.map (compRightAlgHom 𝕜 R f₁).toRingHom.mapMatrix.toMonoidHom u) := by
  obtain ⟨H⟩ := h
  have hc (M : Matrix n n C(Z, R)) : Continuous fun t : unitInterval ↦
      M.map fun a ↦ a.comp (H.curry t) :=
    continuous_matrix fun i j ↦ (continuous_postcomp (M i j)).comp H.curry.continuous
  exact ⟨⟨⟨fun t ↦ Units.map (compRightAlgHom 𝕜 R (H.curry t)).toRingHom.mapMatrix.toMonoidHom u,
    Units.continuous_iff.2 ⟨(hc u.val).congr fun t ↦ by ext; simp,
      (hc u⁻¹.val).congr fun t ↦ by ext; simp⟩⟩,
    by ext; simp, by ext; simp⟩⟩

namespace TauCeti.StableComponentGroup

variable {n : ℕ}

/-- Composing an invertible matrix of functions with homotopic maps gives matrices with the same
class in the stable component group. -/
theorem mk_map_compRightAlgHom_eq_of_homotopic (h : f₀.Homotopic f₁) (u : GL (Fin n) C(Z, R)) :
    mk _ n (Units.map (ContinuousMap.compRightAlgHom 𝕜 R f₀).toRingHom.mapMatrix.toMonoidHom u) =
      mk _ n (Units.map (ContinuousMap.compRightAlgHom 𝕜 R f₁).toRingHom.mapMatrix.toMonoidHom u) :=
  mk_eq_mk_of_joined (h.joined_map_compRightAlgHom u)

/-- If the stable component group of `R` is trivial, for instance for `R = ℂ`, then composing an
invertible matrix of functions with a nullhomotopic map gives a matrix with trivial class. -/
theorem mk_map_compRightAlgHom_eq_one_of_nullhomotopic [Subsingleton (StableComponentGroup R)]
    (hf : f.Nullhomotopic) (u : GL (Fin n) C(Z, R)) :
    mk _ n
      (Units.map (ContinuousMap.compRightAlgHom 𝕜 R f).toRingHom.mapMatrix.toMonoidHom u) = 1 := by
  obtain ⟨z, h⟩ := hf
  -- The composite with the constant map at `z` comes from the matrix `u z` over `R`.
  let c : R →+* C(Y, R) := ContinuousMap.constRingHom Y R
  let v : GL (Fin n) R := Units.map (FunLike.evalRingHom C(Z, R) z).mapMatrix.toMonoidHom u
  have hv : Units.map
      (ContinuousMap.compRightAlgHom 𝕜 R (.const Y z)).toRingHom.mapMatrix.toMonoidHom u =
        Units.map c.mapMatrix.toMonoidHom v := by
    ext; simp [c, v]
  rw [mk_map_compRightAlgHom_eq_of_homotopic h, hv]
  refine (map_mk c ContinuousMap.continuous_constRingHom n v).symm.trans ?_
  rw [Subsingleton.elim (mk R n v) 1, map_one]

end TauCeti.StableComponentGroup
