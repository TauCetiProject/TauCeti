/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Homotopy.Lifting
public import TauCeti.Topology.Instances.AddCircle.UnitAddTorus
import Mathlib.Analysis.Convex.Contractible
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Module.LocallyConvex
import TauCeti.Topology.Instances.AddCircle.Lift

/-!
# Lifts of maps into the unit torus

A continuous map into the torus `UnitAddTorus κ = (ℝ / ℤ)^κ` from a simply connected, locally
path-connected space lifts to a continuous map into `κ → ℝ`
(`TauCeti.UnitAddTorus.exists_continuous_lift`), and two continuous lifts of the same map on a
preconnected space differ by a constant integer vector
(`TauCeti.UnitAddTorus.exists_forall_eq_add_intCast_of_lift`). Both follow coordinate by
coordinate from the corresponding facts for the circle (`AddCircle.exists_continuousMap_lift`,
`AddCircle.exists_int_forall_eq_add_mul_of_lift`).

Applied to a continuous map `g : UnitAddTorus ι → UnitAddTorus κ`, composed with the reduction
`(ι → ℝ) → UnitAddTorus ι` modulo integer vectors, this gives a continuous lift
`H : (ι → ℝ) → κ → ℝ` with `H y ≡ g y` modulo integer vectors. Translating the argument of `H` by
an integer vector `v` translates its value by an integer vector that does not depend on the point
and is additive in `v`, so it is `C v` for an integer matrix `C`
(`TauCeti.UnitAddTorus.exists_continuous_lift_add_mulVec`). The matrix `C` describes the map
induced by `g` on the fundamental groups `ℤ^ι → ℤ^κ`; for the toral endomorphism of an integer
matrix the linear lift has `C` equal to that matrix.

## Main results

* `TauCeti.UnitAddTorus.exists_continuous_lift`: continuous maps from simply connected, locally
  path-connected spaces into the torus lift to `κ → ℝ`.
* `TauCeti.UnitAddTorus.exists_forall_eq_add_intCast_of_lift`: two continuous lifts of the same
  map on a preconnected space differ by a constant integer vector.
* `TauCeti.UnitAddTorus.exists_matrix_forall_add_intCast_eq`: a continuous map
  `H : (ι → ℝ) → κ → ℝ` that commutes modulo integer vectors with integer translations is affine
  along them, `H (y + v) = H y + C v` for an integer matrix `C`.
* `TauCeti.UnitAddTorus.exists_continuous_lift_add_mulVec`: every continuous map of tori lifts to
  a continuous map `H` with `H (y + v) = H y + C v` for an integer matrix `C`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Proposition 1.33 (the
  lifting criterion).
-/

public section

open Function Matrix

namespace TauCeti.UnitAddTorus

variable {ι κ : Type*}

/-- A continuous map into the torus from a simply connected, locally path-connected space lifts
to a continuous map into `κ → ℝ`. -/
theorem exists_continuous_lift {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] {g : X → UnitAddTorus κ} (hg : Continuous g) :
    ∃ G : X → κ → ℝ, Continuous G ∧ ∀ x, (fun i ↦ (G x i : UnitAddCircle)) = g x := by
  choose G hG using fun i ↦ AddCircle.exists_continuousMap_lift (T := 1)
    ⟨fun x ↦ g x i, (continuous_apply i).comp hg⟩
  exact ⟨fun x i ↦ G i x, continuous_pi fun i ↦ (G i).continuous,
    fun x ↦ funext fun i ↦ hG i x⟩

/-- Two continuous lifts to `κ → ℝ` of the same map into the torus, on a preconnected space,
differ by a constant integer vector. -/
theorem exists_forall_eq_add_intCast_of_lift {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] {F₁ F₂ : X → κ → ℝ} (h₁ : Continuous F₁) (h₂ : Continuous F₂)
    (h : ∀ x, ((fun i ↦ (F₁ x i : UnitAddCircle)) : UnitAddTorus κ) =
      fun i ↦ (F₂ x i : UnitAddCircle)) :
    ∃ m : κ → ℤ, ∀ x, F₁ x = F₂ x + fun i ↦ (m i : ℝ) := by
  choose m hm using fun i ↦ AddCircle.exists_int_forall_eq_add_mul_of_lift (T := 1)
    ((continuous_apply i).comp h₁) ((continuous_apply i).comp h₂) fun x ↦ congr_fun (h x) i
  exact ⟨m, fun x ↦ funext fun i ↦ by simpa using hm i x⟩

/-- A continuous map `H : (ι → ℝ) → κ → ℝ` whose reduction modulo integer vectors is unchanged by
integer translations of the argument is affine along them: there is an integer matrix `C` with
`H (y + v) = H y + C v` for every `y` and every integer vector `v`. -/
theorem exists_matrix_forall_add_intCast_eq [Fintype ι] {H : (ι → ℝ) → κ → ℝ}
    (hH : Continuous H)
    (hper : ∀ (v : ι → ℤ) (y : ι → ℝ), ((fun i ↦ (H (y + fun j ↦ (v j : ℝ)) i : UnitAddCircle)) :
      UnitAddTorus κ) = fun i ↦ (H y i : UnitAddCircle)) :
    ∃ C : Matrix κ ι ℤ, ∀ (y : ι → ℝ) (v : ι → ℤ),
      H (y + fun j ↦ (v j : ℝ)) = H y + fun i ↦ ((C *ᵥ v) i : ℝ) := by
  classical
  -- Each integer translation `v` shifts `H` by a constant integer vector `D v`.
  choose D hD using fun v : ι → ℤ ↦ exists_forall_eq_add_intCast_of_lift
    (hH.comp (continuous_id.add continuous_const)) hH (hper v)
  -- The shift is additive in `v`.
  have hadd (v w : ι → ℤ) : D (v + w) = D v + D w := by
    have hvw : (0 + fun j ↦ ((v + w) j : ℝ)) =
        (0 + fun j ↦ (v j : ℝ)) + fun j ↦ (w j : ℝ) := by
      ext
      simp
    have h := (hD (v + w) 0).symm.trans ((congrArg H hvw).trans
      ((hD w _).trans (congrArg (· + fun i ↦ (D w i : ℝ)) (hD v 0))))
    funext i
    have hi := congr_fun h i
    simp only [Pi.add_apply, add_assoc, add_right_inj] at hi
    exact_mod_cast hi
  let D' : (ι → ℤ) →+ κ → ℤ := AddMonoidHom.mk' D hadd
  refine ⟨LinearMap.toMatrix' D'.toIntLinearMap, fun y v ↦ ?_⟩
  rw [LinearMap.toMatrix'_mulVec]
  exact hD v y

/-- **Lifts of maps of tori.** Every continuous map `g : UnitAddTorus ι → UnitAddTorus κ` lifts to
a continuous map `H : (ι → ℝ) → κ → ℝ`, with `H y` reducing modulo integer vectors to `g` of the
reduction of `y`, and there is an integer matrix `C` with `H (y + v) = H y + C v` for every `y` and
every integer vector `v`. -/
theorem exists_continuous_lift_add_mulVec [Fintype ι]
    {g : UnitAddTorus ι → UnitAddTorus κ} (hg : Continuous g) :
    ∃ (H : (ι → ℝ) → κ → ℝ) (C : Matrix κ ι ℤ), Continuous H ∧
      (∀ y, (fun i ↦ (H y i : UnitAddCircle)) = g fun j ↦ (y j : UnitAddCircle)) ∧
      ∀ (y : ι → ℝ) (v : ι → ℤ), H (y + fun j ↦ (v j : ℝ)) = H y + fun i ↦ ((C *ᵥ v) i : ℝ) := by
  obtain ⟨H, hHc, hH⟩ := exists_continuous_lift (hg.comp isOpenQuotientMap_coe.continuous)
  obtain ⟨C, hC⟩ := exists_matrix_forall_add_intCast_eq hHc fun v y ↦ by
    rw [hH, hH]
    exact congrArg g (coe_eq_coe_iff.2 ⟨v, rfl⟩).symm
  exact ⟨H, C, hHc, hH, hC⟩

end TauCeti.UnitAddTorus
