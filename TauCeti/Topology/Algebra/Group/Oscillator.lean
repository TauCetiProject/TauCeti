/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homeomorph.TransferInstance
public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.GroupTheory.SpecificGroups.Oscillator
import Mathlib.Analysis.Convex.Contractible

/-!
# The topology of the oscillator group

The oscillator group `TauCeti.Oscillator`, with elements `(w, α, δ)` for a complex displacement
`w`, a real angle `α` and a real central coordinate `δ`, carries the product topology of
`ℂ × ℝ × ℝ`. The group law

`(w₁, α₁, δ₁) (w₂, α₂, δ₂) = (w₁ + e^{-iα₁} w₂, α₁ + α₂, δ₁ + δ₂ - Im (conj w₁ e^{-iα₁} w₂) / 4)`

is continuous in these coordinates, so this is a locally compact topological group, homeomorphic to
`ℝ⁴`.

## Main definitions

* `TauCeti.Oscillator.equivProd`, `TauCeti.Oscillator.homeomorphProd`: the coordinates
  `(w, α, δ)`, as an equivalence and as a homeomorphism with `ℂ × ℝ × ℝ`.

## Main results

* `TauCeti.Oscillator.continuous_iff`: a map into the oscillator group is continuous exactly when
  its three coordinates are.
* The instances `IsTopologicalGroup`, `LocallyCompactSpace`, `SecondCountableTopology`, `T2Space`
  and `ContractibleSpace` on `TauCeti.Oscillator`.
-/

public section

namespace TauCeti.Oscillator

/-- The coordinates `(w, α, δ)` of the oscillator group. -/
def equivProd : Oscillator ≃ ℂ × ℝ × ℝ where
  toFun g := (g.w, g.angle, g.delta)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem equivProd_apply (g : Oscillator) : equivProd g = (g.w, g.angle, g.delta) := (rfl)

@[simp]
theorem equivProd_symm_apply (p : ℂ × ℝ × ℝ) : equivProd.symm p = ⟨p.1, p.2.1, p.2.2⟩ := (rfl)

/-- The topology of the oscillator group: the product topology of `ℂ × ℝ × ℝ`, pulled back along
the coordinates. -/
noncomputable instance : TopologicalSpace Oscillator :=
  equivProd.topologicalSpace

/-- The coordinates `(w, α, δ)` as a homeomorphism. -/
noncomputable def homeomorphProd : Oscillator ≃ₜ ℂ × ℝ × ℝ :=
  equivProd.homeomorph

@[simp]
theorem homeomorphProd_apply (g : Oscillator) : homeomorphProd g = (g.w, g.angle, g.delta) :=
  equivProd_apply g

@[simp]
theorem homeomorphProd_symm_apply (p : ℂ × ℝ × ℝ) : homeomorphProd.symm p = ⟨p.1, p.2.1, p.2.2⟩ :=
  equivProd_symm_apply p

/-- A map into the oscillator group is continuous exactly when its three coordinates are. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → Oscillator} :
    Continuous f ↔ Continuous (fun x ↦ (f x).w) ∧ Continuous (fun x ↦ (f x).angle) ∧
      Continuous (fun x ↦ (f x).delta) := by
  simp only [← homeomorphProd.comp_continuous_iff, Function.comp_def, homeomorphProd_apply,
    continuous_prodMk]

/-- The displacement is continuous. -/
@[continuity, fun_prop]
theorem continuous_w : Continuous w :=
  (continuous_iff.1 continuous_id).1

/-- The angle is continuous. -/
@[continuity, fun_prop]
theorem continuous_angle : Continuous angle :=
  (continuous_iff.1 continuous_id).2.1

/-- The central coordinate is continuous. -/
@[continuity, fun_prop]
theorem continuous_delta : Continuous delta :=
  (continuous_iff.1 continuous_id).2.2

instance : LocallyCompactSpace Oscillator :=
  homeomorphProd.isClosedEmbedding.locallyCompactSpace

instance : SecondCountableTopology Oscillator :=
  homeomorphProd.secondCountableTopology

instance : T2Space Oscillator :=
  homeomorphProd.symm.t2Space

instance : ContractibleSpace Oscillator :=
  homeomorphProd.contractibleSpace

/-- The oscillator group is a topological group. -/
instance : IsTopologicalGroup Oscillator where
  continuous_mul := continuous_iff.2 ⟨by simp only [mul_w]; fun_prop,
    by simp only [mul_angle]; fun_prop, by simp only [mul_delta]; fun_prop⟩
  continuous_inv := continuous_iff.2 ⟨by simp only [inv_w]; fun_prop,
    by simp only [inv_angle]; fun_prop, by simp only [inv_delta]; fun_prop⟩

end TauCeti.Oscillator
