/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Basic

/-!
# Iterates of homotopic self-maps

A homotopy `H` between continuous self-maps `f₀` and `f₁` of a space `X` is a family of self-maps
`f_τ = H (τ, ·)`, `τ ∈ [0, 1]`. Iterating each of them `n` times gives a homotopy
`ContinuousMap.Homotopy.iterate H n` from `f₀^[n]` to `f₁^[n]`, whose map at time `τ` is
`f_τ^[n]`. It is continuous jointly in the time and the point, by induction on `n`.

So if two continuous self-maps `f g : X → X` are homotopic, then so are their iterates `f^[n]` and
`g^[n]`. Homotopy invariants of a self-map, such as the Lefschetz numbers of its iterates, are
therefore invariants of the iterates as well.

## Main definitions

* `ContinuousMap.Homotopy.iterate`: the homotopy `τ ↦ f_τ^[n]` from `f₀^[n]` to `f₁^[n]`.

## Main results

* `ContinuousMap.Homotopic.iterate`: iterates of homotopic self-maps are homotopic.
-/

public section

open Function

namespace ContinuousMap

variable {X : Type*} [TopologicalSpace X]

namespace Homotopy

variable {f₀ f₁ : C(X, X)}

/-- The **`n`-th iterate of a homotopy** `H` of self-maps `f_τ` of `X`: the homotopy `τ ↦ f_τ^[n]`
from `f₀^[n]` to `f₁^[n]`. -/
def iterate (H : f₀.Homotopy f₁) (n : ℕ) :
    (⟨f₀^[n], f₀.continuous.iterate n⟩ : C(X, X)).Homotopy ⟨f₁^[n], f₁.continuous.iterate n⟩ where
  toFun p := (fun z ↦ H (p.1, z))^[n] p.2
  continuous_toFun := by
    induction n with
    | zero => exact continuous_snd
    | succ n ih =>
      simp only [iterate_succ_apply']
      exact H.continuous.comp (continuous_fst.prodMk ih)
  map_zero_left z := by simp
  map_one_left z := by simp

/-- The map of `ContinuousMap.Homotopy.iterate H n` at time `τ` is `f_τ^[n]`. -/
@[simp]
theorem iterate_apply (H : f₀.Homotopy f₁) (n : ℕ) (p : unitInterval × X) :
    H.iterate n p = (fun z ↦ H (p.1, z))^[n] p.2 :=
  (rfl)

end Homotopy

namespace Homotopic

/-- **Iterates of homotopic self-maps are homotopic.** If `f` is homotopic to `g`, then `f^[n]` is
homotopic to `g^[n]` for every `n`. -/
theorem iterate {f g : C(X, X)} (H : f.Homotopic g) (n : ℕ) :
    (⟨f^[n], f.continuous.iterate n⟩ : C(X, X)).Homotopic ⟨g^[n], g.continuous.iterate n⟩ :=
  H.map fun F ↦ F.iterate n

end Homotopic

end ContinuousMap
