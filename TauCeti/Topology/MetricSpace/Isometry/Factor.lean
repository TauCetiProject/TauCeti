/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Isometry

/-!
# Surjections inducing the same distance

A surjection `g : S → X` onto an extended metric space determines `X` up to isometry by the
distances `edist (g s) (g t)` that it induces on `S`: `X` is the metric quotient of `S`, whichever
way it is presented. `Function.Surjective.exists_isometryEquiv_comp_eq` states this as a comparison
of two such surjections. It identifies two constructions of one quotient, for instance two copies
of a space with all distances multiplied by the same factor.
-/

public section

/-- **Uniqueness of the metric quotient.** Two surjections `g` and `h` from one type onto extended
metric spaces that induce the same distances differ by an isometric bijection of the targets. -/
theorem Function.Surjective.exists_isometryEquiv_comp_eq {S X Y : Type*} [EMetricSpace X]
    [EMetricSpace Y] {g : S → X} {h : S → Y} (hg : Function.Surjective g)
    (hh : Function.Surjective h) (hgh : ∀ s t, edist (g s) (g t) = edist (h s) (h t)) :
    ∃ e : X ≃ᵢ Y, e ∘ g = h := by
  have hk : (h ∘ Function.surjInv hg) ∘ g = h := funext fun s ↦ edist_le_zero.1 <| by
    simp only [Function.comp_apply, ← hgh, Function.surjInv_eq hg, edist_self, le_refl]
  have hiso : Isometry (h ∘ Function.surjInv hg) := fun x y ↦ by
    simp only [Function.comp_apply, ← hgh, Function.surjInv_eq hg]
  exact ⟨.mk (.ofBijective _ ⟨hiso.injective, .of_comp (g := g) (by rwa [hk])⟩) hiso, hk⟩
