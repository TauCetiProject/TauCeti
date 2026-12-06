/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Basic

/-!
# Iterates of homotopic self-maps

If two continuous self-maps `f g : X → X` are homotopic, then so are their iterates `f^[n]` and
`g^[n]`, by composing the homotopies `n` times. Homotopy invariants of a self-map, such as the
Lefschetz numbers of its iterates, are therefore invariants of the iterates as well.

## Main results

* `ContinuousMap.Homotopic.iterate`: iterates of homotopic self-maps are homotopic.
-/

public section

namespace ContinuousMap.Homotopic

variable {X : Type*} [TopologicalSpace X]

/-- **Iterates of homotopic self-maps are homotopic.** If `f` is homotopic to `g`, then `f^[n]` is
homotopic to `g^[n]` for every `n`. -/
theorem iterate {f g : C(X, X)} (H : f.Homotopic g) (n : ℕ) :
    (⟨f^[n], f.continuous.iterate n⟩ : C(X, X)).Homotopic ⟨g^[n], g.continuous.iterate n⟩ := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    -- Unfold the bundled `(n + 1)`-st iterate as the `n`-th iterate precomposed with the map.
    have hsucc (h : C(X, X)) : (⟨h^[n + 1], h.continuous.iterate (n + 1)⟩ : C(X, X)) =
        (⟨h^[n], h.continuous.iterate n⟩ : C(X, X)).comp h :=
      ext fun x ↦ Function.iterate_succ_apply h n x
    rw [hsucc f, hsucc g]
    exact ih.comp H

end ContinuousMap.Homotopic
