/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.Sets.Opens
import TauCeti.Topology.Discrete

/-!
# The points of a homotopy that are not fixed points of another label

Let `Φ` be a homotopy of self-maps of a space `X` with closed fixed set
`{(t, x) | Φ (t, x) = x}`, and let `ℓ` be a function on `[0, 1] × X` with values in a discrete
space, continuous on that fixed set. For a label `g` and a time `t`, the points `x` that are
fixed points of `Φ (t, ·)` only if `ℓ (t, x) = g` form an open set
(`ContinuousMap.Homotopy.labelOpens`). Its fixed points of `Φ (t, ·)` are exactly those of label
`g` (`ContinuousMap.Homotopy.mem_labelOpens_iff`), so it isolates the fixed points of label `g`
from those of the other labels, as in the labelled homotopy invariance of fixed-point counts
`TauCeti.sum_fixedPointSign_eq_of_homotopy`.

## Main results

* `ContinuousMap.Homotopy.labelOpens`: at time `t`, the open set of the points that are not fixed
  points of `Φ (t, ·)` of a label other than `g`.
* `ContinuousMap.Homotopy.mem_labelOpens`: membership in `ContinuousMap.Homotopy.labelOpens`.
* `ContinuousMap.Homotopy.mem_labelOpens_iff`: a fixed point of `Φ (t, ·)` lies in that open set
  exactly when its label is `g`.
-/

public section

open TopologicalSpace

namespace ContinuousMap.Homotopy

variable {X : Type*} [TopologicalSpace X] {F₀ F₁ : C(X, X)} (Φ : F₀.Homotopy F₁)
  (hF : IsClosed {p : unitInterval × X | Φ p = p.2}) {G : Type*} [TopologicalSpace G]
  [DiscreteTopology G] {ℓ : unitInterval × X → G} (hℓ : ContinuousOn ℓ {p | Φ p = p.2}) (g : G)

/-- **The points that are not fixed points of another label.** Let `ℓ` be a function on
`[0, 1] × X` with values in a discrete space, continuous on the closed fixed set
`{(t, x) | Φ (t, x) = x}` of a homotopy `Φ` of self-maps of `X`. At time `t`, this is the open set
of the points `x` such that `x` is a fixed point of `Φ (t, ·)` only if `ℓ (t, x) = g`. -/
def labelOpens (t : unitInterval) : Opens X :=
  ⟨{x | Φ (t, x) = x → ℓ (t, x) = g},
    (hℓ.isOpen_setOf_mem_imp_eq hF g).preimage (Continuous.prodMk_right t)⟩

/-- A point `x` lies in `Φ.labelOpens hF hℓ g t` exactly when it is a fixed point of `Φ (t, ·)`
only if its label `ℓ (t, x)` is `g`. -/
@[simp]
theorem mem_labelOpens {t : unitInterval} {x : X} :
    x ∈ Φ.labelOpens hF hℓ g t ↔ (Φ (t, x) = x → ℓ (t, x) = g) :=
  Iff.rfl

/-- A fixed point of `Φ (t, ·)` lies in `Φ.labelOpens hF hℓ g t` exactly when its label is `g`. -/
theorem mem_labelOpens_iff {t : unitInterval} {x : X} (hx : Φ (t, x) = x) :
    x ∈ Φ.labelOpens hF hℓ g t ↔ ℓ (t, x) = g :=
  (Φ.mem_labelOpens hF hℓ g).trans (imp_iff_right hx)

end ContinuousMap.Homotopy
