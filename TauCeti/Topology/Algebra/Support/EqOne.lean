/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Support

/-!
# A function equal to one on a topological support

A cutoff `g` equal to `1` on the topological support of `f` is absorbed by `f`: at every point,
either `f` vanishes or `g` equals `1`. This is the pointwise case split behind identities such as
`f • g • u = f • u` for cutoffs, wherever the two factors are separated by other operations.

## Main results

* `TauCeti.eq_zero_or_eq_one_of_forall_eq_one`: if `g = 1` on `tsupport f`, then `f x = 0` or
  `g x = 1` at every point `x`.
-/

public section

namespace TauCeti

/-- If `g` is equal to `1` on the topological support of `f`, then at every point `x` either
`f x = 0` or `g x = 1`. -/
theorem eq_zero_or_eq_one_of_forall_eq_one {X β γ : Type*} [TopologicalSpace X] [Zero β] [One γ]
    {f : X → β} {g : X → γ} (hfg : ∀ x ∈ tsupport f, g x = 1) (x : X) : f x = 0 ∨ g x = 1 :=
  or_iff_not_imp_left.2 fun hx ↦ hfg x (subset_tsupport f hx)

end TauCeti
