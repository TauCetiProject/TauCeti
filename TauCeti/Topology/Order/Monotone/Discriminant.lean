/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Order.Archimedean

import TauCeti.Topology.Algebra.Order.QuadraticDiscriminant

/-!
# Increments of functions whose rational quadratic combinations are monotone

If `f + 2 q g + q² h` is monotone for every rational `q`, then the increments of `g` are controlled
by those of `f` and `h`: the quadratic polynomial `(f b - f a) + 2 x (g b - g a) + x² (h b - h a)`
is nonnegative for rational `x`, so `TauCeti.sq_le_mul_of_forall_rat_nonneg` applies to it.
Only countably many functions are involved, so the hypothesis can hold almost surely for the paths
of processes.

## Main results

* `TauCeti.sq_sub_le_mul_of_forall_rat_monotone`: `(g b - g a) ^ 2 ≤ (f b - f a) (h b - h a)`.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/SquareIntegrable/KunitaWatanabe.lean` by Rémy Degenne, declaration
`sq_le_mul_of_forall_rat`.
-/

public section

namespace TauCeti

/-- If `f + 2 q g + q² h` is monotone for every rational `q`, then the increments of `g` satisfy
`(g b - g a) ^ 2 ≤ (f b - f a) (h b - h a)`. The functions take values in an Archimedean ordered
field with its order topology, for instance `ℝ`. -/
theorem sq_sub_le_mul_of_forall_rat_monotone {ι K : Type*} [LinearOrder ι] [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K] [TopologicalSpace K] [OrderTopology K]
    {f g h : ι → K}
    (hmono : ∀ q : ℚ, Monotone fun t ↦ f t + 2 * q * g t + q ^ 2 * h t) (a b : ι) :
    (g b - g a) ^ 2 ≤ (f b - f a) * (h b - h a) := by
  wlog hab : a ≤ b generalizing a b
  · linarith [this b a (le_of_not_ge hab)]
  exact sq_le_mul_of_forall_rat_nonneg fun q ↦ by linarith [hmono q hab]

end TauCeti
