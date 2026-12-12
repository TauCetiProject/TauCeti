/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.Constructions

/-!
# Topological support of a product of functions of two variables

The function `(x, y) ↦ χ x * ζ y` on `X × Y` is supported in `tsupport χ ×ˢ tsupport ζ`, and it
has compact support when `χ` and `ζ` do. This is the multiplicative counterpart of
`TauCeti.tsupport_snd_smul_fst_subset`, for instance for space-time test functions `χ(t) ζ(x)`.

## Main results

* `TauCeti.tsupport_fst_mul_snd_subset`: the topological support of `(x, y) ↦ χ x * ζ y` lies in
  `tsupport χ ×ˢ tsupport ζ`.
* `TauCeti.hasCompactSupport_fst_mul_snd`: `(x, y) ↦ χ x * ζ y` has compact support when `χ` and
  `ζ` do.
-/

public section

open Function Set

namespace TauCeti

variable {X Y R : Type*} [TopologicalSpace X] [TopologicalSpace Y] [MulZeroClass R]

/-- The topological support of the product `(x, y) ↦ χ x * ζ y` lies in
`tsupport χ ×ˢ tsupport ζ`. -/
theorem tsupport_fst_mul_snd_subset (χ : X → R) (ζ : Y → R) :
    tsupport (fun p : X × Y ↦ χ p.1 * ζ p.2) ⊆ tsupport χ ×ˢ tsupport ζ :=
  closure_minimal (fun _ hp ↦ ⟨subset_tsupport _ (left_ne_zero_of_mul hp),
    subset_tsupport _ (right_ne_zero_of_mul hp)⟩) ((isClosed_tsupport _).prod (isClosed_tsupport _))

/-- The product `(x, y) ↦ χ x * ζ y` of compactly supported functions has compact support. -/
theorem hasCompactSupport_fst_mul_snd {χ : X → R} {ζ : Y → R} (hχc : HasCompactSupport χ)
    (hζc : HasCompactSupport ζ) : HasCompactSupport (fun p : X × Y ↦ χ p.1 * ζ p.2) :=
  (hχc.prod hζc).of_isClosed_subset (isClosed_tsupport _) (tsupport_fst_mul_snd_subset χ ζ)

end TauCeti
