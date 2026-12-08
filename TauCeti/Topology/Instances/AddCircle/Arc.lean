/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Analysis.Convex.Contractible

/-!
# Closed arcs of an additive circle

An interval `[a, b]` of `ℝ` shorter than the period `p` maps injectively to `AddCircle p`, since
the quotient map is injective on `[a, a + p)`. A continuous injection of a compact space into a
Hausdorff space is a closed embedding, so the image of `[a, b]` is a closed arc homeomorphic to
`[a, b]`. It is always compact, and contractible when `a ≤ b`, the interval being convex.

## Main results

* `TauCeti.AddCircle.isClosedEmbedding_coe_comp_subtypeVal_Icc`: for `b < a + p`, the map
  `[a, b] → ℝ / pℤ` is a closed embedding.
* `TauCeti.AddCircle.isCompact_range_coe_Icc`: the image of `[a, b]` in `ℝ / pℤ` is compact.
* `TauCeti.AddCircle.contractibleSpace_range_coe_Icc`: for `a ≤ b < a + p`, the image of `[a, b]`
  in `ℝ / pℤ` is contractible.
-/

public section

open Set Topology

namespace TauCeti.AddCircle

variable {p a b : ℝ}

/-- **An interval shorter than the period embeds in the circle**: for `b < a + p`, the map
`[a, b] → ℝ / pℤ` is a closed embedding. -/
theorem isClosedEmbedding_coe_comp_subtypeVal_Icc (hbp : b < a + p) :
    IsClosedEmbedding fun x : Icc a b ↦ ((x : ℝ) : AddCircle p) :=
  ((AddCircle.continuous_mk' p).comp continuous_subtypeVal).isClosedEmbedding fun x y hxy ↦
    Subtype.ext <| AddCircle.injOn_coe_Ico p a ⟨x.property.1, x.property.2.trans_lt hbp⟩
      ⟨y.property.1, y.property.2.trans_lt hbp⟩ hxy

variable (p a b) in
/-- The image of an interval `[a, b]` in `ℝ / pℤ` is compact. -/
theorem isCompact_range_coe_Icc : IsCompact (range fun x : Icc a b ↦ ((x : ℝ) : AddCircle p)) :=
  isCompact_range ((AddCircle.continuous_mk' p).comp continuous_subtypeVal)

/-- **A closed arc of the circle is contractible**: for `a ≤ b < a + p`, the image of `[a, b]` in
`ℝ / pℤ` is homeomorphic to `[a, b]`, hence contractible. -/
theorem contractibleSpace_range_coe_Icc (hab : a ≤ b) (hbp : b < a + p) :
    ContractibleSpace (range fun x : Icc a b ↦ ((x : ℝ) : AddCircle p)) :=
  have := (convex_Icc a b).contractibleSpace (nonempty_Icc.2 hab)
  (isClosedEmbedding_coe_comp_subtypeVal_Icc hbp).isEmbedding.toHomeomorph.symm.contractibleSpace

end TauCeti.AddCircle
