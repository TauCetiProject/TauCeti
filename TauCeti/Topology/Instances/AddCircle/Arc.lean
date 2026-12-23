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
# Closed and open arcs of an additive circle

An interval `[a, b]` of `ℝ` shorter than the period `p` maps injectively to `AddCircle p`, since
the quotient map is injective on `[a, a + p)`. A continuous injection of a compact space into a
Hausdorff space is a closed embedding, so the image of `[a, b]` is a closed arc homeomorphic to
`[a, b]`. It is always compact, and contractible when `a ≤ b`, the interval being convex.

The quotient map is open, so an open interval `(a, b)` of length at most `p` is mapped onto an open
arc by an open embedding. For `b = a + p` this arc is the circle without the point `a`.

## Main results

* `TauCeti.AddCircle.isClosedEmbedding_coe_comp_subtypeVal_Icc`: for `b < a + p`, the map
  `[a, b] → ℝ / pℤ` is a closed embedding.
* `TauCeti.AddCircle.contractibleSpace_range_coe_Icc`: for `a ≤ b < a + p`, the image of `[a, b]`
  in `ℝ / pℤ` is contractible.
* `TauCeti.AddCircle.isOpenEmbedding_coe_comp_subtypeVal_Ioo`: for `b ≤ a + p`, the map
  `(a, b) → ℝ / pℤ` is an open embedding.
* `TauCeti.AddCircle.mem_range_coe_comp_subtypeVal_Ioo_iff`: for `b = a + p` its range consists of
  the points different from `a`.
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

/-- **A closed arc of the circle is contractible**: for `a ≤ b < a + p`, the image of `[a, b]` in
`ℝ / pℤ` is homeomorphic to `[a, b]`, hence contractible. -/
theorem contractibleSpace_range_coe_Icc (hab : a ≤ b) (hbp : b < a + p) :
    ContractibleSpace (range fun x : Icc a b ↦ ((x : ℝ) : AddCircle p)) :=
  have := (convex_Icc a b).contractibleSpace (nonempty_Icc.2 hab)
  (isClosedEmbedding_coe_comp_subtypeVal_Icc hbp).isEmbedding.toHomeomorph.symm.contractibleSpace

/-- **An open interval not longer than the period embeds in the circle**: for `b ≤ a + p`, the map
`(a, b) → ℝ / pℤ` is an open embedding. -/
theorem isOpenEmbedding_coe_comp_subtypeVal_Ioo (hbp : b ≤ a + p) :
    IsOpenEmbedding fun x : Ioo a b ↦ ((x : ℝ) : AddCircle p) :=
  .of_continuous_injective_isOpenMap ((AddCircle.continuous_mk' p).comp continuous_subtypeVal)
    (fun x y hxy ↦ Subtype.ext <| AddCircle.injOn_coe_Ico p a
      ⟨x.property.1.le, x.property.2.trans_le hbp⟩ ⟨y.property.1.le, y.property.2.trans_le hbp⟩ hxy)
    (QuotientAddGroup.isOpenMap_coe.comp isOpen_Ioo.isOpenEmbedding_subtypeVal.isOpenMap)

/-- An open interval `(a, b)` of length the period `p` covers the circle without the point `a`. -/
theorem mem_range_coe_comp_subtypeVal_Ioo_iff [hp : Fact (0 < p)] (hbp : b = a + p)
    {x : AddCircle p} : x ∈ range (fun y : Ioo a b ↦ ((y : ℝ) : AddCircle p)) ↔ x ≠ a := by
  subst hbp
  constructor
  · rintro ⟨y, rfl⟩ h
    exact y.property.1.ne' (AddCircle.injOn_coe_Ico p a ⟨y.property.1.le, y.property.2⟩
      ⟨le_rfl, lt_add_of_pos_right a hp.out⟩ h)
  · intro hx
    obtain ⟨y, hy, rfl⟩ : x ∈ ((↑) : ℝ → AddCircle p) '' Ico a (a + p) :=
      AddCircle.coe_image_Ico_eq p a ▸ mem_univ x
    exact ⟨⟨y, hy.1.lt_of_ne fun h ↦ hx (h ▸ rfl), hy.2⟩, rfl⟩

end TauCeti.AddCircle
