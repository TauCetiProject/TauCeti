/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Algebra.AddCircle

/-!
# Closed arcs of an additive circle

An interval `[a, b]` of `ℝ` shorter than the period `p` maps injectively to `AddCircle p`, since
the quotient map is injective on `[a, a + p)`. A continuous injection of a compact space into a
Hausdorff space is a closed embedding, so the image of `[a, b]` is a closed arc homeomorphic to
`[a, b]`. It is always compact, and contractible when `a ≤ b`, the interval being convex.

Two closed arcs with the same ends can meet only there: for `0 ≤ p` in a linearly ordered field, the
two half-circles from `0` to its antipode `p / 2`, the images of `[0, p / 2]` under `s ↦ s` and
`s ↦ -s`, meet only at `0` and `p / 2`.

## Main results

* `TauCeti.AddCircle.isClosedEmbedding_coe_comp_subtypeVal_Icc`: for `b < a + p`, the map
  `[a, b] → ℝ / pℤ` is a closed embedding.
* `TauCeti.AddCircle.contractibleSpace_range_coe_Icc`: for `a ≤ b < a + p`, the image of `[a, b]`
  in `ℝ / pℤ` is contractible.
* `AddCircle.image_Icc_inter_image_neg_Icc`: the two half-circles from `0` to its antipode meet
  only at their ends.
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

end TauCeti.AddCircle

/-- The two half-circles from `0` to its antipode meet only in these two points. For `p = 0` they
are both reduced to the point `0`. -/
theorem AddCircle.image_Icc_inter_image_neg_Icc {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {p : 𝕜} (hp : 0 ≤ p) :
    (fun s : 𝕜 => (s : AddCircle p)) '' Icc 0 (p / 2) ∩
      (fun s : 𝕜 => -(s : AddCircle p)) '' Icc 0 (p / 2) = {0, ((p / 2 : 𝕜) : AddCircle p)} := by
  have h0 : (0 : 𝕜) ∈ Icc 0 (p / 2) := left_mem_Icc.2 (by positivity)
  have h1 : p / 2 ∈ Icc 0 (p / 2) := right_mem_Icc.2 (by positivity)
  have hneg : -((p / 2 : 𝕜) : AddCircle p) = (p / 2 : 𝕜) := by
    rw [← coe_neg, coe_neg_period_div_two]
  refine Subset.antisymm ?_ (pair_subset ⟨⟨0, h0, by simp⟩, 0, h0, by simp⟩
    ⟨⟨_, h1, rfl⟩, _, h1, hneg⟩)
  rintro _ ⟨⟨s, hs, rfl⟩, t, ht, hst⟩
  have hts : ((t + s : 𝕜) : AddCircle p) = (0 : 𝕜) := by
    rw [coe_add, coe_zero, ← neg_eq_iff_add_eq_zero]
    exact hst
  -- `t + s` lies in `[0, p]` and vanishes on the circle, so it is `0` or `p`
  rcases (add_le_add ht.2 hs.2).lt_or_eq with h | h
  · have hts' : t + s = 0 := eq_of_coe_eq_of_abs_sub_lt hts <| by
      rwa [sub_zero, abs_of_nonneg (add_nonneg ht.1 hs.1), ← add_halves p]
    have hs' : s = 0 := by grind
    simp [hs']
  · have hs' : s = p / 2 := by grind
    simp [hs']
