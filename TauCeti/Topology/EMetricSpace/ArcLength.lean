/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Topology.EMetricSpace.ArcLength

/-!
# The length of a segment

The segment `t ↦ AffineMap.lineMap p q t = p + t (q - p)` in a normed affine space has length
`(b - a) · |q - p|` on `[a, b]`.

## Main statements

* `TauCeti.arcLength_lineMap`: the length of the segment `AffineMap.lineMap p q` on `[a, b]`.
-/

open Set
open scoped ENNReal

public section

namespace TauCeti

variable {V P : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V] [PseudoMetricSpace P]
  [NormedAddTorsor V P]

/-- The segment `AffineMap.lineMap p q` has length `(b - a) · |q - p|` on `[a, b]` (and `0` when
`b ≤ a`). -/
@[simp]
theorem arcLength_lineMap (p q : P) (a b : ℝ) :
    arcLength (AffineMap.lineMap p q : ℝ → P) a b = ENNReal.ofReal (b - a) * edist p q := by
  rcases le_total b a with hba | hab
  · simp [arcLength_eq_zero_of_le _ hba, ENNReal.ofReal_of_nonpos (sub_nonpos.2 hba)]
  refine le_antisymm ?_ ?_
  · have := ((lipschitzWith_lineMap (𝕜 := ℝ) p q).lipschitzOnWith (s := univ)).comp_eVariationOn_le
      (g := id) (s := Icc a b) (mapsTo_univ _ _)
    rw [eVariationOn_id_Icc, ← eDist_nnDist] at this
    rw [arcLength, mul_comm]
    exact this
  · have h : edist (AffineMap.lineMap p q a : P) (AffineMap.lineMap p q b) =
        ENNReal.ofReal (b - a) * edist p q := by
      rw [edist_dist, dist_lineMap_lineMap, Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.2 hab), ENNReal.ofReal_mul (sub_nonneg.2 hab), edist_dist]
    exact h ▸ edist_le_arcLength _ hab

end TauCeti
