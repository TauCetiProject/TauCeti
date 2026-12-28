/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.BlochGroup.ModifiedBloch.Basic
public import TauCeti.Topology.Compactification.OnePoint.CrossRatio.Projective
import TauCeti.LinearAlgebra.Matrix.Determinant.FinTwo

/-!
# The five-term relation for projective cross-ratios with coincident points

Let `F` be a field, and let `TauCeti.extendedPreBloch F` be the group `ℤ[ℙ¹(F)] / C` of the
projective presentation of the modified Bloch group. For four vectors of `F²` the cross-ratio
`OnePoint.projCrossRatio` is a point of `ℙ¹(F)`, so it has a symbol in `extendedPreBloch F`, also
when some of the four points coincide.

Write `[u, v]` for the determinant with rows `u` and `v`. For vectors `s₀, …, s₄` of `F²` such that
`s₀, s₁, s₂` are pairwise independent and `s₃` and `s₄` are nonzero, the extended five-term element
`TauCeti.projFiveTerm` of the cross-ratios of `(s₀, s₁, s₂, s₃)` and `(s₀, s₁, s₂, s₄)` is the
alternating sum of the cross-ratios of the five faces (`TauCeti.projFiveTerm_projCrossRatio`). So
the alternating sum of the symbols of the faces vanishes, unless `s₃` and `s₄` are both proportional
to `s₁` (`TauCeti.extendedPreBloch.mk_projCrossRatio_fiveTerm`). The points
`s₃` and `s₄` may coincide with each other or with one of the first three points; for five
distinct points the relation already holds in the pre-Bloch group
(`TauCeti.preBlochSymbol_crossRatio_fiveTerm`).

## Main results

* `TauCeti.extendedPreBloch.mk_of_projDiv_swap`: the symbols of `a / b` and `b / a` are opposite.
* `TauCeti.extendedPreBloch.mk_of_projCrossRatio_swap`: exchanging the first two vectors changes
  the sign of the symbol of the cross-ratio.
* `TauCeti.extendedPreBloch.mk_projCrossRatio_fiveTerm`: the five-term relation.

## References

* F. Calegari, S. Garoufalidis and D. Zagier, *Bloch groups, algebraic K-theory, units, and
  Nahm's conjecture*, Ann. Sci. Éc. Norm. Supér. **56** (2023), 383–426, §2.1 (the relations of
  the projective presentation).
* C. Weibel, *The K-book: an introduction to algebraic K-theory*, Graduate Studies in
  Mathematics **145**, AMS, 2013, Chapter VI, proof of Lemma 5.6 (the faces of five points).
-/

public section

open FreeAddCommGroup OnePoint

namespace TauCeti

variable {F : Type*} [Field F]

local notation "⟪" u ", " v "⟫" => Matrix.det (Matrix.of ![u, v])

section FiveTerm

variable {s₀ s₁ s₂ s₃ s₄ : Fin 2 → F}

/-- **The extended five-term element as an alternating sum of faces.** For `s₀, s₁, s₂` pairwise
independent and nonzero `s₃, s₄`, the extended five-term element of the cross-ratios of
`(s₀, s₁, s₂, s₃)` and `(s₀, s₁, s₂, s₄)` is the alternating sum of the cross-ratios of the five
faces of `(s₀, s₁, s₂, s₃, s₄)`. -/
theorem projFiveTerm_projCrossRatio (h01 : ⟪s₀, s₁⟫ ≠ 0) (h20 : ⟪s₂, s₀⟫ ≠ 0)
    (h21 : ⟪s₂, s₁⟫ ≠ 0) (h3 : s₃ ≠ 0) (h4 : s₄ ≠ 0) :
    projFiveTerm (projCrossRatio s₀ s₁ s₂ s₃) (projCrossRatio s₀ s₁ s₂ s₄) =
      of (projCrossRatio s₀ s₁ s₂ s₃) - of (projCrossRatio s₀ s₁ s₂ s₄) +
        of (projCrossRatio s₀ s₁ s₃ s₄) - of (projCrossRatio s₀ s₂ s₃ s₄) +
        of (projCrossRatio s₁ s₂ s₃ s₄) := by
  have swap {u v : Fin 2 → F} (h : ⟪u, v⟫ ≠ 0) : ⟪v, u⟫ ≠ 0 := by
    rwa [Matrix.det_of_swap, neg_ne_zero]
  have hinv {z : Fin 2 → F} (hz : z ≠ 0) :
      (projDiv ((1 : F) : OnePoint F) (projCrossRatio s₀ s₁ s₂ z)).map (fun x : F => 1 - x) =
        projCrossRatio s₂ s₀ s₁ z := by
    rw [one_projDiv_projCrossRatio (by simpa [h20, h21] using Matrix.det_of_ne_zero_or h01 hz),
      map_one_sub_projCrossRatio]
  rw [projFiveTerm_def, hinv h3, hinv h4, map_one_sub_projCrossRatio, map_one_sub_projCrossRatio,
    projDiv_projCrossRatio_projCrossRatio h20 h21 (Matrix.det_of_ne_zero_or h01 h3),
    projDiv_projCrossRatio_projCrossRatio (swap h21) (swap h01) (Matrix.det_of_ne_zero_or h20 h4),
    projDiv_projCrossRatio_projCrossRatio (swap h20) h01 (Matrix.det_of_ne_zero_or h21 h4),
    projCrossRatio_swap_swap s₀ s₂, projCrossRatio_swap_swap s₁ s₂]

namespace extendedPreBloch

/-- **The projective five-term relation with coincident points.** For `s₀, s₁, s₂` pairwise
independent and nonzero `s₃, s₄`, not both proportional to `s₁`, the alternating sum of the symbols
of the cross-ratios of the five faces of `(s₀, s₁, s₂, s₃, s₄)` vanishes in the extended pre-Bloch
group. If `s₃` and `s₄` are both proportional to `s₁`, the sum is `2 • [∞] = [0]`. -/
theorem mk_projCrossRatio_fiveTerm (h01 : ⟪s₀, s₁⟫ ≠ 0) (h20 : ⟪s₂, s₀⟫ ≠ 0)
    (h21 : ⟪s₂, s₁⟫ ≠ 0) (h3 : s₃ ≠ 0) (h4 : s₄ ≠ 0) (h1 : ⟪s₃, s₁⟫ ≠ 0 ∨ ⟪s₄, s₁⟫ ≠ 0) :
    mk F (of (projCrossRatio s₀ s₁ s₂ s₃)) - mk F (of (projCrossRatio s₀ s₁ s₂ s₄)) +
        mk F (of (projCrossRatio s₀ s₁ s₃ s₄)) - mk F (of (projCrossRatio s₀ s₂ s₃ s₄)) +
        mk F (of (projCrossRatio s₁ s₂ s₃ s₄)) = 0 := by
  have h := mk_projFiveTerm_of_ne_infty (X := projCrossRatio s₀ s₁ s₂ s₃)
    (Y := projCrossRatio s₀ s₁ s₂ s₄) (by simpa [projCrossRatio_def,
      coe_projDiv_coe_eq_infty_iff, h20] using h1)
  simpa only [projFiveTerm_projCrossRatio h01 h20 h21 h3 h4, map_add, map_sub] using h

end extendedPreBloch

end FiveTerm

namespace extendedPreBloch

/-- The symbols of `a / b` and `b / a` are opposite, unless both `a` and `b` vanish. -/
theorem mk_of_projDiv_swap {a b : F} (h : a ≠ 0 ∨ b ≠ 0) :
    mk F (of (projDiv (b : OnePoint F) (a : OnePoint F))) =
      -mk F (of (projDiv (a : OnePoint F) (b : OnePoint F))) := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp [h.resolve_right (not_not.2 rfl)]
  rcases eq_or_ne a 0 with rfl | ha
  · simp [hb]
  · rw [coe_projDiv_coe _ ha, coe_projDiv_coe _ hb, ← inv_div, mk_of_coe_inv (div_ne_zero ha hb)]

/-- Exchanging the first two vectors changes the sign of the symbol of the cross-ratio, unless its
numerator and its denominator both vanish. For `u, v` independent and `w, z` independent the
hypothesis is `OnePoint.det_mul_det_ne_zero_or`. -/
theorem mk_of_projCrossRatio_swap {u v w z : Fin 2 → F}
    (h : ⟪z, u⟫ * ⟪w, v⟫ ≠ 0 ∨ ⟪z, v⟫ * ⟪w, u⟫ ≠ 0) :
    mk F (of (projCrossRatio v u w z)) = -mk F (of (projCrossRatio u v w z)) := by
  rw [projCrossRatio_def, projCrossRatio_def, mk_of_projDiv_swap h]

end extendedPreBloch

end TauCeti
