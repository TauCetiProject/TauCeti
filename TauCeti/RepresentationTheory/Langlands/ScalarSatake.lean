/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import TauCeti.RepresentationTheory.Langlands.IsobaricTwists

/-!
# Recovering scalar Satake blocks

At one unramified place, take the local values of unitary characters as labels.
With `r` the square root of the residue cardinality, a block of dimension `n + 1`
and label `z` contributes the eigenvalues `z * r ^ (n - 2 * j)` for `0 ≤ j ≤ n`.
Their norms recover the doubled exponents. Thus the spectrum recovers the local
blocks with multiplicity, even when several blocks have the same label. This
does not distinguish global characters with identical local values.

See C. P. Mok, *Endoscopic classification of representations of quasi-split
unitary groups*, §2.3, (2.3.6).
-/

public section

namespace TauCeti.Langlands

/-- The unramified spectrum of blocks with scalar unitary labels at scale `r`. -/
noncomputable def scalarSatake (r : ℂ) (s : Multiset (Circle × ℕ)) : Multiset ℂ :=
  (isobaricTwists s).map fun p => (p.1 : ℂ) * r ^ p.2

/-- A nonzero scale off the unit circle separates all local blocks. -/
theorem scalarSatake_injective {r : ℂ} (hr : r ≠ 0) (h : ‖r‖ ≠ 1) :
    Function.Injective (scalarSatake r) := by
  refine (Multiset.map_injective (f := fun p : Circle × ℤ => (p.1 : ℂ) * r ^ p.2)
    ?_).comp isobaricTwists_injective
  rintro ⟨z, k⟩ ⟨w, l⟩ he
  change (z : ℂ) * r ^ k = (w : ℂ) * r ^ l at he
  obtain rfl : k = l := by
    apply zpow_right_injective₀ (norm_pos_iff.mpr hr) h
    simpa only [norm_mul, Circle.norm_coe, one_mul, norm_zpow] using congrArg norm he
  exact Prod.ext (Subtype.ext (mul_right_cancel₀ (zpow_ne_zero k hr) he)) rfl

/-- Dualizing the labels inverts the spectrum, since each string is symmetric. -/
theorem map_inv_scalarSatake (r : ℂ) (s : Multiset (Circle × ℕ)) :
    (scalarSatake r s).map Inv.inv = scalarSatake r (s.map (Prod.map Inv.inv id)) := by
  rw [scalarSatake, scalarSatake, ← map_prodMap_neg_isobaricTwists]
  simp only [Multiset.map_map, Function.comp_def, Prod.map_fst, Prod.map_snd,
    Circle.coe_inv, zpow_neg, mul_inv]

/-- Inversion symmetry of the spectrum detects self-duality of the local blocks. -/
theorem map_inv_scalarSatake_eq_iff {r : ℂ} (hr : r ≠ 0) (h : ‖r‖ ≠ 1)
    (s : Multiset (Circle × ℕ)) :
    (scalarSatake r s).map Inv.inv = scalarSatake r s ↔ s.map (Prod.map Inv.inv id) = s := by
  rw [map_inv_scalarSatake, (scalarSatake_injective hr h).eq_iff]

end TauCeti.Langlands
