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

open Multiset

namespace TauCeti.Langlands

/-- The unramified spectrum of blocks with scalar unitary labels at scale `r`. -/
noncomputable def scalarSatake (r : ℂ) (s : Multiset (Circle × ℕ)) : Multiset ℂ :=
  (isobaricTwists s).map fun p => (p.1 : ℂ) * r ^ p.2

/-- Evaluate the labelled twists at the chosen scale. -/
theorem scalarSatake_def (r : ℂ) (s : Multiset (Circle × ℕ)) :
    scalarSatake r s = (isobaricTwists s).map fun p => (p.1 : ℂ) * r ^ p.2 := by
  rw [scalarSatake]

/-- Each eigenvalue comes from an exponent in the string of some block. -/
@[simp] theorem mem_scalarSatake {r x : ℂ} {s : Multiset (Circle × ℕ)} :
    x ∈ scalarSatake r s ↔
      ∃ (z : Circle) (n : ℕ), (z, n) ∈ s ∧ ∃ k ∈ twistString n, (z : ℂ) * r ^ k = x := by
  simp only [scalarSatake_def, mem_map, Prod.exists, mem_isobaricTwists]
  grind

/-- The empty parameter has empty spectrum. -/
@[simp] theorem scalarSatake_zero (r : ℂ) : scalarSatake r 0 = 0 := by
  simp [scalarSatake_def]

/-- One block contributes its string of powers scaled by its label. -/
@[simp] theorem scalarSatake_singleton (r : ℂ) (p : Circle × ℕ) :
    scalarSatake r {p} = (twistString p.2).map fun k => (p.1 : ℂ) * r ^ k := by
  simp [scalarSatake_def]

/-- Formal sums of blocks give multiset sums of eigenvalues. -/
@[simp] theorem scalarSatake_add (r : ℂ) (s t : Multiset (Circle × ℕ)) :
    scalarSatake r (s + t) = scalarSatake r s + scalarSatake r t := by
  simp [scalarSatake_def]

/-- Inserting a block adds its eigenvalues with multiplicity. -/
@[simp] theorem scalarSatake_cons (r : ℂ) (p : Circle × ℕ) (s : Multiset (Circle × ℕ)) :
    scalarSatake r (p ::ₘ s) =
      (twistString p.2).map (fun k => (p.1 : ℂ) * r ^ k) + scalarSatake r s := by
  simp [scalarSatake_def]

/-- A nonzero scale off the unit circle separates all local blocks. -/
theorem scalarSatake_injective {r : ℂ} (hr : r ≠ 0) (h : ‖r‖ ≠ 1) :
    Function.Injective (scalarSatake r) := by
  refine (Multiset.map_injective (f := fun p : Circle × ℤ => (p.1 : ℂ) * r ^ p.2)
    ?_).comp isobaricTwists_injective
  rintro ⟨z, k⟩ ⟨w, l⟩ he
  dsimp only at he
  obtain rfl : k = l := by
    apply zpow_right_injective₀ (norm_pos_iff.mpr hr) h
    simpa only [norm_mul, Circle.norm_coe, one_mul, norm_zpow] using congrArg norm he
  exact Prod.ext (Subtype.ext (mul_right_cancel₀ (zpow_ne_zero k hr) he)) rfl

/-- At a separating scale equality of spectra is equality of block multisets. -/
@[simp] theorem scalarSatake_inj {r : ℂ} (hr : r ≠ 0) (h : ‖r‖ ≠ 1)
    {s t : Multiset (Circle × ℕ)} :
    scalarSatake r s = scalarSatake r t ↔ s = t :=
  (scalarSatake_injective hr h).eq_iff

/-- Dualizing the labels inverts the spectrum, since each string is symmetric. -/
@[simp] theorem map_inv_scalarSatake (r : ℂ) (s : Multiset (Circle × ℕ)) :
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
