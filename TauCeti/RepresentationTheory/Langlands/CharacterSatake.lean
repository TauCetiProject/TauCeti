/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import TauCeti.RepresentationTheory.Langlands.IsobaricTwists
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import TauCeti.LinearAlgebra.LinearIndependent.Multiset

/-!
# Recovering character blocks from Satake classes

Consider the degree-one cuspidal case of Mok, *Endoscopic classification of representations
of quasi-split unitary groups*, §2.3, (2.3.6). Suppose the characters factor through a common
quotient and every element occurs as a Frobenius outside the exceptional places. The spectra
at these places recover the global character blocks. We take this coverage as input.

At a given place different characters may agree. Instead of matching eigenvalues across
places, we take the trace separately at each doubled exponent. Dedekind independence then
recovers the characters occurring there, including their multiplicities.
-/

public section

namespace TauCeti.Langlands

open Multiset

variable {G : Type*} [MulOneClass G]

/-- Eigenvalues of the isobaric sum at Frobenius image `g`, with `r` the square root of
the residue cardinality. The natural number in each block is its dimension minus one. -/
noncomputable def characterSatake (g : G) (r : ℂ) (s : Multiset ((G →* Circle) × ℕ)) :
    Multiset ℂ :=
  (isobaricTwists s).map fun p => (p.1 g : ℂ) * r ^ p.2

/-- Selecting one radius and dividing out the common twist gives the character values at
that doubled exponent, with multiplicity. -/
theorem map_filter_characterSatake (g : G) {r : ℂ} (hr : r ≠ 0) (hu : ‖r‖ ≠ 1)
    (s : Multiset ((G →* Circle) × ℕ)) (k : ℤ) :
    ((characterSatake g r s).filter (fun z => ‖z‖ = ‖r‖ ^ k)).map (· / r ^ k) =
      ((isobaricTwists s).filter (·.2 = k)).map (fun p => (p.1 g : ℂ)) := by
  classical
  simp only [characterSatake, filter_map, Function.comp_def, norm_mul, Circle.norm_coe,
    one_mul, norm_zpow, (zpow_right_injective₀ (norm_pos_iff.mpr hr) hu).eq_iff, map_map]
  apply Multiset.map_congr rfl
  intro p hp
  rw [(mem_filter.mp hp).2, mul_div_cancel_right₀ _ (zpow_ne_zero k hr)]

/-- Equality of Satake classes at places covering the character quotient determines all
blocks. Each element can use a different scale, so it suffices to have one unexceptional
place above each element. -/
theorem eq_of_characterSatake_eq {s t : Multiset ((G →* Circle) × ℕ)}
    (h : ∀ g : G, ∃ r : ℂ, r ≠ 0 ∧ ‖r‖ ≠ 1 ∧ characterSatake g r s = characterSatake g r t) :
    s = t := by
  classical
  have hi := (linearIndependent_monoidHom G ℂ).comp
    (fun χ : G →* Circle => Circle.coeHom.comp χ) (by
      intro χ ψ he
      exact MonoidHom.ext fun g => Subtype.ext (DFunLike.congr_fun he g))
  apply isobaricTwists_injective
  ext ⟨χ, k⟩
  rw [← count_map_fst_filter_snd_eq, ← count_map_fst_filter_snd_eq]
  congr 1
  apply hi.injective_multiset_map_sum
  funext g
  obtain ⟨r, hr, hu, he⟩ := h g
  simp only [Pi.multiset_sum_apply, map_map]
  apply congrArg Multiset.sum
  refine (map_filter_characterSatake g hr hu s k).symm.trans ?_
  rw [he]
  exact map_filter_characterSatake g hr hu t k

end TauCeti.Langlands
