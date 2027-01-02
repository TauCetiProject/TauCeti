/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.RepresentationTheory.Langlands.Isobaric.Twists

/-!
# Evaluation of labelled isobaric twists

Evaluate each label in the complex numbers and weight it by the corresponding power
of a common scale. Relabelling the blocks commutes with this evaluation.
-/

public section

namespace TauCeti.Langlands

open Multiset

variable {α : Type*}

/-- Evaluate the labels of all blocks by `e` and their doubled exponents at scale `r`. -/
noncomputable def evalIsobaricTwists (e : α → ℂ) (r : ℂ) (s : Multiset (α × ℕ)) :
    Multiset ℂ :=
  (isobaricTwists s).map fun p => e p.1 * r ^ p.2

/-- Each labelled twist contributes one scaled eigenvalue. -/
theorem evalIsobaricTwists_def (e : α → ℂ) (r : ℂ) (s : Multiset (α × ℕ)) :
    evalIsobaricTwists e r s = (isobaricTwists s).map fun p => e p.1 * r ^ p.2 := by
  rw [evalIsobaricTwists]

/-- Each eigenvalue comes from one of the twists of a constituent. -/
@[simp]
theorem mem_evalIsobaricTwists {e : α → ℂ} {r z : ℂ} {s : Multiset (α × ℕ)} :
    z ∈ evalIsobaricTwists e r s ↔ ∃ x k, (∃ n, (x, n) ∈ s ∧ k ∈ twistString n) ∧
      e x * r ^ k = z := by
  simp only [evalIsobaricTwists_def, mem_map, Prod.exists, mem_isobaricTwists]

/-- The number of eigenvalues is the number of twists. -/
@[simp]
theorem card_evalIsobaricTwists (e : α → ℂ) (r : ℂ) (s : Multiset (α × ℕ)) :
    (evalIsobaricTwists e r s).card = (isobaricTwists s).card := by
  rw [evalIsobaricTwists_def, card_map]

/-- The empty parameter has no eigenvalues. -/
@[simp]
theorem evalIsobaricTwists_zero (e : α → ℂ) (r : ℂ) : evalIsobaricTwists e r 0 = 0 := by
  simp [evalIsobaricTwists_def]

/-- A single block scales its twist string by the label value. -/
@[simp]
theorem evalIsobaricTwists_singleton (e : α → ℂ) (r : ℂ) (p : α × ℕ) :
    evalIsobaricTwists e r {p} = (twistString p.2).map fun k => e p.1 * r ^ k := by
  simp [evalIsobaricTwists_def, map_map]

/-- Direct sums concatenate spectra with multiplicities. -/
@[simp]
theorem evalIsobaricTwists_add (e : α → ℂ) (r : ℂ) (s t : Multiset (α × ℕ)) :
    evalIsobaricTwists e r (s + t) = evalIsobaricTwists e r s + evalIsobaricTwists e r t := by
  simp [evalIsobaricTwists_def]

/-- Repeating a direct sum `m` times repeats its spectrum `m` times. -/
@[simp]
theorem evalIsobaricTwists_nsmul (e : α → ℂ) (r : ℂ) (m : ℕ) (s : Multiset (α × ℕ)) :
    evalIsobaricTwists e r (m • s) = m • evalIsobaricTwists e r s :=
  map_nsmul (⟨⟨evalIsobaricTwists e r, evalIsobaricTwists_zero e r⟩,
    evalIsobaricTwists_add e r⟩ : Multiset (α × ℕ) →+ Multiset ℂ) m s

/-- Inserting a block adds its eigenvalues to the spectrum. -/
@[simp]
theorem evalIsobaricTwists_cons (e : α → ℂ) (r : ℂ) (p : α × ℕ)
    (s : Multiset (α × ℕ)) :
    evalIsobaricTwists e r (p ::ₘ s) =
      ((twistString p.2).map fun k => e p.1 * r ^ k) + evalIsobaricTwists e r s := by
  rw [← singleton_add, evalIsobaricTwists_add, evalIsobaricTwists_singleton]

/-- Relabelling the blocks amounts to precomposing their evaluation. -/
theorem evalIsobaricTwists_map {β : Type*} (f : α → β) (e : β → ℂ) (r : ℂ)
    (s : Multiset (α × ℕ)) :
    evalIsobaricTwists e r (s.map (Prod.map f id)) = evalIsobaricTwists (e ∘ f) r s := by
  simp only [evalIsobaricTwists_def, isobaricTwists_def, map_bind, bind_map, map_map,
    Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq]

/-- For labels of norm one on the given blocks, selecting a radius and dividing out
the twist recovers the label values at that doubled exponent, with multiplicity. -/
theorem map_filter_evalIsobaricTwists {e : α → ℂ} {r : ℂ} (hr : r ≠ 0) (hu : ‖r‖ ≠ 1)
    {s : Multiset (α × ℕ)} (he : ∀ p ∈ s, ‖e p.1‖ = 1) (k : ℤ) :
    ((evalIsobaricTwists e r s).filter (fun z => ‖z‖ = ‖r‖ ^ k)).map (· / r ^ k) =
      ((isobaricTwists s).filter (·.2 = k)).map (fun p => e p.1) := by
  classical
  rw [evalIsobaricTwists_def, filter_map, map_map]
  refine Multiset.map_congr (Multiset.filter_congr ?_) ?_
  · intro p hp
    obtain ⟨n, hn, _⟩ := mem_isobaricTwists.mp hp
    simp only [Function.comp_apply, norm_mul, he (p.1, n) hn, one_mul, norm_zpow,
      (zpow_right_injective₀ (norm_pos_iff.mpr hr) hu).eq_iff]
  · intro p hp
    simp only [Function.comp_apply, (mem_filter.mp hp).2,
      mul_div_cancel_right₀ _ (zpow_ne_zero k hr)]

end TauCeti.Langlands
