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
at these places recover the global character blocks. The application to finite Galois
extensions uses Chebotarev.

At a given place different characters may agree. Instead of matching eigenvalues across
places, we take the trace separately at each doubled exponent. Dedekind independence then
recovers the characters occurring there, including their multiplicities.
-/

public section

namespace TauCeti.Langlands

open Multiset

section Evaluation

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

end Evaluation

variable {G : Type*} [MulOneClass G]

/-- Eigenvalues of the isobaric sum at Frobenius image `g`, with `r` the square root of
the residue cardinality. The natural number in each block is its dimension minus one. -/
noncomputable def characterSatake (g : G) (r : ℂ) (s : Multiset ((G →* Circle) × ℕ)) :
    Multiset ℂ :=
  evalIsobaricTwists (fun χ => (χ g : ℂ)) r s

/-- Specialize twist evaluation to the Frobenius image. -/
theorem characterSatake_def (g : G) (r : ℂ) (s : Multiset ((G →* Circle) × ℕ)) :
    characterSatake g r s = evalIsobaricTwists (fun χ => (χ g : ℂ)) r s := by
  rw [characterSatake]

/-- The spectrum depends only on the conjugacy class of the Frobenius representative. -/
theorem characterSatake_eq_of_isConj {M : Type*} [Monoid M] {g h : M} (hc : IsConj g h)
    (r : ℂ) (s : Multiset ((M →* Circle) × ℕ)) :
    characterSatake g r s = characterSatake h r s := by
  rw [characterSatake_def, characterSatake_def, evalIsobaricTwists_def,
    evalIsobaricTwists_def]
  apply Multiset.map_congr rfl
  intro p _
  rw [isConj_iff_eq.mp (p.1.map_isConj hc)]

/-- Selecting one radius and dividing out the common twist gives the character values at
that doubled exponent, with multiplicity. -/
theorem map_filter_characterSatake (g : G) {r : ℂ} (hr : r ≠ 0) (hu : ‖r‖ ≠ 1)
    (s : Multiset ((G →* Circle) × ℕ)) (k : ℤ) :
    ((characterSatake g r s).filter (fun z => ‖z‖ = ‖r‖ ^ k)).map (· / r ^ k) =
      ((isobaricTwists s).filter (·.2 = k)).map (fun p => (p.1 g : ℂ)) := by
  classical
  simp only [characterSatake_def, evalIsobaricTwists_def, filter_map, Function.comp_def, norm_mul, Circle.norm_coe,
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
    (fun χ : G →* Circle => Circle.coeHom.comp χ)
    (fun _ _ he => (MonoidHom.cancel_left Circle.coe_injective).mp he)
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
