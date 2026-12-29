/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import TauCeti.RepresentationTheory.Langlands.EvalIsobaricTwists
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

/-- An eigenvalue occurs exactly when a block contributes it at one of its twist exponents. -/
@[simp]
theorem mem_characterSatake {g : G} {r z : ℂ}
    {s : Multiset ((G →* Circle) × ℕ)} :
    z ∈ characterSatake g r s ↔ ∃ χ k, (∃ n, (χ, n) ∈ s ∧ k ∈ twistString n) ∧
      (χ g : ℂ) * r ^ k = z := by
  rw [characterSatake_def, mem_evalIsobaricTwists]

/-- The empty sum has empty spectrum. -/
@[simp]
theorem characterSatake_zero (g : G) (r : ℂ) :
    characterSatake g r 0 = 0 :=
  evalIsobaricTwists_zero (fun χ : (G →* Circle) => (χ g : ℂ)) r

/-- A sum of parameters adds their spectra with multiplicities. -/
@[simp]
theorem characterSatake_add (g : G) (r : ℂ)
    (s t : Multiset ((G →* Circle) × ℕ)) :
    characterSatake g r (s + t) = characterSatake g r s + characterSatake g r t :=
  evalIsobaricTwists_add (fun χ : (G →* Circle) => (χ g : ℂ))
    r s t

/-- A single block contributes its character value times each weight. -/
@[simp]
theorem characterSatake_singleton (g : G) (r : ℂ)
    (p : (G →* Circle) × ℕ) :
    characterSatake g r {p} =
      (twistString p.2).map fun k => (p.1 g : ℂ) * r ^ k :=
  evalIsobaricTwists_singleton (fun χ : (G →* Circle) => (χ g : ℂ))
    r p

/-- Inserting a block adds its weighted character values to the spectrum. -/
@[simp]
theorem characterSatake_cons (g : G) (r : ℂ)
    (p : (G →* Circle) × ℕ) (s : Multiset ((G →* Circle) × ℕ)) :
    characterSatake g r (p ::ₘ s) =
      ((twistString p.2).map fun k => (p.1 g : ℂ) * r ^ k) +
        characterSatake g r s :=
  evalIsobaricTwists_cons (fun χ : (G →* Circle) => (χ g : ℂ))
    r p s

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
  rw [characterSatake_def]
  refine map_filter_evalIsobaricTwists hr hu ?_ k
  exact fun _ _ => Circle.norm_coe _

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
