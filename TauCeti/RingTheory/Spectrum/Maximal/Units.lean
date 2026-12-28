/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Spectrum.Maximal.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.RingTheory.Ideal.Nonunits

/-!
# Units of a commutative ring with finitely many maximal ideals

An element of a commutative ring is a unit exactly when it lies in no maximal ideal. If there are
only finitely many maximal ideals, that is, if the ring is semilocal, then the Chinese remainder
theorem glues choices made modulo each of them. So units with prescribed properties can be found by
working in one residue field at a time.

## Main results

* `TauCeti.exists_forall_isUnit_add_mul_iff`: over a semilocal commutative ring, a family
  `aᵢ + bᵢ t` consists of units for some `t` if and only if this can be achieved modulo each
  maximal ideal separately.
* `TauCeti.exists_isUnit_and_isUnit_add_iff`: an element of a semilocal commutative ring is a
  difference of two units if and only if it vanishes in every residue field with two elements.
-/

public section

namespace TauCeti

variable {A : Type*} [CommRing A]

/-- **Simultaneous units over a semilocal ring.** In a commutative ring with finitely many maximal
ideals, elements `a i + b i * t` with a common `t` can all be made units as soon as, for each
maximal ideal separately, some `s` keeps them all outside that ideal: the choices are glued by the
Chinese remainder theorem. -/
theorem exists_forall_isUnit_add_mul_iff [Finite (MaximalSpectrum A)] {ι : Type*} {a b : ι → A} :
    (∃ t : A, ∀ i, IsUnit (a i + b i * t)) ↔
      ∀ m : Ideal A, m.IsMaximal → ∃ s : A, ∀ i, a i + b i * s ∉ m := by
  refine ⟨fun ⟨t, ht⟩ m hm ↦ ⟨t, fun i hi ↦ hm.ne_top (m.eq_top_of_isUnit_mem hi (ht i))⟩,
    fun h ↦ ?_⟩
  choose s hs using fun m : MaximalSpectrum A ↦ h m.asIdeal m.isMaximal
  obtain ⟨t, ht⟩ := Ideal.exists_forall_sub_mem_ideal (I := fun m : MaximalSpectrum A ↦ m.asIdeal)
    (fun _ _ hne ↦ MaximalSpectrum.isCoprime_of_ne hne) s
  refine ⟨t, fun i ↦ by_contra fun hu ↦ ?_⟩
  obtain ⟨m, hm, hmem⟩ := exists_max_ideal_of_mem_nonunits hu
  refine hs ⟨m, hm⟩ i ?_
  have heq : a i + b i * s ⟨m, hm⟩ = a i + b i * t - b i * (t - s ⟨m, hm⟩) := by ring
  rw [heq]
  exact m.sub_mem hmem (m.mul_mem_left _ (ht ⟨m, hm⟩))

/-- **Differences of units in a semilocal ring.** An element `c` of a commutative ring with finitely
many maximal ideals is the difference of two units, `u + c` and `u`, if and only if it lies in every
maximal ideal whose residue field has two elements. -/
theorem exists_isUnit_and_isUnit_add_iff [Finite (MaximalSpectrum A)] {c : A} :
    (∃ u : A, IsUnit u ∧ IsUnit (u + c)) ↔
      ∀ m : Ideal A, m.IsMaximal → Nat.card (A ⧸ m) = 2 → c ∈ m := by
  have key := exists_forall_isUnit_add_mul_iff (a := ![0, c]) (b := 1)
  simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.one_apply, one_mul,
    zero_add] at key
  refine (exists_congr fun u ↦ by rw [add_comm u]).trans (key.trans (forall₂_congr fun m hm ↦ ?_))
  -- in the field `A ⧸ m`, some `u ≠ 0` has `c + u ≠ 0`, unless `-c` is the only nonzero element
  simp only [← Ideal.Quotient.eq_zero_iff_mem, map_add]
  rw [← (Ideal.Quotient.mk_surjective (I := m)).exists
    (p := fun x ↦ x ≠ 0 ∧ Ideal.Quotient.mk m c + x ≠ 0), Nat.card_eq_two_iff' 0]
  have : Nontrivial (A ⧸ m) := Ideal.Quotient.nontrivial_iff.mpr hm.ne_top
  generalize Ideal.Quotient.mk m c = d
  refine ⟨fun ⟨x, hx, hxd⟩ ⟨y, _, hy⟩ ↦ ?_, fun h ↦ ?_⟩
  · simpa using (hy _ hxd).trans (hy x hx).symm
  · by_contra! hd
    obtain ⟨y, hy⟩ := exists_ne (0 : A ⧸ m)
    have hd₀ : d ≠ 0 := fun h₀ ↦ hy (by simpa [h₀] using hd y hy)
    exact hd₀ (h ⟨-d, neg_ne_zero.mpr hd₀, fun x hx ↦ eq_neg_of_add_eq_zero_right (hd x hx)⟩)

end TauCeti
