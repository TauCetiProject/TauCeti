/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.LocalSubring
import Mathlib.RingTheory.Ideal.Nonunits

/-!
# Domination of local subrings of a field, and localizations

Let `K` be a field. Mathlib orders the local subrings of `K` by domination: `S ≤ R` when `S ⊆ R` and
the maximal ideal of `R` meets `S` in the maximal ideal of `S`. Inside a field this can be read on
inverses: an element of `S` whose inverse lies in `R` has its inverse in `S`.

A local subring `R` of `K` containing a subring `A` has a *centre* on `A`, the prime ideal
`𝔭 = m_R ∩ A`, and `R` dominates the localization `A_𝔭 ⊆ K`. A local subring `S ⊇ A` which is in
turn dominated by a localization `A_𝔭` of `A` is equal to it.

## Main results

* `LocalSubring.comap_maximalIdeal_eq_of_le`: a local subring containing `A` and any local subring
  dominating it have the same centre on `A`, in any commutative ring.
* `LocalSubring.le_iff_forall_inv_mem`: domination in terms of inverses.
* `LocalSubring.mem_ofPrime_iff`: `LocalSubring.ofPrime A P` consists of the fractions `a / s` with
  `a s : A` and `s ∉ P`.
* `LocalSubring.ofPrime_comap_maximalIdeal_le`: a local subring dominates the localization of `A` at
  its centre on `A`.
* `LocalSubring.eq_ofPrime_of_le`: a local subring containing `A` and dominated by a localization of
  `A` is that localization.
-/

public section

open IsLocalRing

namespace LocalSubring

/-- If `R` dominates `S` and `S` contains `A`, then `R` and `S` have the same centre on `A`. -/
theorem comap_maximalIdeal_eq_of_le {K : Type*} [CommRing K] {A : Subring K} {R S : LocalSubring K}
    (hle : S ≤ R) (h : A ≤ S.toSubring) :
    (maximalIdeal R.toSubring).comap (Subring.inclusion (h.trans hle.1)) =
      (maximalIdeal S.toSubring).comap (Subring.inclusion h) := by
  have := hle.2
  rw [← maximalIdeal_comap (Subring.inclusion hle.1), Ideal.comap_comap]
  rfl

variable {K : Type*} [Field K] {A : Subring K} {R S : LocalSubring K}

/-- A local subring `R` of a field dominates `S` exactly when `S ⊆ R` and every element of `S`
whose inverse lies in `R` has its inverse in `S`. -/
theorem le_iff_forall_inv_mem :
    S ≤ R ↔ S.toSubring ≤ R.toSubring ∧
      ∀ x ∈ S.toSubring, x⁻¹ ∈ R.toSubring → x⁻¹ ∈ S.toSubring := by
  rw [le_def]
  refine ⟨fun ⟨h, hl⟩ ↦ ⟨h, fun x hx hxR ↦ ?_⟩, fun ⟨h, hinv⟩ ↦ ⟨h, ⟨fun x hx ↦ ?_⟩⟩⟩
  · rcases eq_or_ne x 0 with rfl | h0
    · simp
    · exact Submonoid.inv_mem_of_isUnit
        (hl.map_nonunit ⟨x, hx⟩ (Submonoid.isUnit_iff_and.2 ⟨h0, hxR⟩))
  · obtain ⟨h0, hxR⟩ := Submonoid.isUnit_iff_and.1 hx
    exact Submonoid.isUnit_iff_and.2 ⟨h0, hinv x x.property hxR⟩

/-- The localization of a subring `A` of a field at a prime `P` consists of the fractions `a / s`
with `a s : A` and `s ∉ P`. -/
theorem mem_ofPrime_iff {P : Ideal A} [P.IsPrime] {x : K} :
    x ∈ (ofPrime A P).toSubring ↔ ∃ a s : A, s ∉ P ∧ x = a / s := by
  have hunit {s : A} (hs : s ∉ P) := Submonoid.isUnit_iff_and.1
    (IsLocalization.map_units (ofPrime A P).toSubring (⟨s, hs⟩ : P.primeCompl))
  constructor
  · intro hx
    obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj P.primeCompl (⟨x, hx⟩ : (ofPrime A P).toSubring)
    exact ⟨a, s, s.property, eq_div_of_mul_eq (hunit s.property).1 (congrArg Subtype.val h)⟩
  · rintro ⟨a, s, hs, rfl⟩
    exact div_eq_mul_inv (a : K) s ▸ mul_mem (le_ofPrime A P a.property) (hunit hs).2

/-- A local subring `R` containing `A` dominates the localization of `A` at `m_R ∩ A`. -/
theorem ofPrime_comap_maximalIdeal_le (h : A ≤ R.toSubring) :
    ofPrime A ((maximalIdeal R.toSubring).comap (Subring.inclusion h)) ≤ R := by
  have hinv {s : A} (hs : s ∉ (maximalIdeal R.toSubring).comap (Subring.inclusion h)) :
      (s : K) ≠ 0 ∧ (s : K)⁻¹ ∈ R.toSubring := by
    rw [Ideal.mem_comap, notMem_maximalIdeal] at hs
    exact Submonoid.isUnit_iff_and.1 hs
  rw [le_iff_forall_inv_mem]
  refine ⟨fun x hx ↦ ?_, fun x hx hxR ↦ ?_⟩ <;> obtain ⟨a, s, hs, rfl⟩ := mem_ofPrime_iff.1 hx
  · exact div_eq_mul_inv (a : K) s ▸ mul_mem (h a.property) (hinv hs).2
  · rcases eq_or_ne (a : K) 0 with ha | ha
    · simp [ha]
    refine mem_ofPrime_iff.2 ⟨s, a, ?_, inv_div _ _⟩
    rw [Ideal.mem_comap, notMem_maximalIdeal]
    refine Submonoid.isUnit_iff_and.2 ⟨ha, ?_⟩
    have := mul_mem hxR (hinv hs).2
    rwa [inv_div, div_mul_eq_mul_div, mul_inv_cancel₀ (hinv hs).1, one_div] at this

/-- A local subring of a field that contains `A` and is dominated by the localization of `A` at a
prime is equal to that localization. -/
theorem eq_ofPrime_of_le {P : Ideal A} [P.IsPrime] (hA : A ≤ S.toSubring) (hS : S ≤ ofPrime A P) :
    S = ofPrime A P := by
  refine toSubring_injective (le_antisymm (toSubring_mono hS) fun x hx ↦ ?_)
  obtain ⟨a, s, hs, rfl⟩ := mem_ofPrime_iff.1 hx
  rw [div_eq_mul_inv]
  refine mul_mem (hA a.property) ((le_iff_forall_inv_mem.1 hS).2 _ (hA s.property) ?_)
  exact mem_ofPrime_iff.2 ⟨1, s, hs, by simp⟩

end LocalSubring
