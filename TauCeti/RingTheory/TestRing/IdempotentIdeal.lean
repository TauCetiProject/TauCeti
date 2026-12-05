/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Idempotent-gluing ideals and Zariski openness

In a commutative ring `A` where any two elements become comparable for divisibility after
splitting along an idempotent (`∀ a b, ∃ e, IsIdempotentElem e ∧ a ∣ e * b ∧ b ∣ (1 - e) * a`,
as holds in every test ring, see `TauCeti.IsTestRing.exists_isIdempotentElem_dvd_mul`), any
predicate `P : A → Prop` holding at `0`, upward-closed under divisibility, and gluing across
orthogonal idempotents (`P (e * a)` and `P ((1 - e) * a)` imply `P a`) defines an ideal
`TauCeti.idealOfIdempotentGlue`. A set of primes avoiding an ideal `J` is Zariski open, and equals
`Set.univ` iff `1 ∈ J`.

## Main definitions and results

* `TauCeti.dvd_mul_add_of_dvd_mul`, `TauCeti.dvd_one_sub_mul_add_of_dvd_mul`: divisibility of
  idempotent pieces of a sum.
* `TauCeti.idealOfIdempotentGlue`, `TauCeti.mem_idealOfIdempotentGlue_iff`: the ideal
  `{a : A | P a}` of an idempotent-gluing predicate and its membership characterization.
* `TauCeti.eq_compl_zeroLocus_of_iff_exists_notMem`, `TauCeti.isOpen_of_iff_exists_notMem`,
  `TauCeti.eq_univ_iff_one_mem_of_iff_exists_notMem`: Zariski openness and global detection on
  `PrimeSpectrum A`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`cf8d57980d503952316f62ee86a46790e7d60e8c`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/Cohomology/ProperBaseChange/Theorem.lean` (`New.Variety.map_unitPoints_ι_add_eq_zero`,
`New.Variety.unitVanishingIdeal`, `New.Variety.IsProperOver.isOpen_zero_set_and_eq_zero`).
-/

public section

namespace TauCeti

variable {A : Type*} [CommRing A]

/-! ### Idempotent splitting -/

/-- If `a ∣ e * b`, then `a ∣ e * (a + b)`. -/
theorem dvd_mul_add_of_dvd_mul {a b e : A} (h : a ∣ e * b) : a ∣ e * (a + b) :=
  mul_add e a b ▸ dvd_add (dvd_mul_left a e) h

/-- If `b ∣ (1 - e) * a`, then `b ∣ (1 - e) * (a + b)`. -/
theorem dvd_one_sub_mul_add_of_dvd_mul {a b e : A} (h : b ∣ (1 - e) * a) : b ∣ (1 - e) * (a + b) :=
  mul_add (1 - e) a b ▸ dvd_add h (dvd_mul_left b (1 - e))

/-! ### Ideals from idempotent-gluing predicates and Zariski openness -/

section PrimeSpectrum

variable (J : Ideal A) {z : Set (PrimeSpectrum A)}
  (hz : ∀ 𝔭 : PrimeSpectrum A, 𝔭 ∈ z ↔ ∃ b ∈ J, b ∉ 𝔭.asIdeal)

include hz

/-- A subset of `PrimeSpectrum A` of primes avoiding an ideal `J` is `(zeroLocus J)ᶜ`. -/
theorem eq_compl_zeroLocus_of_iff_exists_notMem : z = (PrimeSpectrum.zeroLocus (J : Set A))ᶜ := by
  ext 𝔭; rw [hz, Set.mem_compl_iff, PrimeSpectrum.mem_zeroLocus, Set.not_subset]
  simp only [SetLike.mem_coe]

/-- A subset of `PrimeSpectrum A` of primes avoiding an ideal `J` is Zariski open. -/
theorem isOpen_of_iff_exists_notMem : IsOpen z :=
  eq_compl_zeroLocus_of_iff_exists_notMem J hz ▸ (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl

/-- A subset of `PrimeSpectrum A` of primes avoiding an ideal `J` is `Set.univ` iff `1 ∈ J`. -/
theorem eq_univ_iff_one_mem_of_iff_exists_notMem : z = Set.univ ↔ (1 : A) ∈ J := by
  rw [eq_compl_zeroLocus_of_iff_exists_notMem J hz, Set.compl_univ_iff,
    PrimeSpectrum.zeroLocus_empty_iff_eq_top, Ideal.eq_top_iff_one]

end PrimeSpectrum

section IdempotentGlue

variable (P : A → Prop) (h0 : P 0) (hdvd : ∀ {a b : A}, a ∣ b → P a → P b)
  (hglue : ∀ {a e : A}, IsIdempotentElem e → P (e * a) → P ((1 - e) * a) → P a)

/-- On an idempotent-comparable commutative ring `A`, a divisibility-closed predicate `P : A → Prop`
holding at `0` that glues across orthogonal idempotents defines an ideal `{a : A | P a}`. -/
def idealOfIdempotentGlue
    (h_comp : ∀ a b : A, ∃ e : A, IsIdempotentElem e ∧ a ∣ e * b ∧ b ∣ (1 - e) * a) : Ideal A where
  carrier := {a : A | P a}
  zero_mem' := h0
  add_mem' {a b} ha hb := by
    obtain ⟨e, he, hab, hba⟩ := h_comp a b
    exact hglue he (hdvd (dvd_mul_add_of_dvd_mul hab) ha)
      (hdvd (dvd_one_sub_mul_add_of_dvd_mul hba) hb)
  smul_mem' r _ ha := hdvd (dvd_mul_left _ r) ha

/-- Membership in `idealOfIdempotentGlue` is the predicate `P`. -/
@[simp] theorem mem_idealOfIdempotentGlue_iff
    {h_comp : ∀ a b : A, ∃ e : A, IsIdempotentElem e ∧ a ∣ e * b ∧ b ∣ (1 - e) * a} {a : A} :
    a ∈ idealOfIdempotentGlue P h0 hdvd hglue h_comp ↔ P a := Iff.rfl

end IdempotentGlue

end TauCeti
