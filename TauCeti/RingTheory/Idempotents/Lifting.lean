/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Divisibility.Basic
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.Data.Set.Function
public import Mathlib.RingTheory.Idempotents
import Mathlib.Tactic.LinearCombination

/-!
# Idempotent lifting along ring homomorphisms

This file provides ring-theoretic criteria for lifting idempotents along a ring homomorphism
`f : R →+* S`.

* `RingHom.surjOn_isIdempotentElem_of_dvd_partition`: if any two elements `a, b : S` admit an
  idempotent `e : R` with `a ∣ f e * b` and `b ∣ (1 - f e) * a`, then every idempotent of `S` is
  the image of an idempotent of `R`.
* `exists_isIdempotentElem_corner_of_ker_isNilpotent`: along a ring homomorphism with nil kernel,
  an idempotent of the image lying in the corner of the image of an idempotent `e` lifts to an
  idempotent in the corner of `e`.

## Provenance

`RingHom.surjOn_isIdempotentElem_of_dvd_partition` is adapted and generalized from
`New.Variety.comapAddMonoidHom_surjective_of_isComparableRing` in
`src/Lib/PadicComparison/Descent/TestCategory.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace RingHom

/-- If a ring homomorphism `f : R →+* S` satisfies that any `a, b : S` admit an idempotent `e : R`
with `a ∣ f e * b` and `b ∣ (1 - f e) * a`, then every idempotent of `S` is the image of an
idempotent of `R`. -/
theorem surjOn_isIdempotentElem_of_dvd_partition {R S : Type*} [Semiring R] [CommRing S]
    (f : R →+* S)
    (h : ∀ a b : S, ∃ e : R, IsIdempotentElem e ∧ a ∣ f e * b ∧ b ∣ (1 - f e) * a) :
    Set.SurjOn f {e | IsIdempotentElem e} {e | IsIdempotentElem e} := by
  intro y (hy : IsIdempotentElem y)
  obtain ⟨e, he, ⟨u, hu⟩, ⟨v, hv⟩⟩ := h y (1 - y)
  have hy_mul := hy.mul_one_sub_self
  have hfe_mul : f e * (1 - y) = 0 := by
    calc f e * (1 - y) = f e * (1 - y) * (1 - y) := by linear_combination f e * hy_mul
      _ = y * (1 - y) * u := by linear_combination (1 - y) * hu
      _ = 0 := by rw [hy_mul, zero_mul]
  have hmul_y : (1 - f e) * y = 0 := by
    calc (1 - f e) * y = (1 - f e) * y * y := by linear_combination -(1 - f e) * hy.eq
      _ = y * (1 - y) * v := by linear_combination y * hv
      _ = 0 := by rw [hy_mul, zero_mul]
  exact ⟨e, he, by linear_combination hfe_mul - hmul_y⟩

end RingHom

section Corner

variable {R S : Type*} [Ring R] [Ring S]

/-- Idempotents in corners lift along ring homomorphisms with nil kernel: if `e : R` is
idempotent and `f` is an idempotent in the image of `φ` with `φ e * f = f = f * φ e`, then `f`
lifts to an idempotent `f'` of `R` with `e * f' = f' = f' * e`. -/
theorem exists_isIdempotentElem_corner_of_ker_isNilpotent (φ : R →+* S)
    (hker : ∀ x ∈ RingHom.ker φ, IsNilpotent x) {e : R} (he : IsIdempotentElem e) {f : S}
    (hf : f ∈ φ.range) (hf' : IsIdempotentElem f) (hef : φ e * f = f) (hfe : f * φ e = f) :
    ∃ f' : R, IsIdempotentElem f' ∧ φ f' = f ∧ e * f' = f' ∧ f' * e = f' := by
  obtain ⟨f', hf'', rfl, h₁, h₂⟩ := exists_isIdempotentElem_mul_eq_zero_of_ker_isNilpotent φ hker
    f hf hf' (1 - e) he.one_sub (by rw [map_sub, map_one, mul_sub, mul_one, hfe, sub_self])
    (by rw [map_sub, map_one, sub_mul, one_mul, hef, sub_self])
  refine ⟨f', hf'', rfl, ?_, ?_⟩
  · rwa [sub_mul, one_mul, sub_eq_zero, eq_comm] at h₂
  · rwa [mul_sub, mul_one, sub_eq_zero, eq_comm] at h₁

end Corner
