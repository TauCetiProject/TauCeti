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
import Mathlib.Tactic.LinearCombination

/-!
# Idempotent lifting along ring homomorphisms

This file provides ring-theoretic criteria for a ring homomorphism `f : R →+* S` to map the
idempotents of `R` onto the idempotents of `S`.

* `RingHom.surjOn_isIdempotentElem_of_dvd_partition`: if any two elements `a, b : S` admit an
  idempotent `e : R` with `a ∣ f e * b` and `b ∣ (1 - f e) * a`, then every idempotent of `S` is
  the image of an idempotent of `R`.

## Provenance

Adapted and generalized from `New.Variety.comapAddMonoidHom_surjective_of_isComparableRing` in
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
  have hy_mul : y * (1 - y) = 0 := by
    linear_combination -hy.eq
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
