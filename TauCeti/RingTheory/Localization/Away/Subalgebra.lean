/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Regular.SMul
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Subalgebras of a localization away from a natural number

Let `S` be an algebra between `A` and `A[1/n]`. Every element of `S` has a multiple `n ^ k x` in the
image of `A`, so a ring homomorphism from `S` to a ring without `n`-torsion is determined by its
values on `A` (`Subalgebra.ringHom_ext_of_isLocalizationAway`). For the corresponding statement on
the `n`-adic completion of `S` see `Subalgebra.ringHom_ext_adicCompletion_of_isLocalizationAway`.
-/

public section

/-- Let `S` be an algebra between `A` and `A[1/n]`. Ring homomorphisms from `S` to a ring without
`n`-torsion are equal if they agree on `A`. -/
theorem Subalgebra.ringHom_ext_of_isLocalizationAway {A L E : Type*} [CommSemiring A]
    [CommSemiring L] [Algebra A L] [Semiring E] (S : Subalgebra A L) (n : ℕ)
    [IsLocalization.Away (n : A) L] (hn : IsSMulRegular E (n : E)) {f g : S →+* E}
    (h : ∀ a : A, f (algebraMap A S a) = g (algebraMap A S a)) : f = g := by
  refine RingHom.ext fun x ↦ ?_
  obtain ⟨k, a, ha⟩ := IsLocalization.Away.surj (n : A) (x : L)
  have hx : (n : S) ^ k * x = algebraMap A S a := by
    apply Subtype.ext
    have hn' : ((n : S) : L) = (n : L) := map_natCast S.val n
    rw [Subalgebra.coe_mul, Subalgebra.coe_pow, hn', mul_comm, Subalgebra.coe_algebraMap, ← ha,
      map_natCast]
  refine hn.pow k ?_
  simpa only [← hx, map_mul, map_pow, map_natCast, smul_eq_mul] using h a
