/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Module

/-!
# Linear independence over the image of a ring of fractions

* `RingHom.eq_zero_of_sum_map_mul_eq_zero`: let `F` be the total ring of fractions of a commutative
  ring `A`, and `j : F → L` a ring homomorphism. A finite family in `L` that is left independent
  over the image of `A` is left independent over the image of `F`. This is
  `LinearIndependent.iff_fractionRing` for a module structure given by a ring homomorphism, stated
  without instances on `L`.
-/

public section

/-- Independence over the image of a commutative ring passes to independence over the image of its
total ring of fractions. -/
theorem RingHom.eq_zero_of_sum_map_mul_eq_zero {A F L κ : Type*} [Fintype κ] [CommRing A]
    [CommRing F] [Algebra A F] [IsFractionRing A F] [Ring L] (j : F →+* L) {t : κ → L}
    (ht : ∀ b : κ → A, ∑ k, j (algebraMap A F (b k)) * t k = 0 → b = 0) {a : κ → F}
    (ha : ∑ k, j (a k) * t k = 0) : a = 0 := by
  let := Module.compHom L j
  let := Module.compHom L (j.comp (algebraMap A F))
  -- By the definition of `Module.compHom`, the actions of `a : F` and `b : A` on `L` are the
  -- multiplications by `j a` and by `j (algebraMap A F b)`.
  have hF (a : F) (x : L) : a • x = j a * x := rfl
  have hA (b : A) (x : L) : b • x = j (algebraMap A F b) * x := rfl
  have : IsScalarTower A F L :=
    ⟨fun b a x => by rw [hF, hF, hA, Algebra.smul_def, map_mul, mul_assoc]⟩
  have hli : LinearIndependent A t := Fintype.linearIndependent_iff.2 fun b hb =>
    congrFun (ht b (by simpa only [hA] using hb))
  exact funext (Fintype.linearIndependent_iff.1 ((LinearIndependent.iff_fractionRing A F).1 hli) a
    (by simpa only [hF] using ha))
