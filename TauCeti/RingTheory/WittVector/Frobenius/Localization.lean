/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.WittVector.Frobenius

/-!
# Witt-vector Frobenius on `W(S)[1/p]`

For a commutative ring `S`, the Witt-vector Frobenius endomorphism
`WittVector.frobenius` fixes `p`, so it extends uniquely to a ring endomorphism
`WittVector.frobeniusLocalization p` on `Localization.Away (p : WittVector p S)`.

## Main definitions and results

* `WittVector.frobeniusLocalization`: Witt-vector Frobenius extended to `W(S)[1/p]`.
* `WittVector.frobeniusLocalization_algebraMap`: its value on `algebraMap a` is
  `algebraMap (WittVector.frobenius a)`.
* `WittVector.frobeniusLocalization_invSelf`: it fixes `IsLocalization.Away.invSelf p`.
-/

public section

namespace WittVector

variable (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S]

/-- The Witt-vector Frobenius extended to `W(S)[1/p]`. -/
noncomputable def frobeniusLocalization :
    Localization.Away (p : WittVector p S) →+* Localization.Away (p : WittVector p S) :=
  IsLocalization.map (Localization.Away (p : WittVector p S))
    (WittVector.frobenius (p := p) (R := S))
    (M := Submonoid.powers (p : WittVector p S)) (T := Submonoid.powers (p : WittVector p S))
    (Submonoid.powers_le.mpr (by
      simp only [Submonoid.mem_comap, map_natCast]
      exact Submonoid.mem_powers _))

/-- `frobeniusLocalization` extends `WittVector.frobenius` along `algebraMap`. -/
@[simp]
theorem frobeniusLocalization_algebraMap (a : WittVector p S) :
    frobeniusLocalization p
        (algebraMap (WittVector p S) (Localization.Away (p : WittVector p S)) a) =
      algebraMap (WittVector p S) (Localization.Away (p : WittVector p S))
        (WittVector.frobenius a) := by
  simp [frobeniusLocalization]

/-- `frobeniusLocalization` fixes `1 / p`. -/
@[simp]
theorem frobeniusLocalization_invSelf :
    frobeniusLocalization p
        (IsLocalization.Away.invSelf (S := Localization.Away (p : WittVector p S))
          (p : WittVector p S)) =
      IsLocalization.Away.invSelf (p : WittVector p S) := by
  apply (IsLocalization.Away.algebraMap_isUnit
    (S := Localization.Away (p : WittVector p S)) (p : WittVector p S)).mul_left_cancel
  calc algebraMap (WittVector p S) (Localization.Away (p : WittVector p S)) (p : WittVector p S) *
        frobeniusLocalization p
          (IsLocalization.Away.invSelf (S := Localization.Away (p : WittVector p S))
            (p : WittVector p S))
      = frobeniusLocalization p
          (algebraMap (WittVector p S) (Localization.Away (p : WittVector p S))
              (p : WittVector p S) *
            IsLocalization.Away.invSelf (p : WittVector p S)) := by
        simp
    _ = 1 := by rw [IsLocalization.Away.mul_invSelf, map_one]
    _ = algebraMap (WittVector p S) (Localization.Away (p : WittVector p S)) (p : WittVector p S) *
          IsLocalization.Away.invSelf (p : WittVector p S) :=
        (IsLocalization.Away.mul_invSelf (p : WittVector p S)).symm

end WittVector
