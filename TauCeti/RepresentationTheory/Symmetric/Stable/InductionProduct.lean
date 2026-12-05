/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.InductionProduct
public import TauCeti.RepresentationTheory.Symmetric.Stable.FrobeniusCharacteristic

/-!
# Induction and the stable Frobenius characteristic

The stable Frobenius characteristic takes induction from the consecutive block subgroup
`Sₙ × Sₘ ≤ S_(n+m)` to multiplication of symmetric functions. The degreewise statement uses
`stableSymmetricMul`; its image in the direct sum ring `SymmetricFunction ℂ` is ordinary
multiplication. Thus induction products can be computed using identities of symmetric functions,
without choosing an alphabet large enough for each intermediate degree.

The proof projects to `n + m` variables and uses the finite-variable multiplicativity theorem
`TauCeti.frobeniusCharacteristic_inductionProduct`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 7, (7.3)–(7.4).
-/

public section

namespace TauCeti

open Equiv

/-- The stable Frobenius characteristic takes the induction product of class functions to the
product of their homogeneous symmetric functions. -/
@[simp]
theorem stableFrobeniusCharacteristic_inductionProduct {n m : ℕ}
    (f : ClassFunction ℂ (Perm (Fin n))) (g : ClassFunction ℂ (Perm (Fin m))) :
    stableFrobeniusCharacteristic (n + m) (ClassFunction.inductionProduct f g) =
      stableSymmetricMul ℂ n m (stableFrobeniusCharacteristic n f)
        (stableFrobeniusCharacteristic m g) := by
  apply stableSymmetricProj_injective (d := n + m) le_rfl
  apply Subtype.ext
  rw [stableSymmetricProj_stableFrobeniusCharacteristic le_rfl,
    coe_stableSymmetricProj_stableSymmetricMul,
    stableSymmetricProj_stableFrobeniusCharacteristic (Nat.le_add_right n m),
    stableSymmetricProj_stableFrobeniusCharacteristic (Nat.le_add_left m n)]
  exact frobeniusCharacteristic_inductionProduct (by simp) f g

/-- In the ring of symmetric functions, the characteristic of an induction product is the
ordinary product of the two characteristics. -/
theorem of_stableFrobeniusCharacteristic_inductionProduct {n m : ℕ}
    (f : ClassFunction ℂ (Perm (Fin n))) (g : ClassFunction ℂ (Perm (Fin m))) :
    (DirectSum.of _ (n + m)
      (stableFrobeniusCharacteristic (n + m) (ClassFunction.inductionProduct f g)) :
        SymmetricFunction ℂ) =
      DirectSum.of _ n (stableFrobeniusCharacteristic n f) *
        DirectSum.of _ m (stableFrobeniusCharacteristic m g) := by
  rw [DirectSum.of_mul_of, gMul_mul_stableSymmetricSubmodule,
    stableFrobeniusCharacteristic_inductionProduct]

end TauCeti
