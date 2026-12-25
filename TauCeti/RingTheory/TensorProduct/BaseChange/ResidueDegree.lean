/-
Copyright (c) 2026 GromovWitten Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GromovWitten Contributors, Codex
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.Noetherian
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.IsTensorProduct
public import TauCeti.RingTheory.Artinian.Finrank
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Residue degrees with multiplicities after field base change

For a finite `F`-algebra `K`, after arbitrary field base change `L / F`, the sum of
residue degrees over `L` of the primes of the pushout `A`, weighted by the lengths of their
local rings, equals the dimension of `K` over `F`. This includes the possibly nonreduced
algebra `K ⊗[F] L`.

This is the coefficient calculation in the equal-dimensional case of flat base change of
proper pushforward of algebraic cycles.

Generalizes Paul-Lez/GromovWitten,
`GromovWitten/Algebra/TensorFieldDecomposition.lean` (Apache 2.0).
-/

public section

namespace TauCeti

variable (F K L A : Type*) [Field F] [CommRing K] [Field L] [CommRing A]
  [Algebra F K] [Algebra F L] [Algebra F A] [Algebra K A] [Algebra L A]
  [IsScalarTower F K A] [IsScalarTower F L A] [Algebra.IsPushout F K L A]

/-- The dimension of a finite algebra is the sum of the residue degrees of its arbitrary
field base change, counted with the lengths of the corresponding local Artinian rings. -/
theorem finrank_eq_finsum_length_mul_finrank_residueField_of_isPushout [Module.Finite F K] :
    Module.finrank F K = ∑ᶠ p : PrimeSpectrum A,
      (Module.length (Localization.AtPrime p.asIdeal)
        (Localization.AtPrime p.asIdeal)).toNat * Module.finrank L p.asIdeal.ResidueField := by
  have : Algebra.IsPushout F L K A := Algebra.IsPushout.symm inferInstance
  have : Module.Finite L A := Module.Finite.equiv (Algebra.IsPushout.equiv F L K A).toLinearEquiv
  rw [← Module.finrank_baseChange (R := L) (S := F) (M' := K),
    (Algebra.IsPushout.equiv F L K A).toLinearEquiv.finrank_eq,
    finrank_eq_finsum_length_mul_finrank_residueField L A]

end TauCeti
