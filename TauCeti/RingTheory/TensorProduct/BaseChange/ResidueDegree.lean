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
import TauCeti.RingTheory.Length

/-!
# Residue degrees with multiplicities after field base change

For a finite field extension `K / F`, after arbitrary field base change `L / F`, the sum of
residue degrees over `L` of the primes of the pushout `A`, weighted by the lengths of their
local rings, equals the original degree of `K / F`. This includes the possibly nonreduced
algebra `K ⊗[F] L`.

This is the coefficient calculation in the equal-dimensional case of flat base change of
proper pushforward of algebraic cycles.

Generalizes Paul-Lez/GromovWitten,
`GromovWitten/Algebra/TensorFieldDecomposition.lean` (Apache 2.0).
-/

public section

namespace TauCeti

variable (F K L A : Type*) [Field F] [Field K] [Field L] [CommRing A]
  [Algebra F K] [Algebra F L] [Algebra F A] [Algebra K A] [Algebra L A]
  [IsScalarTower F K A] [IsScalarTower F L A] [Algebra.IsPushout F K L A]

/-- The degree of a finite field extension is the sum of the residue degrees of its arbitrary
field base change, counted with the lengths of the corresponding local Artinian rings. -/
theorem finrank_eq_finsum_length_mul_finrank_residueField_of_isPushout [Module.Finite F K] :
    Module.finrank F K = ∑ᶠ p : PrimeSpectrum A,
      (Module.length (Localization.AtPrime p.asIdeal)
        (Localization.AtPrime p.asIdeal)).toNat * Module.finrank L p.asIdeal.ResidueField := by
  classical
  have : Algebra.IsPushout F L K A := Algebra.IsPushout.symm inferInstance
  have : Module.Finite L A := Module.Finite.equiv (Algebra.IsPushout.equiv F L K A).toLinearEquiv
  have : IsArtinianRing A := IsArtinianRing.of_finite L A
  let := Fintype.ofFinite (PrimeSpectrum A)
  rw [← Module.finrank_baseChange (R := L) (S := F) (M' := K),
    (Algebra.IsPushout.equiv F L K A).toLinearEquiv.finrank_eq,
    IsArtinianRing.finrank_eq_sum_primeSpectrum A L, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  exact finrank_eq_length_mul_finrank_residueField L (Localization.AtPrime p.asIdeal)
    (Localization.AtPrime p.asIdeal)

end TauCeti
