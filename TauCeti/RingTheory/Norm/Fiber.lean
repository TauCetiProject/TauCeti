/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LocalRing.ResidueField.Fiber.Length
public import TauCeti.RingTheory.Norm.FiniteAlgebra
public import TauCeti.RingTheory.Norm.Projective

/-!
# Specialization of norms in affine fibres

The norm in a finite affine fibre is a product of the norms in the residue fields of the
primes over the base point, weighted by their ramification indices, which are the lengths of the
local rings of the fibre. For a finite projective algebra, this is the specialization of the norm
in the base ring.

The specialization formula adapts AxiomMath/Mordell at revision
`5678849972bbad0fb58362c61b553f413a33c86a`,
`Mordell/AlgebraicGeometry/Norm/FibreValues.lean`, lines 251–299 (Apache 2.0).
-/

public section

open scoped TensorProduct

namespace Ideal

open PrimeSpectrum (primesOverOrderIsoFiber)

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
variable (p : Ideal R) [p.IsPrime]

/-- When the affine fibre is finite-dimensional, the norm of the image of an element in the
fibre is the product of its residue-field norms weighted by the ramification indices. -/
theorem norm_fiber_tmul_eq_finprod_norm_pow_ramificationIdx
    [Module.Finite p.ResidueField (p.Fiber S)] (s : S) :
    Algebra.norm p.ResidueField ((1 : p.ResidueField) ⊗ₜ[R] s) =
      ∏ᶠ q : p.primesOver S,
        letI := Localization.AtPrime.algebraOfLiesOver p q.val
        Algebra.norm p.ResidueField (algebraMap S q.val.ResidueField s) ^
          q.val.ramificationIdx R := by
  rw [TauCeti.Algebra.norm_eq_finprod_norm_residue_pow_length,
    ← finprod_comp_equiv (primesOverOrderIsoFiber R S p).toEquiv]
  refine finprod_congr fun q => ?_
  let := Localization.AtPrime.algebraOfLiesOver p q.val
  let : Algebra p.ResidueField (primesOverOrderIsoFiber R S p q).asIdeal.ResidueField :=
    IsLocalRing.ResidueField.algebra _
  rw [← p.primesOverFiberLength_toNat q, p.primesOverFiberLength_def q]
  have h := Algebra.norm_eq_of_algEquiv (p.primesOverResidueFieldFiberEquiv q)
    (algebraMap S q.val.ResidueField s)
  rw [p.primesOverResidueFieldFiberEquiv_apply_algebraMap q s] at h
  exact congrArg (· ^ _) h

/-- For a finite projective algebra, the specialization of the base-ring norm at a prime
is the product of the residue-field norms in its fibre weighted by their ramification indices. -/
theorem algebraMap_projectiveNorm_eq_finprod_norm_pow_ramificationIdx [Module.Finite R S]
    [Module.Projective R S] (s : S) :
    algebraMap R p.ResidueField (Algebra.projectiveNorm R s) =
      ∏ᶠ q : p.primesOver S,
        letI := Localization.AtPrime.algebraOfLiesOver p q.val
        Algebra.norm p.ResidueField (algebraMap S q.val.ResidueField s) ^
          q.val.ramificationIdx R := by
  rw [← Algebra.projectiveNorm_baseChange_tmul, Algebra.projectiveNorm_eq_norm,
    norm_fiber_tmul_eq_finprod_norm_pow_ramificationIdx]

end Ideal
