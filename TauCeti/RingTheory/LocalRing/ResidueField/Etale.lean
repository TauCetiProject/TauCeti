/-
Copyright (c) 2027 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/

module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Jacobson.Ring

/-!
# Formally étale residue extensions

Residue fields at maximal ideals of finite-type algebras over a perfect field
are finite separable extensions of the base.
-/

public section

namespace Ideal

variable {k A : Type*} [Field k] [PerfectField k] [CommRing A] [Algebra k A]
  [Algebra.FiniteType k A]

/-- Over a perfect field, the residue algebra of a maximal ideal in a finite-type
algebra is formally étale. -/
theorem formallyEtale_quotient_of_isMaximal (p : Ideal A) [p.IsMaximal] :
    Algebra.FormallyEtale k (A ⧸ p) := by
  let : Field (A ⧸ p) := Ideal.Quotient.field p
  let : Algebra.FiniteType k (A ⧸ p) := Algebra.FiniteType.of_surjective
    (Ideal.Quotient.mkₐ k p) (Ideal.Quotient.mkₐ_surjective k p)
  let : Module.Finite k (A ⧸ p) := finite_of_finite_type_of_isJacobsonRing k _
  exact Algebra.FormallyEtale.of_isSeparable k _

/-- The residue field of a localization at a closed point of a finite-type algebra over a
characteristic-zero field is formally étale. -/
theorem formallyEtale_residueField_atPrime_of_isMaximal (p : Ideal A) [p.IsMaximal] :
    Algebra.FormallyEtale k (IsLocalRing.ResidueField (Localization.AtPrime p)) := by
  let : Algebra.FormallyEtale k (A ⧸ p) := formallyEtale_quotient_of_isMaximal p
  exact Algebra.FormallyEtale.of_equiv
    ((IsLocalization.AtPrime.equivQuotMaximalIdeal p (Localization.AtPrime p)).restrictScalars k)

end Ideal
