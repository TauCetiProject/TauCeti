/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import TauCeti.RingTheory.Nagata
public import TauCeti.RingTheory.Flat.Noetherian

import Mathlib.RingTheory.Finiteness.Descent
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Smooth.IntegralClosure
import TauCeti.RingTheory.IntegralClosure.Transfer
import TauCeti.RingTheory.TensorProduct.Reduced

/-!
# Descent of the Nagata property

A faithfully flat algebra with geometrically reduced fibres detects the Nagata property.
This applies in particular to completion maps with geometrically regular formal fibres.

For a finite extension L of a residue field of R, the integral closure of R in L
embeds after flat base change into the integral closure in the extended fibre.
Geometric reducedness lets us use finiteness over the Nagata algebra there, even for
inseparable extensions. This is the flat descent argument of the Stacks Project,
Tag 032Y (4), applied directly to residue field extensions, using Mathlib's
`TensorProduct.toIntegralClosure` and finiteness from Tag 03GH.
-/

public section

open TensorProduct

namespace TauCeti.Ring

variable {R : Type*} [CommRing R]

/-- The Nagata property descends along a faithfully flat map with geometrically reduced
fibres. No Noetherian hypothesis on the base is required. -/
theorem IsNagata.of_faithfullyFlat (S : Type*) [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S] [Algebra.IsGeometricallyReduced R S] [IsNagata S] :
    IsNagata R where
  toIsNoetherian := IsNoetherianRing.of_faithfullyFlat S
  isJapanese_quotient p _ := by
    refine IsJapanese.of_finite_integralClosure p.ResidueField fun L _ _ _ _ _ ↦ ?_
    let : Algebra R L := ((algebraMap (R ⧸ p) L).comp (Ideal.Quotient.mk p)).toAlgebra
    have : IsScalarTower R (R ⧸ p) L := .of_algebraMap_eq' rfl
    have : IsScalarTower R p.ResidueField L := .to₁₃₄ R (R ⧸ p) _ _
    have : Algebra.EssFiniteType R L := .comp R p.ResidueField L
    -- The extended fibre is reduced and essentially of finite type over S.
    have : IsReduced (L ⊗[R] S) := Algebra.isReduced_of_isGeometricallyReduced L
    have : IsReduced (S ⊗[R] L) :=
      isReduced_of_injective _ (Algebra.TensorProduct.comm R S L).injective
    have := IsNagata.finite_integralClosure (R := S) (S ⊗[R] L)
    have : Module.Finite S (S ⊗[R] integralClosure R L) :=
      .of_injective (TensorProduct.toIntegralClosure R S L).toLinearMap
        TensorProduct.toIntegralClosure_injective_of_flat
    have : Module.Finite R (integralClosure R L) :=
      .of_finite_tensorProduct_of_faithfullyFlat S
    -- Integrality over the quotient agrees with integrality over R.
    have : IsIntegralClosure (integralClosure (R ⧸ p) L) R L :=
      TauCeti.IsIntegralClosure.tower_bot (A := R ⧸ p)
    have : Module.Finite R (integralClosure (R ⧸ p) L) := .equiv
      (IsIntegralClosure.equiv R (integralClosure R L) L (integralClosure (R ⧸ p) L)).toLinearEquiv
    exact .of_restrictScalars_finite R (R ⧸ p) _

end TauCeti.Ring
