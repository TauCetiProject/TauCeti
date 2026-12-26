/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.PointTopology.Scheme.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.RingTheory.MvPolynomial.Basic

import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
import TauCeti.RingTheory.FiniteType.ULift

/-!
# The topology on points of a scheme locally of finite type

The topology on the points of a scheme `X` over `Spec k` is defined by all affine open charts. If
`X` is locally of finite type over `k`, the coordinate algebra of each chart is a quotient of a
polynomial ring in finitely many variables, so continuity out of the space of points can be tested
on the charts by spectra of such quotients. This is stated for `k` the lift of a ring `S` to a
higher universe, with quotients of polynomial rings over `S` itself; this is the form needed when
the coordinate algebras are compared with a construction in the universe of `S`.

## Main results

* `TauCeti.SchemePointTopology.continuous_iff_of_locallyOfFiniteType`: continuity is tested on
  charts by spectra of quotients of polynomial rings.
-/

public section

open CategoryTheory AlgebraicGeometry Topology
open scoped TauCeti.PointTopology TauCeti.SchemePointTopology

universe v u

namespace TauCeti.SchemePointTopology

attribute [local instance] ULift.algebra'

/-- Continuity out of the space of points of a scheme locally of finite type is tested on charts by
spectra of quotients of polynomial rings in finitely many variables. The base ring is the universe
lift of `S`, and the polynomial rings have coefficients in `S`. -/
theorem continuous_iff_of_locallyOfFiniteType {S : Type v} [CommRing S] {R : Type max v u}
    [CommRing R] [Algebra (ULift.{u} S) R] [TopologicalSpace R] {X : Scheme.{max v u}}
    (f : X ⟶ Spec (.of (ULift.{u} S))) [LocallyOfFiniteType f] {T : Type*} [TopologicalSpace T]
    (g : Points (R := R) f → T) :
    Continuous g ↔ ∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) S))
      (j : Spec (.of (ULift.{u} (MvPolynomial (Fin n) S ⧸ I))) ⟶ X)
      (hj : j ≫ f = Spec.algebraMap (ULift.{u} S) (ULift.{u} (MvPolynomial (Fin n) S ⧸ I))),
      IsOpenImmersion j →
        Continuous (g ∘ chartPoint f (.of _ (ULift.{u} (MvPolynomial (Fin n) S ⧸ I))) j hj) := by
  refine ⟨fun hg n I j hj _ ↦ hg.comp
      (continuous_chartPoint f (.of _ (ULift.{u} (MvPolynomial (Fin n) S ⧸ I))) j hj),
    fun h ↦ (continuous_iff f g).mpr fun A i hi _ ↦ ?_⟩
  -- Present the coordinate ring of the chart as a quotient of a polynomial ring over `S`.
  have : LocallyOfFiniteType (Spec.algebraMap (ULift.{u} S) A) := hi ▸ inferInstance
  have : Algebra.FiniteType (ULift.{u} S) A := LocallyOfFiniteType.Spec_algebraMap_iff.mp this
  obtain ⟨n, I, ⟨e⟩⟩ :=
    Algebra.FiniteType.exists_uliftMvPolynomialQuotient_algEquiv.{v, u, u} (R := S) A
  have hj : (Spec.map (CommRingCat.ofHom e.symm.toAlgHom.toRingHom) ≫ i) ≫ f =
      Spec.algebraMap (ULift.{u} S) (ULift.{u} (MvPolynomial (Fin n) S ⧸ I)) := by
    rw [Category.assoc, hi]
    exact Spec.map_algHom_comp_map_algebraMap e.symm.toAlgHom
  have : IsIso (CommRingCat.ofHom e.symm.toAlgHom.toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr e.symm.bijective
  exact (continuous_comp_chartPoint_iff_of_algEquiv f g (C := .of _ _) e.symm i hi hj).mpr
    (h n I _ hj inferInstance)

end TauCeti.SchemePointTopology
