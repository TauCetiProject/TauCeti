/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Spin.Polarization.Basic

/-!
# The hyperbolic basis of an even polarization

A polarization with no remainder (`P.line = ⊥`) splits the quadratic space as `V = W ⊕ W'`, and
the polarization pairing identifies `W'` with the dual of `W`. A basis `b` of `W` therefore gives a
basis of `V` indexed by two copies of the index type of `b`: first `b`, then its polar-dual basis.
This basis is used both for the type-`D` matrix model of a polarization and for the rank count of
the Fock action over a commutative ring.

## Main definitions

* `TauCeti.SpinPolarizationData.typeDBasis`: the hyperbolic basis `b ⊔ P.dualBasis b` of `V`.

## Main results

* `TauCeti.SpinPolarizationData.typeDBasis_inl`, `TauCeti.SpinPolarizationData.typeDBasis_inr`: its
  two halves are the vectors of `b` and their dual vectors.
-/

public section

namespace TauCeti

universe u v w

namespace SpinPolarizationData

variable {K : Type u} [CommRing K] {V : Type v} [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V} (P : SpinPolarizationData Q)
  {ι : Type w} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K P.W)

/-- The linear coordinates of an even polarization, after discarding its zero remainder. -/
private noncomputable def evenDecompositionEquiv (hline : P.line = ⊥) :
    (P.W × P.W') ≃ₗ[K] V := by
  letI : Unique P.line :=
    { default := 0
      uniq := fun z => Subtype.ext (by simpa [hline] using z.property) }
  exact LinearEquiv.prodUnique.symm.trans P.decompositionEquiv

private theorem evenDecompositionEquiv_apply (hline : P.line = ⊥) (x : P.W × P.W') :
    P.evenDecompositionEquiv hline x = (x.1 : V) + x.2 := by
  -- `prodUnique.symm` inserts the unique coordinate of the zero remainder.
  change P.decompositionEquiv (x, default) = _
  rw [P.decompositionEquiv_apply]
  have hz : (default : P.line) = 0 := by
    apply Subtype.ext
    simpa [hline] using (default : P.line).property
  rw [hz]
  simp

/-- The hyperbolic basis of an even polarization: first `b`, then its polar-dual basis. -/
noncomputable def typeDBasis (hline : P.line = ⊥) : Module.Basis (ι ⊕ ι) K V :=
  (b.prod (P.dualBasis b)).map (P.evenDecompositionEquiv hline)

/-- The first half of the hyperbolic basis is `b`. -/
@[simp]
theorem typeDBasis_inl (hline : P.line = ⊥) (i : ι) :
    P.typeDBasis b hline (.inl i) = (b i : V) := by
  simp [typeDBasis, P.evenDecompositionEquiv_apply]

/-- The second half of the hyperbolic basis consists of the dual vectors of `b`. -/
@[simp]
theorem typeDBasis_inr (hline : P.line = ⊥) (i : ι) :
    P.typeDBasis b hline (.inr i) = (P.dualVector b i : V) := by
  simp [typeDBasis, P.evenDecompositionEquiv_apply]

end SpinPolarizationData

end TauCeti
