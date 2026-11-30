/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Spin.Polarization.CliffordAction
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.LinearAlgebra.CliffordAlgebra.Quadratic.Lie.Subalgebra
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Basic

import TauCeti.LinearAlgebra.ExteriorAlgebra.Dimension
import TauCeti.LinearAlgebra.ExteriorAlgebra.End
import Mathlib.Algebra.Central.End

/-!
# The Spin-group representation on the exterior model

This file restricts the Fock action of a Clifford algebra to its Spin group, to its even
subalgebra, and to its quadratic Lie subalgebra (both as endomorphisms and in any finite spinor
basis as matrices), and proves, when the first isotropic summand is finite free, that the
underlying Clifford action generates every endomorphism of the exterior model.

The Spin group lies inside the even subalgebra (`spinGroup.mem_even`), so the Spin representation
factors through the even Clifford action `TauCeti.evenSpinAction` along the inclusion
`CliffordAlgebra.spinGroupToEven`. That factorization holds over any commutative ring.

For a finite-dimensional polarized quadratic space over a field of characteristic other than two,
how much of the endomorphism algebra the even action reaches is exactly what distinguishes the two
parities of the ambient dimension: in *positive* even dimension it splits off the two half-spin
blocks, while in odd dimension it is still everything. Dimension zero is the degenerate exception
to the even description, `W` being `⊥` there, so that `S = K` is one-dimensional, the odd block is
zero and the even action is again onto. These parity comparisons are proved elsewhere; this file
proves the factorization, the surjectivity of the full Clifford action and the resulting
description of the action of central Clifford elements by scalars.

## Main definitions and results

* `TauCeti.spinRep` and `TauCeti.pinRep` are the representations of `spinGroup Q` and `pinGroup Q`
  on the exterior model.
* `CliffordAlgebra.spinGroupToEven` is the inclusion of the Spin group into the even Clifford
  subalgebra
  and `TauCeti.evenSpinAction` is the Fock action restricted to that subalgebra, through which the
  Spin representation factors by `TauCeti.spinRep_eq_evenSpinAction_comp`.
* `TauCeti.SpinPolarizationData.spinMatrixLieHom` and
  `TauCeti.SpinPolarizationData.spinMatrixLieHom_apply`: the `K`-linear Fock Lie algebra
  representation of `CliffordAlgebra.quadraticLieSubalgebra Q` in a chosen finite spinor basis.
* `TauCeti.spinAction_surjective` identifies the Fock action as onto the full endomorphism algebra
  when the first isotropic summand is finite free.
* `TauCeti.exists_spinAction_eq_algebraMap_of_mem_center`: under the same hypothesis, the Fock
  action sends central Clifford elements to scalars.
-/

public section

namespace TauCeti

universe u v

variable {K : Type u} [CommRing K]
variable {V : Type v} [AddCommGroup V] [Module K V]

/-- The representation of the Spin group obtained by restricting its Clifford-algebra action on
the exterior algebra of the first isotropic summand. -/
noncomputable def spinRep (Q : QuadraticForm K V) (P : SpinPolarizationData Q) :
    Representation K (spinGroup Q) (ExteriorAlgebra K P.W) :=
  (spinAction Q P).toRingHom.toMonoidHom.comp
    ((Units.coeHom (CliffordAlgebra Q)).comp spinGroup.toUnits)

/-- A Spin-group element acts through its underlying Clifford-algebra element. -/
@[simp]
theorem spinRep_apply (Q : QuadraticForm K V) (P : SpinPolarizationData Q) (g : spinGroup Q) :
    spinRep Q P g = spinAction Q P g := by
  simp [spinRep]

/-- The representation of the Pin group obtained by restricting its Clifford-algebra action on
the exterior algebra of the first isotropic summand. -/
noncomputable def pinRep (Q : QuadraticForm K V) (P : SpinPolarizationData Q) :
    Representation K (pinGroup Q) (ExteriorAlgebra K P.W) :=
  (spinAction Q P).toRingHom.toMonoidHom.comp
    ((Units.coeHom (CliffordAlgebra Q)).comp pinGroup.toUnits)

/-- A Pin-group element acts through its underlying Clifford-algebra element. -/
@[simp]
theorem pinRep_apply (Q : QuadraticForm K V) (P : SpinPolarizationData Q) (g : pinGroup Q) :
    pinRep Q P g = spinAction Q P g := by
  simp [pinRep]

/-- **The action of the even Clifford subalgebra on the spinor module** `S = ⋀·W`, the Fock action
restricted along the inclusion of `CliffordAlgebra.even Q`.

This is the algebra through which the Spin representation acts, `spinGroup Q` being contained in
the even subalgebra; the half-spin actions of `TauCeti.spinPlusAction` and
`TauCeti.spinMinusAction` are its two blocks in even dimension. -/
noncomputable def evenSpinAction (Q : QuadraticForm K V) (P : SpinPolarizationData Q) :
    CliffordAlgebra.even Q →ₐ[K] Module.End K (ExteriorAlgebra K P.W) :=
  (spinAction Q P).comp (CliffordAlgebra.even Q).val

/-- An even Clifford element acts on the spinor module by the Fock action. -/
@[simp]
theorem evenSpinAction_apply (Q : QuadraticForm K V) (P : SpinPolarizationData Q)
    (x : CliffordAlgebra.even Q) : evenSpinAction Q P x = spinAction Q P x :=
  (rfl)

/-- **The Spin representation factors through the even Clifford action** along the inclusion
`CliffordAlgebra.spinGroupToEven` of the Spin group into the even subalgebra. -/
theorem spinRep_eq_evenSpinAction_comp (Q : QuadraticForm K V) (P : SpinPolarizationData Q) :
    spinRep Q P =
      (evenSpinAction Q P : CliffordAlgebra.even Q →* Module.End K (ExteriorAlgebra K P.W)).comp
        (CliffordAlgebra.spinGroupToEven Q) :=
  MonoidHom.ext fun g ↦ by simp

section MatrixLie

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The `K`-linear Fock Lie algebra representation on `CliffordAlgebra.quadraticLieSubalgebra Q`
in a chosen finite spinor basis `b`. -/
noncomputable def SpinPolarizationData.spinMatrixLieHom [Invertible (2 : K)]
    {Q : QuadraticForm K V} (P : SpinPolarizationData Q)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K (ExteriorAlgebra K P.W)) :
    CliffordAlgebra.quadraticLieSubalgebra Q →ₗ⁅K⁆ Matrix ι ι K :=
  (((LinearMap.toMatrixAlgEquiv b).toAlgHom.comp (spinAction Q P)).toLieHom).comp
    (CliffordAlgebra.quadraticLieSubalgebra Q).incl

/-- In the chosen spinor basis `b`, `P.spinMatrixLieHom b` acts by the matrix of
`spinAction Q P x`. -/
@[simp]
theorem SpinPolarizationData.spinMatrixLieHom_apply [Invertible (2 : K)]
    {Q : QuadraticForm K V} (P : SpinPolarizationData Q)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K (ExteriorAlgebra K P.W))
    (x : CliffordAlgebra.quadraticLieSubalgebra Q) :
    P.spinMatrixLieHom b x = LinearMap.toMatrix b b (spinAction Q P x) :=
  (rfl)

end MatrixLie

/-- When the first isotropic summand is finite free, the Fock action of a Clifford algebra on its
exterior model is onto the full endomorphism algebra. -/
theorem spinAction_surjective {Q : QuadraticForm K V} (P : SpinPolarizationData Q)
    [Module.Free K P.W] [Module.Finite K P.W] :
    Function.Surjective (spinAction Q P) := by
  rw [← AlgHom.range_eq_top]
  apply top_unique
  rw [← ExteriorAlgebra.creation_contraction_adjoin_eq_top (K := K) (W := P.W)]
  apply Algebra.adjoin_le
  rintro f (⟨x, rfl⟩ | ⟨d, rfl⟩)
  · apply (spinAction Q P).mem_range.mpr
    refine ⟨CliffordAlgebra.ι Q (x : V), ?_⟩
    apply LinearMap.ext
    intro s
    exact spinAction_ι_wedge P x s
  · obtain ⟨y, rfl⟩ := P.pairingEquiv.surjective d
    apply (spinAction Q P).mem_range.mpr
    refine ⟨CliffordAlgebra.ι Q (y : V), ?_⟩
    apply LinearMap.ext
    intro s
    exact spinAction_ι_contract P y s

/-- **The Fock action sends central Clifford elements to scalars** when the first isotropic summand
is finite free: a central element `x` of the Clifford algebra acts on `⋀·W` as multiplication by
some `a : K`. This applies in particular to the volume element in odd dimension. -/
theorem exists_spinAction_eq_algebraMap_of_mem_center {Q : QuadraticForm K V}
    (P : SpinPolarizationData Q) [Module.Free K P.W] [Module.Finite K P.W] {x : CliffordAlgebra Q}
    (hx : x ∈ Subalgebra.center K (CliffordAlgebra Q)) :
    ∃ a : K, spinAction Q P x = algebraMap K (Module.End K (ExteriorAlgebra K P.W)) a :=
  -- The Fock action is onto, so it maps the centre into the centre of `Module.End K (⋀·W)`,
  -- which consists of the scalars.
  (Algebra.IsCentral.mem_center_iff K).1
    (Subalgebra.map_center_le_center (spinAction_surjective P) ⟨x, hx, rfl⟩)

end TauCeti
