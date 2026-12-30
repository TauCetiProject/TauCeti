/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Group.ModularCharacter
public import Mathlib.RingTheory.FiniteType
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint.Character
public import TauCeti.Topology.Algebra.PointTopology.Group
public import TauCeti.Topology.Algebra.PointTopology.Separation
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.AlgebraicGeometry.GroupScheme.Equidimensional
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Basic
import TauCeti.Geometry.Lie.Haar.Exponential
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.Topology.Algebra.PointTopology.Scheme.Manifold.Adjoint

/-!
# The modular character of an affine group over an archimedean local field

Let `E` be a normed field over `ℝ`, that is `ℝ`, `ℂ` or an isometric copy of one of them such as the
completion of a number field at an infinite place, and let `G = Spec H` be an affine group over a
commutative ring `k` with a homomorphism to `E`, whose base change to `E` is of finite type. This
base change is smooth, by Cartier's theorem. The modular character of the locally compact group
`G(E) = WithConv (H →ₐ[k] E)` is

`Δ(g) = ‖det Ad(g)‖ ^ [E : ℝ]`,

the normalized absolute value of the determinant of the adjoint action on the `E`-valued Lie
algebra. This is the convention of `MeasureTheory.Measure.modularCharacter`; some authors call the
inverse of `Δ` the modulus. The analogue over a nonarchimedean local field is
`TauCeti.LocalIntegration.modularCharacter_eq_adjointModulus`.

## Main results

* `TauCeti.PointTopology.coe_modularCharacter_eq_norm_det_adjointRepresentation_pow`: the modular
  character of `G(E)`.

## References

* V. Platonov, A. Rapinchuk and I. Rapinchuk, *Algebraic Groups and Number Theory*, vol. 1,
  second edition, Theorem 3.71, p. 196, and the calculation of the modulus of an automorphism on
  p. 197.
-/

public section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped Manifold TauCeti.PointTopology TauCeti.SchemePointTopology TensorProduct

universe u

namespace TauCeti.PointTopology

/-- `coe_modularCharacter_eq_norm_det_adjointRepresentation_pow` for a group over the field
itself. -/
private theorem coe_modularCharacter_eq_norm_det_adjointRepresentation_pow_self {E H : Type u}
    [NontriviallyNormedField E] [NormedAlgebra ℝ E] [LocallyCompactSpace E] [CommRing H]
    [HopfAlgebra E H] [Algebra.FiniteType E H]
    (g : WithConv (H →ₐ[E] E)) :
    (Measure.modularCharacter g : ℝ) =
      ‖LinearMap.det (Derivation.adjointRepresentation E H E g)‖ ^ Module.finrank ℝ E := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℝ E).injective
  -- By Cartier's theorem `H` is smooth. The structure morphism of `Spec H` is `Spec.algebraMap E H`
  -- by definition.
  have hs : Smooth ((Spec (.of H)).asOver (Spec (.of E))).hom :=
    smooth_Spec_algebraMap_iff.2 <|
      (smoothCommHopfAlgProperty_iff _).1 (smoothCommHopfAlgProperty_of_charZero E (.of E H))
  obtain ⟨n, hn, -⟩ := GroupScheme.exists_smoothOfRelativeDimension
    ((Spec (.of H)).asOver (Spec (.of E)))
  let e := SchemePointTopology.affineContinuousMulEquiv (k := E) (R := E) H
  have : ProperSpace E := .of_locallyCompactSpace E
  have : LocallyCompactSpace
      (SchemePointTopology.Points (R := E) ((Spec (.of H)).asOver (Spec (.of E))).hom) :=
    e.symm.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  have : SecondCountableTopology
      (SchemePointTopology.Points (R := E) ((Spec (.of H)).asOver (Spec (.of E))).hom) :=
    e.symm.toHomeomorph.secondCountableTopology
  rw [← e.modularCharacter_apply,
    Lie.coe_modularCharacter_eq_norm_det_adjoint_pow (𝕜 := E) (E := Fin n → E),
    SchemePointTopology.det_adjointContinuousLinearMap_affineContinuousMulEquiv]

/-- **The modular character of an affine group over an archimedean local field** `E` is the
normalized absolute value of the determinant of the adjoint action:
`Δ(g) = ‖det Ad(g)‖ ^ [E : ℝ]`. The group may be defined over any ring `k` with a homomorphism to
`E`, and only its base change to `E` has to be of finite type. -/
theorem coe_modularCharacter_eq_norm_det_adjointRepresentation_pow {k : Type*} {H E : Type u}
    [CommRing k] [CommRing H] [HopfAlgebra k H] [NormedField E] [NormedAlgebra ℝ E]
    [LocallyCompactSpace E] [Algebra k E] [Algebra.FiniteType E (E ⊗[k] H)]
    (g : WithConv (H →ₐ[k] E)) :
    (Measure.modularCharacter g : ℝ) =
      ‖LinearMap.det (Derivation.adjointRepresentation k H E g)‖ ^ Module.finrank ℝ E := by
  let _ : NontriviallyNormedField E :=
    { ‹NormedField E› with non_trivial := ⟨algebraMap ℝ E 2, by simp [norm_algebraMap']⟩ }
  rw [← Representation.coe_detChar_apply,
    ← Derivation.detChar_adjointRepresentation_baseChangePointsMulEquiv,
    Representation.coe_detChar_apply,
    ← coe_modularCharacter_eq_norm_det_adjointRepresentation_pow_self,
    ← baseChangePointsContinuousMulEquiv_apply, ContinuousMulEquiv.modularCharacter_apply]

end TauCeti.PointTopology
