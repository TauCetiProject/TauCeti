/-
Copyright (c) 2026 GromovWitten Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GromovWitten Contributors, Codex
-/
module

public import TauCeti.RingTheory.ReesAlgebra.Extended
public import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Flat.Localization

/-!
# Flatness of the affine deformation to the normal cone

For an ideal of a field algebra, the extended Rees algebra is flat over the affine line
with coordinate the inverse Laurent variable. After inverting the Laurent variable,
torsion-freeness follows from regularity of polynomials with a unit coefficient.

Adapted from the flatness argument in Paul-Lez/GromovWitten,
[Cones/DeformationSpace.lean](https://github.com/Paul-Lez/GromovWitten/blob/f27f369076556f42df6f09bb02cdd802fc0bfa2f/GromovWitten/AlgebraicGeometry/Cones/DeformationSpace.lean)
(Apache-2.0).
-/

public section

open LaurentPolynomial Polynomial

namespace Ideal.extendedReesAlgebra

variable {R : Type*} [CommRing R] (I : Ideal R) (k : Type*) [Field k] [Algebra k R]

/-- The affine deformation of an ideal in a field algebra is flat over the parameter line. -/
theorem flat_aevalTInv_comp_mapRingHom :
    ((aevalTInv I : R[X] →+* I.extendedReesAlgebra).comp (mapRingHom (algebraMap k R))).Flat := by
  let _ :=
    ((aevalTInv I : R[X] →+* I.extendedReesAlgebra).comp (mapRingHom (algebraMap k R))).toAlgebra
  have : Module.IsTorsionFree k[X] I.extendedReesAlgebra := by
    refine ⟨fun p hp f g h ↦ ?_⟩
    have hq : p.map (algebraMap k R) ∈ nonZeroDivisors R[X] := by
      apply mem_nonZeroDivisors_of_coeff_mem p.natDegree
      rw [coeff_map]
      exact ((isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hp.left.ne_zero)).map
        (algebraMap k R)).mem_nonZeroDivisors
    have : Module.Flat R[X] R[T;T⁻¹] := IsLocalization.flat _ (Submonoid.powers (X : R[X]))
    apply Subtype.ext
    apply invert.injective
    apply Module.Flat.isSMulRegular_of_nonZeroDivisors (M := R[T;T⁻¹]) hq
    simp only [Algebra.smul_def, algebraMap_eq_toLaurent]
    simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra, RingHom.comp_apply,
      AlgHom.coe_toRingHom, coe_mapRingHom] at h
    simpa only [Subalgebra.coe_mul, coe_aevalTInv, map_mul, involutive_invert _] using
      congrArg (fun x : I.extendedReesAlgebra ↦ invert (x : R[T;T⁻¹])) h
  exact inferInstanceAs (Module.Flat k[X] I.extendedReesAlgebra)

end Ideal.extendedReesAlgebra
