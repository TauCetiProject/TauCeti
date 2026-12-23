/-
Copyright (c) 2026 GromovWitten Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GromovWitten Contributors, Codex
-/
module

public import TauCeti.RingTheory.ReesAlgebra.Extended
import TauCeti.Algebra.Polynomial.Laurent.Regular
import TauCeti.Algebra.Polynomial.Laurent.Polynomial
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
    have hregular : IsRegular (AddMonoidAlgebra.mapRingHom ℤ (algebraMap k R) p.toLaurent) := by
      apply LaurentPolynomial.isRegular_mapRingHom_of_isUnit_leadingCoeff
      rw [LaurentPolynomial.leadingCoeff_toLaurent]
      exact isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hp.left.ne_zero)
    apply Subtype.ext
    apply invert.injective
    apply hregular.left
    simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra, RingHom.comp_apply,
      AlgHom.coe_toRingHom, coe_mapRingHom] at h
    have hmap :
        toLaurent (Polynomial.map (algebraMap k R) p) =
          AddMonoidAlgebra.mapRingHom ℤ (algebraMap k R) (toLaurent p) := by
      simpa only [RingHom.comp_apply, Polynomial.coe_mapRingHom] using
        RingHom.congr_fun (LaurentPolynomial.toLaurent_comp_mapRingHom (algebraMap k R)) p
    have h' := congrArg (fun x : I.extendedReesAlgebra ↦ invert (x : R[T;T⁻¹])) h
    simp only [Subalgebra.coe_mul, coe_aevalTInv, map_mul, involutive_invert _] at h'
    rw [hmap] at h'
    exact h'
  exact inferInstanceAs (Module.Flat k[X] I.extendedReesAlgebra)

end Ideal.extendedReesAlgebra
