/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.LGroup.GeneralLinear
public import TauCeti.RepresentationTheory.Langlands.LGroup.JordanDecomposition.ConjClass
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Conjugation.Semisimple

/-!
# The Jordan decomposition in the L-group of `GL_n`

For a trivial action of `W` on `GL_n`, the L-group is the product `GL_n(K) × W`. Over a perfect
field `K`, this file computes the semisimple part of a class in it. An element and its semisimple
part have the same characteristic polynomial, and the semisimple part of a class is determined by
the characteristic polynomial and the component in `W`.

So the semisimple class of a Frobenius element under a parameter for `GL_n` is determined by the
characteristic polynomial of Frobenius.

## Main results

* `TauCeti.Langlands.LGroup.charpoly_toGeneralLinear_semisimplePart`: the semisimple part has the
  same characteristic polynomial.
* `TauCeti.Langlands.LGroup.ConjClass.semisimplePart_mk_eq_semisimplePart_mk_iff`: the semisimple
  parts of two classes are equal exactly when the characteristic polynomials and the components in
  `W` are.

## References

* A. Borel, *Automorphic L-functions*, §8.
-/

public section

open CategoryTheory SemidirectProduct TauCeti.CommHopfAlgCat TauCeti.HopfAlgebra

namespace TauCeti.Langlands.LGroup

universe u

variable {k : Type u} [Field k] {W : Type*} [Group W] {n : ℕ}
  {σ : W →* Aut (GeneralLinear.coordinateHopfAlgebra k n)} [Finite σ.range] (hσ : σ = 1)
  {K : Type u} [Field K] [Algebra k K] [PerfectField K]

/-- The semisimple part of an element of `GL_n(K) × W` has the same characteristic polynomial. -/
@[simp]
theorem charpoly_toGeneralLinear_semisimplePart (x : LGroup σ K) :
    (toGeneralLinear hσ (semisimplePart x) : Matrix (Fin n) (Fin n) K).charpoly =
      (toGeneralLinear hσ x : Matrix (Fin n) (Fin n) K).charpoly := by
  rw [semisimplePart_of_map_right_eq_one (by simp [hσ]), toGeneralLinear_apply,
    toGeneralLinear_apply, GeneralLinear.pointsMulEquiv_apply, GeneralLinear.pointsMulEquiv_apply,
    GeneralLinear.charpoly_pointToGeneralLinear_semisimplePart]

include hσ

/-- **Semisimple classes in the L-group of `GL_n`.** The classes of two elements of `GL_n(K) × W`
have the same semisimple part exactly when the elements have the same characteristic polynomial and
the same component in `W`. -/
theorem ConjClass.semisimplePart_mk_eq_semisimplePart_mk_iff {x y : LGroup σ K} :
    ConjClass.semisimplePart (.mk x) = ConjClass.semisimplePart (.mk y) ↔
      (toGeneralLinear hσ x : Matrix (Fin n) (Fin n) K).charpoly =
        (toGeneralLinear hσ y : Matrix (Fin n) (Fin n) K).charpoly ∧ x.right = y.right := by
  have h (z : LGroup σ K) : σ z.right = 1 := by simp [hσ]
  have hc (g z : WithConv (GeneralLinear.coordinateHopfAlgebra k n →ₐ[k] K)) (w : W) :
      (inl g * ⟨z, w⟩ * (inl g)⁻¹ : LGroup σ K) = ⟨g * z * g⁻¹, w⟩ :=
    SemidirectProduct.ext (by simp [hσ]) (by simp)
  rw [semisimplePart_mk, semisimplePart_mk, semisimplePart_of_map_right_eq_one (h x),
    semisimplePart_of_map_right_eq_one (h y), InlConjClasses.mk_eq_mk_iff]
  simp only [hc, SemidirectProduct.ext_iff, exists_and_right]
  rw [← isConj_iff, isConj_comm, GeneralLinear.isConj_iff_comp_val_eq_of_isSemisimplePoint
    (isSemisimplePoint_semisimplePart _) (isSemisimplePoint_semisimplePart _),
    GeneralLinear.comp_val_semisimplePart, GeneralLinear.comp_val_semisimplePart,
    GeneralLinear.comp_val_eq_iff_charpoly_pointToGeneralLinear_eq, toGeneralLinear_apply,
    toGeneralLinear_apply, GeneralLinear.pointsMulEquiv_apply, GeneralLinear.pointsMulEquiv_apply,
    eq_comm (a := y.right)]

end TauCeti.Langlands.LGroup
