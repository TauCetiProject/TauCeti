/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Laurent.Polynomial
public import TauCeti.RingTheory.AffineGrassmannian.Lattice.Bounded.BaseChange
public import TauCeti.RingTheory.AffineGrassmannian.Lattice.Cartan
public import TauCeti.RingTheory.LaurentSeries.Basic
public import TauCeti.RingTheory.LaurentSeries.LaurentPolynomial
public import TauCeti.RingTheory.Patching.Lattice
public import TauCeti.RingTheory.Patching.Polynomial
import TauCeti.RingTheory.AffineGrassmannian.Lattice.Bounded.RankOne

/-!
# Lattices over the affine line

Let `R` be a commutative ring and `ι` a finite type. This file proves the Beauville–Laszlo
description of the loop Grassmannian of `GL_ι`: base change along `R[X] → R⟦X⟧`
(`TauCeti.ProjectiveLattice.baseChange`) is a bijection

`TauCeti.ProjectiveLattice.beauvilleLaszloEquiv :`
`ProjectiveLattice R[X] R[T;T⁻¹] (ι → R[T;T⁻¹]) ≃ ProjectiveLattice R⟦X⟧ R⸨X⸩ (ι → R⸨X⸩)`

from the finite projective `R[X]`-lattices in `R[T;T⁻¹]^ι` to the finite projective
`R⟦X⟧`-lattices in `R⸨X⸩^ι`. A lattice of the first kind is a vector bundle on the affine line over
`R` with a trivialization off the zero section, so an `R`-point of the loop Grassmannian is such a
bundle.

The bijection and its inverse commute with arbitrary extension of the coefficient ring,
including nonflat maps.

This is the Beauville–Laszlo theorem for lattices along a glueing pair,
`TauCeti.GlueingPair.latticeEquiv`, applied to the glueing pair `(R[X] → R⟦X⟧, X)`
(`TauCeti.glueingPair_powerSeries_X`), whose localizations away from `X` are `R[T;T⁻¹]` and `R⸨X⸩`.
The inverse sends a lattice `Λ` to `Λ ∩ R[T;T⁻¹]^ι`, the vectors of Laurent polynomials whose image
lies in `Λ`.

The bijection sends the standard lattice to the standard lattice, the diagonal lattice
`X^a R[X]^ι` to `X^a R⟦X⟧^ι`, and commutes with the action of `GL ι R[T;T⁻¹]` through its image in
`GL ι R⸨X⸩`. The ring `R` is arbitrary: it may be nonreduced or non-noetherian. For `ι` empty both
sides have exactly one element (the `Unique` instance of lattices in the zero module). Over a
field `F` and for `ι = Fin 1`, the lattices on both sides are exactly the diagonal lattices
`X^a F[X]` and `X^a F⟦X⟧` with `a ∈ ℤ`.

The Laurent series carry Mathlib's `R⟦X⟧`-algebra structure, which makes `R⸨X⸩` the localization of
`R⟦X⟧` away from `X`, and the `R[T;T⁻¹]`-algebra structure of
`LaurentPolynomial.toLaurentSeries`. Between coefficient rings we use the coefficientwise
algebra structures on polynomials and series, with no flatness condition on the scalar map.

## Main declarations

* `TauCeti.ProjectiveLattice.beauvilleLaszloEquiv`: base change from lattices over `R[X]` to
  lattices over `R⟦X⟧` is a bijection.
* `TauCeti.ProjectiveLattice.mem_beauvilleLaszloEquiv_symm_apply`: the inverse is the intersection
  with `R[T;T⁻¹]^ι`.
* `TauCeti.ProjectiveLattice.beauvilleLaszloEquiv_baseChange` and
  `TauCeti.ProjectiveLattice.beauvilleLaszloEquiv_symm_baseChange`: naturality under coefficient
  extension.
* `TauCeti.ProjectiveLattice.beauvilleLaszloEquiv_standard`,
  `TauCeti.ProjectiveLattice.beauvilleLaszloEquiv_diagonal`,
  `TauCeti.ProjectiveLattice.beauvilleLaszloEquiv_GL_smul`: compatibility with the standard
  lattice, the diagonal lattices and the action of the general linear group.
* `TauCeti.ProjectiveLattice.existsUnique_diagonal_eq_polynomial`: in rank one over a field, every
  lattice over `F[X]` is `X^a F[X]` for exactly one `a ∈ ℤ`, transported from the same statement
  over `F⟦X⟧`, `TauCeti.ProjectiveLattice.existsUnique_diagonal_eq_powerSeries`.

## References

* A. Beauville, Y. Laszlo, *Un lemme de descente*, C. R. Acad. Sci. Paris Sér. I Math. 320
  (1995), 335–340.
* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*, §1.1
  and Lemma 1.1.5.
* [The Stacks Project, Section 15.92](https://stacks.math.columbia.edu/tag/0BNI),
  Theorem 15.92.16.
-/

public section

universe u v

open Polynomial
open scoped PowerSeries LaurentSeries LaurentPolynomial

namespace TauCeti

namespace ProjectiveLattice

variable {R : Type u} [CommRing R]

section Equiv

variable {ι : Type v} [Finite ι]

variable (R ι) in
/-- **The Beauville–Laszlo description of the loop Grassmannian of `GL_ι`.** Base change along
`R[X] → R⟦X⟧` is a bijection from the finite projective `R[X]`-lattices in `R[T;T⁻¹]^ι` to the
finite projective `R⟦X⟧`-lattices in `R⸨X⸩^ι`: the bijection `TauCeti.GlueingPair.latticeEquiv` of
the glueing pair `(R[X] → R⟦X⟧, X)`. Its inverse sends `Λ` to the vectors of Laurent polynomials
whose image lies in `Λ` (`TauCeti.ProjectiveLattice.mem_beauvilleLaszloEquiv_symm_apply`). -/
noncomputable def beauvilleLaszloEquiv :
    ProjectiveLattice R[X] R[T;T⁻¹] (ι → R[T;T⁻¹]) ≃ ProjectiveLattice R⟦X⟧ R⸨X⸩ (ι → R⸨X⸩) :=
  (glueingPair_powerSeries_X R).latticeEquiv R[T;T⁻¹] R⸨X⸩ ι

/-- The Beauville–Laszlo bijection is base change along `R[X] → R⟦X⟧`. -/
theorem beauvilleLaszloEquiv_apply (L : ProjectiveLattice R[X] R[T;T⁻¹] (ι → R[T;T⁻¹])) :
    beauvilleLaszloEquiv R ι L =
      L.baseChange R⟦X⟧ (Submonoid.powers X) (.finitePow ι (.linearMap R[T;T⁻¹] R⸨X⸩)) :=
  (glueingPair_powerSeries_X R).latticeEquiv_apply L

/-- The inverse of the Beauville–Laszlo bijection sends a lattice `Λ` to the vectors of Laurent
polynomials whose image in `R⸨X⸩^ι` lies in `Λ`. -/
@[simp]
theorem mem_beauvilleLaszloEquiv_symm_apply {Λ : ProjectiveLattice R⟦X⟧ R⸨X⸩ (ι → R⸨X⸩)}
    {v : ι → R[T;T⁻¹]} :
    v ∈ (beauvilleLaszloEquiv R ι).symm Λ ↔ (fun i ↦ algebraMap R[T;T⁻¹] R⸨X⸩ (v i)) ∈ Λ :=
  (glueingPair_powerSeries_X R).mem_latticeEquiv_symm_apply

variable (R ι) in
/-- The Beauville–Laszlo bijection sends the standard lattice `R[X]^ι` to the standard lattice
`R⟦X⟧^ι`. -/
@[simp]
theorem beauvilleLaszloEquiv_standard :
    beauvilleLaszloEquiv R ι (standard R[X] R[T;T⁻¹] ι) = standard R⟦X⟧ R⸨X⸩ ι :=
  (glueingPair_powerSeries_X R).latticeEquiv_standard _ _ ι

variable (R ι) in
/-- The inverse of the Beauville–Laszlo bijection sends the standard lattice to the standard
lattice. -/
@[simp]
theorem beauvilleLaszloEquiv_symm_standard :
    (beauvilleLaszloEquiv R ι).symm (standard R⟦X⟧ R⸨X⸩ ι) = standard R[X] R[T;T⁻¹] ι :=
  (glueingPair_powerSeries_X R).latticeEquiv_symm_standard _ _ ι

end Equiv

section BaseChange

noncomputable section

variable {A : Type*} [CommRing A] [Algebra R A]

attribute [local instance] Polynomial.algebra AddMonoidAlgebra.algebraAddMonoidAlgebra
attribute [local instance low] LaurentPolynomial.algebraPolynomialBaseChange
attribute [local instance] LaurentPolynomial.isScalarTower_polynomial_baseChange
  LaurentPolynomial.isScalarTower_laurentPolynomial_baseChange
  LaurentPolynomial.isLocalization_algebraMapSubmonoid_powers_X

attribute [local instance] instAlgebraPowerSeries instAlgebraLaurentSeries
  instIsScalarTowerPowerSeriesLaurentSeries
  instIsLocalizationPowerSeriesAlgebraMapSubmonoidPowersXLaurentSeries

variable {ι : Type v} [Finite ι]

/-- The Beauville–Laszlo correspondence commutes with arbitrary extension of the coefficient
ring. Both coefficient changes are the native lattice base change, using the coefficient maps
on polynomials, Laurent polynomials, power series and Laurent series. -/
theorem beauvilleLaszloEquiv_baseChange
    (L : ProjectiveLattice R[X] R[T;T⁻¹] (ι → R[T;T⁻¹])) :
    beauvilleLaszloEquiv A ι
        (L.baseChange A[X] (Submonoid.powers (X : R[X]))
          (.finitePow ι (.linearMap R[T;T⁻¹] A[T;T⁻¹]))) =
      (beauvilleLaszloEquiv R ι L).baseChange A⟦X⟧
        (Submonoid.powers (PowerSeries.X : R⟦X⟧))
        (.finitePow ι (.linearMap R⸨X⸩ A⸨X⸩)) := by
  rw [beauvilleLaszloEquiv_apply, beauvilleLaszloEquiv_apply, ← toSubmodule_inj]
  simp only [← coe_toSubmodule, toSubmodule_baseChange]
  let f := ((Algebra.linearMap A[T;T⁻¹] A⸨X⸩).compLeft ι).restrictScalars A[X]
  let g := ((Algebra.linearMap R⸨X⸩ A⸨X⸩).compLeft ι).restrictScalars R⟦X⟧
  -- Restrict scalars to the rings of the intermediate spans so that map_span applies.
  change Submodule.span A⟦X⟧ (f '' _) = Submodule.span A⟦X⟧ (g '' _)
  -- The two iterated spans are generated by the composite maps on the original lattice.
  rw [← Submodule.map_coe f, Submodule.map_span, Submodule.span_span_of_tower,
    ← Submodule.map_coe g, Submodule.map_span, Submodule.span_span_of_tower]
  rw [Set.image_image, Set.image_image]
  congr 1
  apply Set.image_congr
  intro x _
  funext i
  -- Identify the scalar maps in the two composites with the coefficient maps.
  change LaurentPolynomial.toLaurentSeries
      (AddMonoidAlgebra.mapRingHom ℤ (algebraMap R A) (x i)) =
    HahnSeries.mapRingHom (algebraMap R A) (LaurentPolynomial.toLaurentSeries (x i))
  rw [LaurentPolynomial.toLaurentSeries_eq_eval₂, LaurentPolynomial.eval₂_mapRingHom,
    LaurentPolynomial.toLaurentSeries_eq_eval₂, LaurentPolynomial.hom_eval₂]
  have hc : (HahnSeries.C : A →+* A⸨X⸩).comp (algebraMap R A) =
      (HahnSeries.mapRingHom (algebraMap R A)).comp HahnSeries.C := by
    apply RingHom.ext
    intro r
    simp only [RingHom.comp_apply, HahnSeries.mapRingHom_apply, HahnSeries.map_C]
  have hu : Units.map (LaurentPolynomial.toLaurentSeries (R := A)).toMonoidHom
      (LaurentPolynomial.genericUnit A) =
      Units.map (HahnSeries.mapRingHom (algebraMap R A)).toMonoidHom
        (Units.map LaurentPolynomial.toLaurentSeries.toMonoidHom
          (LaurentPolynomial.genericUnit R)) := by
    apply Units.ext
    simp [LaurentPolynomial.genericUnit_val, HahnSeries.mapRingHom_single]
  rw [hc, hu]
  rfl

/-- The inverse Beauville–Laszlo construction (intersection with Laurent polynomials)
commutes with arbitrary extension of the coefficient ring. -/
theorem beauvilleLaszloEquiv_symm_baseChange
    (L : ProjectiveLattice R⟦X⟧ R⸨X⸩ (ι → R⸨X⸩)) :
    (beauvilleLaszloEquiv A ι).symm
        (L.baseChange A⟦X⟧ (Submonoid.powers (PowerSeries.X : R⟦X⟧))
          (.finitePow ι (.linearMap R⸨X⸩ A⸨X⸩))) =
      ((beauvilleLaszloEquiv R ι).symm L).baseChange A[X]
        (Submonoid.powers (X : R[X]))
        (.finitePow ι (.linearMap R[T;T⁻¹] A[T;T⁻¹])) := by
  apply (beauvilleLaszloEquiv A ι).injective
  rw [Equiv.apply_symm_apply, beauvilleLaszloEquiv_baseChange, Equiv.apply_symm_apply]

end

end BaseChange

section GeneralLinearGroup

open Matrix

variable {ι : Type v} [Fintype ι] [DecidableEq ι]

/-- The Beauville–Laszlo bijection commutes with the action of `GL ι R[T;T⁻¹]`, which acts on
lattices over `R⟦X⟧` through its image in `GL ι R⸨X⸩`. -/
theorem beauvilleLaszloEquiv_GL_smul (g : GL ι R[T;T⁻¹])
    (L : ProjectiveLattice R[X] R[T;T⁻¹] (ι → R[T;T⁻¹])) :
    beauvilleLaszloEquiv R ι (g • L) =
      GeneralLinearGroup.map (algebraMap R[T;T⁻¹] R⸨X⸩) g • beauvilleLaszloEquiv R ι L :=
  (glueingPair_powerSeries_X R).latticeEquiv_GL_smul g L

/-- The Beauville–Laszlo bijection sends the diagonal lattice `X^k R[X]^ι` of a cocharacter
`k : ι → ℤ` to the diagonal lattice `X^k R⟦X⟧^ι`. -/
@[simp]
theorem beauvilleLaszloEquiv_diagonal (k : ι → ℤ) :
    beauvilleLaszloEquiv R ι
        (diagonal k (IsLocalization.Away.algebraMap_isUnit (X : R[X]) (S := R[T;T⁻¹]))) =
      diagonal k (IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : R⟦X⟧) (S := R⸨X⸩)) := by
  rw [← diagGL_smul_standard, ← diagGL_smul_standard, beauvilleLaszloEquiv_GL_smul,
    beauvilleLaszloEquiv_standard]
  -- The unit `X` of `R[T;T⁻¹]` maps to the unit `X` of `R⸨X⸩`.
  have hu : Units.map (algebraMap R[T;T⁻¹] R⸨X⸩ : R[T;T⁻¹] →* R⸨X⸩)
      (IsLocalization.Away.algebraMap_isUnit (X : R[X]) (S := R[T;T⁻¹])).unit =
      (IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : R⟦X⟧) (S := R⸨X⸩)).unit :=
    Units.ext (by simp)
  simp only [map_diagGL, map_zpow, hu]

end GeneralLinearGroup

/-- Over a field `F`, every lattice over `F[X]` in the one-dimensional space `F[T;T⁻¹]` is
`X^a F[X]` for exactly one integer `a`. -/
theorem existsUnique_diagonal_eq_polynomial (F : Type*) [Field F]
    (L : ProjectiveLattice F[X] F[T;T⁻¹] (Fin 1 → F[T;T⁻¹])) :
    ∃! a : ℤ, diagonal (fun _ : Fin 1 ↦ a)
      (IsLocalization.Away.algebraMap_isUnit (X : F[X]) (S := F[T;T⁻¹])) = L := by
  simpa only [← (beauvilleLaszloEquiv F (Fin 1)).apply_eq_iff_eq, beauvilleLaszloEquiv_diagonal]
    using existsUnique_diagonal_eq_powerSeries F (beauvilleLaszloEquiv F (Fin 1) L)

end ProjectiveLattice

end TauCeti
