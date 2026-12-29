/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DualNumber.Map
public import TauCeti.RingTheory.Derivation.DualNumber
public import TauCeti.RingTheory.HahnSeries.Map
public import TauCeti.RingTheory.LaurentSeries.Derivative

/-!
# Hahn series with dual-number coefficients

A Hahn series with coefficients in the dual numbers `A[ε]` is determined by the two Hahn series
over `A` formed by the classical and the infinitesimal parts of its coefficients, and products
match those of the dual numbers over `A⟦Γ⟧`:

  `A[ε]⟦Γ⟧ ≃ₐ[R] A⟦Γ⟧[ε]`, `x ↦ (x.map fst) + ε (x.map snd)`.

For Laurent series this says `A[ε]⸨t⸩ = A⸨t⸩[ε]`: a first-order deformation of the coefficients
of a Laurent series is a first-order deformation of the Laurent series itself. This is what turns
the dual-number points of a formal loop group, which have coefficients in `R[ε]⸨t⸩`, into
tangent vectors with values in `R⸨t⸩`. The identification is not formal: Laurent series with
coefficients in an arbitrary `A`-algebra `B` are in general not `B ⊗ A⸨t⸩`; it holds here because
`A[ε] = A ⊕ A` is free of rank two over `A`.

## Main definitions

* `HahnSeries.dualNumberEquiv R`: the isomorphism `A[ε]⟦Γ⟧ ≃ₐ[R] A⟦Γ⟧[ε]`, for the
  coefficientwise algebra structures `HahnSeries.instAlgebra`.

## Main results

* `HahnSeries.fst_dualNumberEquiv`, `HahnSeries.snd_dualNumberEquiv`: the two components
  are the coefficientwise classical and infinitesimal parts.
* `HahnSeries.coeff_dualNumberEquiv_symm`: the inverse pairs the coefficients.
* `HahnSeries.dualNumberEquiv_symm_eps`, `HahnSeries.dualNumberEquiv_symm_comp_inlAlgHom`: the
  inverse on `ε` and on series over `A`.
* `HahnSeries.fstHom_comp_dualNumberEquiv`,
  `HahnSeries.mapAlgHom_fstHom_comp_dualNumberEquiv_symm`: the isomorphism and its inverse are
  compatible with the reductions `ε ↦ 0`.
* `HahnSeries.mapAlgHom_dualNumberMap_dualNumberEquiv_symm`: the isomorphism is natural in the
  coefficient algebra.
* `HahnSeries.mapCoeffsToDualNumber_dualNumberEquiv`: for Laurent series the isomorphism is
  compatible with `d/dt`.
-/

public section

open DualNumber TrivSqZeroExt

namespace HahnSeries

variable {Γ : Type*} [PartialOrder Γ] [AddCommMonoid Γ] [IsOrderedCancelAddMonoid Γ]
  (R : Type*) [CommSemiring R] {A : Type*} [Semiring A] [Algebra R A]

/-- The constant `ε` commutes with every series whose coefficients have no infinitesimal part. -/
private theorem commute_single_zero_eps_mapAlgHom_inlAlgHom (x : A⟦Γ⟧) :
    Commute (single (0 : Γ) (ε : A[ε])) (mapAlgHom (inlAlgHom R A A) x) :=
  HahnSeries.ext <| funext fun g ↦ by
    rw [coeff_single_zero_mul, coeff_mul_single_zero]
    exact (commute_eps_left _).eq

/-- The inverse of `HahnSeries.dualNumberEquiv`, as the algebra homomorphism out of the dual
numbers sending `a + ε b` to `a + ε b` read coefficientwise. -/
private noncomputable def ofDualNumberAlgHom : A⟦Γ⟧[ε] →ₐ[R] A[ε]⟦Γ⟧ :=
  DualNumber.lift ⟨(mapAlgHom (inlAlgHom R A A), single 0 ε),
    by rw [single_mul_single, add_zero, eps_mul_eps, single_eq_zero],
    commute_single_zero_eps_mapAlgHom_inlAlgHom R⟩

private theorem coeff_ofDualNumberAlgHom (x : A⟦Γ⟧[ε]) (g : Γ) :
    (ofDualNumberAlgHom R x).coeff g = inl (x.fst.coeff g) + inr (x.snd.coeff g) := by
  rw [ofDualNumberAlgHom, lift_apply_apply, coeff_add, coeff_mul_single_zero]
  ext <;> simp

/-- The pair of the classical and infinitesimal parts of the coefficients of a series. -/
private noncomputable def toDualNumber (x : A[ε]⟦Γ⟧) : A⟦Γ⟧[ε] :=
  inl (x.map (fstHom R A A)) + inr (x.map ((sndHom A A).restrictScalars R))

private theorem toDualNumber_ofDualNumberAlgHom (x : A⟦Γ⟧[ε]) :
    toDualNumber R (ofDualNumberAlgHom R x) = x := by
  ext g <;> simp [toDualNumber, coeff_ofDualNumberAlgHom]

private theorem ofDualNumberAlgHom_toDualNumber (x : A[ε]⟦Γ⟧) :
    ofDualNumberAlgHom R (toDualNumber R x) = x := by
  refine HahnSeries.ext (funext fun g ↦ ?_)
  rw [coeff_ofDualNumberAlgHom]
  ext <;> simp [toDualNumber]

/-- **Hahn series with dual-number coefficients.** A series over `A[ε]` is the dual number over
`A⟦Γ⟧` whose classical and infinitesimal parts are the coefficientwise classical and
infinitesimal parts of the series. -/
noncomputable def dualNumberEquiv : A[ε]⟦Γ⟧ ≃ₐ[R] A⟦Γ⟧[ε] :=
  AlgEquiv.symm
    { ofDualNumberAlgHom R with
      invFun := toDualNumber R
      left_inv := toDualNumber_ofDualNumberAlgHom R
      right_inv := ofDualNumberAlgHom_toDualNumber R }

/-- The classical part of the image of a series is the series of classical parts. -/
@[simp]
theorem fst_dualNumberEquiv (x : A[ε]⟦Γ⟧) :
    (dualNumberEquiv R x).fst = mapAlgHom (fstHom R A A) x := by
  simp [dualNumberEquiv, toDualNumber, mapAlgHom_apply]

/-- The infinitesimal part of the image of a series is the series of infinitesimal parts. -/
@[simp]
theorem snd_dualNumberEquiv (x : A[ε]⟦Γ⟧) :
    (dualNumberEquiv R x).snd = x.map ((sndHom A A).restrictScalars R) := by
  simp [dualNumberEquiv, toDualNumber]

/-- The inverse isomorphism pairs the coefficients of the classical and infinitesimal parts. -/
@[simp]
theorem coeff_dualNumberEquiv_symm (x : A⟦Γ⟧[ε]) (g : Γ) :
    ((dualNumberEquiv R).symm x).coeff g = inl (x.fst.coeff g) + inr (x.snd.coeff g) :=
  coeff_ofDualNumberAlgHom R x g

/-- The inverse isomorphism carries `ε` to the constant series `ε`. -/
@[simp]
theorem dualNumberEquiv_symm_eps :
    (dualNumberEquiv R).symm (ε : A⟦Γ⟧[ε]) = single (0 : Γ) (ε : A[ε]) := by
  ext g <;> by_cases hg : g = 0 <;> simp [hg, coeff_one]

/-- The inverse isomorphism carries a series over `A` to the same series over `A[ε]`. -/
@[simp]
theorem dualNumberEquiv_symm_comp_inlAlgHom :
    (dualNumberEquiv (Γ := Γ) (A := A) R).symm.toAlgHom.comp (inlAlgHom R A⟦Γ⟧ A⟦Γ⟧) =
      mapAlgHom (Γ := Γ) (inlAlgHom R A A) := by
  ext x g <;> simp

/-- The coefficientwise classical part of the inverse image of a dual number is its classical
part. -/
@[simp]
theorem mapAlgHom_fstHom_dualNumberEquiv_symm (x : A⟦Γ⟧[ε]) :
    mapAlgHom (fstHom R A A) ((dualNumberEquiv R).symm x) = x.fst := by
  rw [← fst_dualNumberEquiv, AlgEquiv.apply_symm_apply]

/-- The classical part of a series over `A[ε]` is the classical part of its image. -/
theorem fstHom_comp_dualNumberEquiv :
    (fstHom R A⟦Γ⟧ A⟦Γ⟧).comp (dualNumberEquiv R).toAlgHom =
      mapAlgHom (Γ := Γ) (fstHom R A A) :=
  AlgHom.ext (fst_dualNumberEquiv R)

/-- The classical part of a dual number over `A⟦Γ⟧` is the coefficientwise classical part of its
inverse image. -/
theorem mapAlgHom_fstHom_comp_dualNumberEquiv_symm :
    (mapAlgHom (Γ := Γ) (fstHom R A A)).comp
        (dualNumberEquiv (Γ := Γ) (A := A) R).symm.toAlgHom =
      fstHom R A⟦Γ⟧ A⟦Γ⟧ :=
  AlgHom.ext (mapAlgHom_fstHom_dualNumberEquiv_symm R)

/-- **Naturality in the coefficients.** For `f : A →ₐ[R] B`, applying `f` to both parts of the
coefficients corresponds to applying `f` to both parts of the dual number. -/
theorem mapAlgHom_dualNumberMap_dualNumberEquiv_symm {B : Type*} [Semiring B] [Algebra R B]
    (f : A →ₐ[R] B) (x : A⟦Γ⟧[ε]) :
    mapAlgHom f.dualNumberMap ((dualNumberEquiv R).symm x) =
      (dualNumberEquiv R).symm ((mapAlgHom (Γ := Γ) f).dualNumberMap x) := by
  ext g <;> simp

/-- Multiplication by the constant `ε` only sees the classical part of a series: it is `ε` times
that part. -/
theorem C_eps_mul {A : Type*} [CommRing A] [Algebra R A] (x : A[ε]⟦Γ⟧) :
    C (ε : A[ε]) * x = (dualNumberEquiv R).symm (inr (mapAlgHom (fstHom R A A) x)) := by
  ext g <;> simp [C_apply]

section LaurentSeries

open TauCeti
open scoped LaurentSeries

-- The coefficientwise `k`-algebra structure on Laurent series, as in `dualNumberEquiv`.
attribute [local instance 1100] HahnSeries.instAlgebra

/-- The isomorphism `A[ε]⸨t⸩ ≃ A⸨t⸩[ε]` intertwines the derivative `d/dt` of Laurent series over
`A[ε]` with the derivative of Laurent series over `A`, applied to both parts of a dual number. -/
theorem mapCoeffsToDualNumber_dualNumberEquiv (k : Type*) {A : Type*} [CommRing k] [CommRing A]
    [Algebra k A] (f : A[ε]⸨X⸩) :
    (relativeLaurentSeriesDerivation k A).mapCoeffsToDualNumber (dualNumberEquiv k f) =
      dualNumberEquiv k (relativeLaurentSeriesDerivation k A[ε] f) := by
  ext n <;> simp

end LaurentSeries

end HahnSeries
