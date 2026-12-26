/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AffineGrassmannian.Lattice.Bounded.BaseChange
import TauCeti.RingTheory.PowerSeries.LocallyFree

/-!
# The orbit of the standard Laurent lattice

Let `A` be a commutative ring and `ι` a finite type, and write `Lat(A)` for the finite projective
lattices `TauCeti.ProjectiveLattice A⟦X⟧ A⸨X⸩ (ι → A⸨X⸩)`, the `A`-points of the loop Grassmannian
of `GL_ι`. Since `A⟦X⟧ → A⸨X⸩` is injective and is the localization at the powers of `X`, the
general results of `TauCeti.Algebra.Module.ProjectiveLattice` apply:

* `g ↦ g • standard` is constant on the left cosets of the image of `GL ι A⟦X⟧` in `GL ι A⸨X⸩`
  (`TauCeti.ProjectiveLattice.mul_map_smul_standard`), injective on them
  (`TauCeti.ProjectiveLattice.smul_standard_eq_smul_standard_iff`), and its image is the set of
  lattices that are free over `A⟦X⟧` (`TauCeti.ProjectiveLattice.quotientEquivFree`).

A lattice is a finite projective `A⟦X⟧`-module, which need not be free. This file proves that
every lattice is free *locally on `Spec A`*: there are `f₁, …, f_r` generating the unit ideal
of `A` such that the base change of `Λ` to each `A_{f_i}⟦X⟧`
(`TauCeti.ProjectiveLattice.baseChange`) is free, and so is a translate of the standard lattice
(`TauCeti.ProjectiveLattice.exists_finset_span_eq_top_free_baseChange`), by the local freeness of
finite projective `A⟦X⟧`-modules (`PowerSeries.exists_finset_span_eq_top_free_tensorProduct`).

The coefficient ring is arbitrary, nonreduced rings included. For a local ring every lattice is
free; over `F × F` the lattice `X F⟦X⟧ × F⟦X⟧` is the translate of the standard lattice by the
unit `(X, 1)`.

On each coefficient ring this file uses Mathlib's `A⟦X⟧`-algebra structure on `A⸨X⸩`, the one
making `A⸨X⸩` the localization of `A⟦X⟧` at the powers of `X`. Between coefficient rings it uses
the coefficientwise algebra structures, Mathlib's on power series and
`HahnSeries.coefficientAlgebra` on Laurent series, with the instances of
`TauCeti.RingTheory.LaurentSeries.BaseChange`.

## Main declarations

* `TauCeti.ProjectiveLattice.exists_finset_span_eq_top_free_baseChange`: every lattice becomes free
  over `A_{f_i}⟦X⟧` for finitely many `f_i` generating the unit ideal.
* `TauCeti.ProjectiveLattice.exists_finset_span_eq_top_GL_smul_standard_eq_baseChange`: every
  lattice becomes a translate of the standard lattice over the same cover.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*, §1.1.
-/

public section

open scoped LaurentSeries PowerSeries TensorProduct
open Matrix

namespace TauCeti.ProjectiveLattice

attribute [local instance] HahnSeries.coefficientAlgebra
  TauCeti.LaurentSeries.isScalarTower_powerSeries_baseChange
  TauCeti.LaurentSeries.isLocalization_algebraMapSubmonoid_powers_X

variable {A : Type*} [CommRing A] {ι : Type*}

section LocallyFree

variable [Finite ι]

/-- **Lattices are free locally on `Spec A`.** For every lattice `Λ` in `A⸨X⸩^ι` there are finitely
many `f_i ∈ A` generating the unit ideal such that the base change of `Λ` to each `A_{f_i}⟦X⟧` is
free. -/
theorem exists_finset_span_eq_top_free_baseChange (Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (ι → A⸨X⸩)) :
    ∃ s : Finset A, Ideal.span (s : Set A) = ⊤ ∧ ∀ f ∈ s,
      Module.Free (Localization.Away f)⟦X⟧
        (Λ.baseChange (Localization.Away f)⟦X⟧ (Submonoid.powers (PowerSeries.X : A⟦X⟧))
          (.finitePow ι (.linearMap A⸨X⸩ (Localization.Away f)⸨X⸩))).toSubmodule := by
  obtain ⟨s, hs, hfree⟩ :=
    PowerSeries.exists_finset_span_eq_top_free_tensorProduct (A := A) Λ.toSubmodule
  exact ⟨s, hs, fun f hf ↦ have := hfree f hf; .of_equiv (Λ.baseChangeEquiv _ _ _)⟩

end LocallyFree

section GeneralLinearGroup

variable [Fintype ι] [DecidableEq ι]

/-- **Lattices are translates of the standard lattice locally on `Spec A`.** For every lattice `Λ`
in `A⸨X⸩^ι` there are finitely many `f_i ∈ A` generating the unit ideal such that the base change
of `Λ` to each `A_{f_i}⟦X⟧` is `g_i • standard` for some `g_i ∈ GL ι A_{f_i}⸨X⸩`. -/
theorem exists_finset_span_eq_top_GL_smul_standard_eq_baseChange
    (Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (ι → A⸨X⸩)) :
    ∃ s : Finset A, Ideal.span (s : Set A) = ⊤ ∧ ∀ f ∈ s,
      ∃ g : GL ι (Localization.Away f)⸨X⸩,
        g • standard (Localization.Away f)⟦X⟧ (Localization.Away f)⸨X⸩ ι =
          Λ.baseChange (Localization.Away f)⟦X⟧ (Submonoid.powers (PowerSeries.X : A⟦X⟧))
            (.finitePow ι (.linearMap A⸨X⸩ (Localization.Away f)⸨X⸩)) := by
  obtain ⟨s, hs, hfree⟩ := exists_finset_span_eq_top_free_baseChange Λ
  exact ⟨s, hs, fun f hf ↦ (exists_GL_smul_standard_eq_iff
    (Submonoid.powers PowerSeries.X) _).mpr (hfree f hf)⟩

end GeneralLinearGroup

section Checks

/-- In rank zero there is exactly one lattice. -/
example : Subsingleton (ProjectiveLattice A⟦X⟧ A⸨X⸩ (Fin 0 → A⸨X⸩)) :=
  inferInstance

/-- In rank zero there is exactly one coset. -/
example :
    Subsingleton (GL (Fin 0) A⸨X⸩ ⧸ (GeneralLinearGroup.map (algebraMap A⟦X⟧ A⸨X⸩)).range) :=
  QuotientGroup.mk_surjective.subsingleton

/-- Over a local ring every lattice is free over `A⟦X⟧`, so it is a translate of the standard
lattice. -/
example [IsLocalRing A] [Fintype ι] [DecidableEq ι] (Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (ι → A⸨X⸩)) :
    ∃ g : GL ι A⸨X⸩, g • standard A⟦X⟧ A⸨X⸩ ι = Λ :=
  exists_GL_smul_standard_eq (Submonoid.powers PowerSeries.X) Λ

open HahnSeries in
/-- Over `F × F`, the unit `(X, 1)` of `(F × F)⸨X⸩`, which is `X` in the first factor and `1` in
the second, sends the standard lattice of rank one to `X F⟦X⟧ × F⟦X⟧`. This lattice is free, but
its pole order differs on the two components of `Spec (F × F)`. -/
example {F : Type*} [CommRing F] (y : Fin 1 → (F × F)⸨X⸩) :
    let u : ((F × F)⸨X⸩)ˣ :=
      ⟨single 1 (1, 0) + single 0 (0, 1), single (-1) (1, 0) + single 0 (0, 1),
        by simp [add_mul, mul_add, single_mul_single, Prod.mk_zero_zero, ← HahnSeries.single_add,
          add_comm, Prod.mk_one_one],
        by simp [add_mul, mul_add, single_mul_single, Prod.mk_zero_zero, ← HahnSeries.single_add,
          Prod.mk_one_one]⟩
    y ∈ GeneralLinearGroup.diagonal (fun _ : Fin 1 ↦ u) • standard (F × F)⟦X⟧ (F × F)⸨X⸩ (Fin 1) ↔
      (∀ m < 1, ((y 0).coeff m).1 = 0) ∧ ∀ m < 0, ((y 0).coeff m).2 = 0 := by
  intro u
  rw [mem_GL_smul, ← map_inv, GeneralLinearGroup.coe_diagonal_apply, mem_standard,
    Fin.forall_fin_one]
  simp only [mulVec_diagonal, Pi.inv_apply]
  have hmem (f : (F × F)⸨X⸩) :
      f ∈ Set.range (algebraMap (F × F)⟦X⟧ (F × F)⸨X⸩) ↔ ∀ m < 0, f.coeff m = 0 := by
    simp_rw [Set.mem_range, LaurentSeries.coe_algebraMap]
    exact TauCeti.LaurentSeries.mem_lattice_zero_iff.symm.trans
      TauCeti.LaurentSeries.mem_lattice_iff
  -- `u⁻¹` multiplies the first component by `X⁻¹` and fixes the second.
  have hcoeff (m : ℤ) : ((u⁻¹ : ((F × F)⸨X⸩)ˣ) * y 0 : (F × F)⸨X⸩).coeff m =
      (((y 0).coeff (m + 1)).1, ((y 0).coeff m).2) := by
    simp [u, add_mul, coeff_single_mul, Prod.ext_iff]
  simp only [hmem, hcoeff, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
  refine ⟨fun h ↦ ⟨fun m hm ↦ ?_, fun m hm ↦ (h m hm).2⟩, fun h m hm ↦ ⟨h.1 _ (by omega), h.2 m hm⟩⟩
  simpa using (h (m - 1) (by omega)).1

end Checks

end TauCeti.ProjectiveLattice
