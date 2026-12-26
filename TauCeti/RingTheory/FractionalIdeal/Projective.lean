/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PicardGroup
import TauCeti.LinearAlgebra.Dual.FiniteProjective
import TauCeti.RingTheory.FractionalIdeal.LinearEquiv
import TauCeti.RingTheory.FractionalIdeal.Operations

/-!
# Projectivity and invertibility of fractional ideals

The finite generation, projectivity and invertibility of invertible submodules give the
corresponding instances for invertible fractional ideals. These let fractional ideals represent
objects in the category of finite projective modules, and hence classes in projective `K₀`, and
make them invertible modules in the sense of the Picard group.
Conversely, a nonzero fractional ideal in a fraction field is invertible whenever its underlying
module is projective, without assuming finite generation. This identifies projectivity with
invertibility for nonzero fractional ideals and gives invertibility of nonzero finitely generated
ideals when finite torsion-free modules are projective.
The corresponding integral-ideal statement is `Ideal.moduleInvertible_of_ne_bot`: a nonzero
projective ideal of a domain is an invertible module.
Over a Dedekind domain every nonzero fractional ideal is invertible, so every fractional ideal is
projective, and hence so is every integral ideal (`Ideal.projective`); a nonzero integral ideal is
an invertible module (`Module.Invertible.nonZeroDivisors_ideal`).
-/

public section

namespace FractionalIdeal

variable {R P : Type*} [CommRing R] {S : Submonoid R} [CommRing P] [Algebra R P]

/-- An invertible fractional ideal is finitely generated as a module. -/
instance finite_units (I : (FractionalIdeal S P)ˣ) : Module.Finite R (I : FractionalIdeal S P) :=
  Module.Finite.of_fg (fg_unit I)

/-- An invertible fractional ideal in a faithful algebra is projective as a module. -/
instance projective_units [FaithfulSMul R P] (I : (FractionalIdeal S P)ˣ) :
    Module.Projective R (I : FractionalIdeal S P) :=
  Submodule.projective_of_isUnit ((coeSubmoduleHom S P).isUnit_map I.isUnit)

open scoped nonZeroDivisors in
/-- A nonzero fractional ideal in a fraction field whose underlying module is projective is
invertible; no finite generation hypothesis is needed. -/
theorem isUnit_of_projective {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    [IsFractionRing R K] {I : FractionalIdeal R⁰ K} (hI : I ≠ 0)
    [Module.Projective R I] : IsUnit I := by
  classical
  have : IsDomain R := (IsFractionRing.injective R K).isDomain (algebraMap R K)
  obtain ⟨r, hr, hrI⟩ := exists_ne_zero_mem_isInteger hI
  let x : I := ⟨algebraMap R K r, hrI⟩
  have hx : (x : K) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hr
  obtain ⟨n, b, φ, hb⟩ :=
    TauCeti.exists_sum_dual_smul_eq_self (R := R) (M := (I : Submodule R K)) x
  choose a ha using fun j => LinearMap.exists_coe_apply_eq_mul
    ((linearEquivOne R⁰ K).toLinearMap.comp (φ j))
  have ha' (j : Fin n) (y : I) : algebraMap R K (φ j y) = a j * y := by
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      coe_linearEquivOne_apply] using ha j y
  have hsum : ∑ j, algebraMap R K (φ j x) * (b j : K) = x := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul, Algebra.smul_def]
      using congrArg Subtype.val hb
  have hone : ∑ j, a j * (b j : K) = 1 := by
    apply mul_right_cancel₀ hx
    calc
      (∑ j, a j * (b j : K)) * x = ∑ j, algebraMap R K (φ j x) * (b j : K) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        rw [ha' j x]
        ring
      _ = x := hsum
      _ = 1 * x := (one_mul _).symm
  have hinv (j : Fin n) : a j ∈ I⁻¹ := (mem_inv_iff hI).mpr fun y hy => by
    rw [← ha' j ⟨y, hy⟩]
    exact coe_mem_one R⁰ _
  have hsum_mem : ∑ j, a j * (b j : K) ∈ I * I⁻¹ := by
    rw [← mem_coeToSubmodule]
    apply Submodule.sum_mem
    intro j _
    apply mem_coeToSubmodule.mpr
    simpa only [mul_comm (a j)] using
      FractionalIdeal.mul_mem_mul (b j).property (hinv j)
  have hone_mem : (1 : K) ∈ I * I⁻¹ := hone ▸ hsum_mem
  exact (mul_inv_cancel_iff_isUnit K).mp
    (le_antisymm (by simpa only [inv_eq] using mul_one_div_le_one) (one_le.mpr hone_mem))

/-- An invertible fractional ideal in a faithful algebra is an invertible module. -/
instance invertible_units [FaithfulSMul R P] (I : (FractionalIdeal S P)ˣ) :
    Module.Invertible R (I : FractionalIdeal S P) :=
  inferInstanceAs (Module.Invertible R
    (((coeSubmoduleHom S P).isUnit_map I.isUnit).unit : Submodule R P))

open scoped nonZeroDivisors in
/-- Every fractional ideal of a Dedekind domain is projective as a module: the zero ideal is the
zero module, and a nonzero fractional ideal is invertible. -/
instance projective {K : Type*} [Field K] [Algebra R K] [IsDedekindDomain R] [IsFractionRing R K]
    (I : FractionalIdeal R⁰ K) : Module.Projective R I := by
  rcases eq_or_ne I 0 with rfl | hI
  · have : Subsingleton (0 : FractionalIdeal R⁰ K) :=
      ⟨fun x y ↦ Subtype.ext <| by
          rw [(mem_zero_iff _).1 x.property, (mem_zero_iff _).1 y.property]⟩
    infer_instance
  · exact Units.val_mk0 hI ▸ projective_units (Units.mk0 I hI)

end FractionalIdeal

namespace Ideal

open scoped nonZeroDivisors in
/-- Every ideal of a Dedekind domain is projective as a module, being isomorphic to the
corresponding fractional ideal (`FractionalIdeal.coeIdealEquiv`). -/
instance projective {R : Type*} [CommRing R] [IsDedekindDomain R] (I : Ideal R) :
    Module.Projective R I :=
  .of_equiv (FractionalIdeal.coeIdealEquiv (S := R⁰) (P := FractionRing R) I)

open scoped nonZeroDivisors in
/-- A nonzero projective ideal of a domain is an invertible module. -/
theorem moduleInvertible_of_ne_bot {R : Type*} [CommRing R] [IsDomain R] (I : Ideal R)
    [Module.Projective R I] (hI : I ≠ ⊥) : Module.Invertible R I := by
  have : Module.Projective R (I : FractionalIdeal R⁰ (FractionRing R)) :=
    .of_equiv (FractionalIdeal.coeIdealEquiv I).symm
  exact Ideal.moduleInvertible_of_isUnit_fractionalIdeal (S := R⁰) (P := FractionRing R) I
    (FractionalIdeal.isUnit_of_projective (FractionalIdeal.coeIdeal_ne_zero.mpr hI))

end Ideal

open scoped nonZeroDivisors in
/-- A nonzero ideal of a Dedekind domain is an invertible module. -/
instance Module.Invertible.nonZeroDivisors_ideal {R : Type*} [CommRing R] [IsDedekindDomain R]
    (I : (Ideal R)⁰) : Module.Invertible R (I : Ideal R) :=
  Ideal.moduleInvertible_of_ne_bot _ (mem_nonZeroDivisors_iff_ne_zero.mp I.property)
