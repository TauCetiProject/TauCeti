/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Big.NonUnital
public import TauCeti.RingTheory.WittVector.Big.PowerSeries.Infinite

/-!
# The power-series comparison over nonunital rings

For a nonunital commutative ring `R`, full big Witt vectors are additively isomorphic to
the constant-one units of `(ℤ ⋉ R)⟦X⟧` that reduce to `1` under the augmentation. This
is the restriction of the unital comparison to the two augmentation kernels.
-/

public section

namespace TauCeti.NonUnitalBigWittVector

open PowerSeries

variable {R : Type*} [NonUnitalCommRing R]

private theorem map_powerSeriesEquiv_fst (x : NonUnitalBigWittVector ⊤ R) :
    oneUnits.map (R := Unitization ℤ R) (S := ℤ) ↑(Unitization.fstHom ℤ R)
      (BigWitt.powerSeriesEquiv (Unitization ℤ R) (toBigWitt x)).toMul = 1 :=
  (BigWitt.map_powerSeriesEquiv (R := Unitization ℤ R) (S := ℤ)
    ↑(Unitization.fstHom ℤ R) (toBigWitt x)).trans
    (congrArg (fun y ↦ (BigWitt.powerSeriesEquiv ℤ y).toMul) (map_fst_toBigWitt x) |>.trans
      (by rw [map_zero, toMul_zero]))

private noncomputable def powerSeriesHom :
    NonUnitalBigWittVector ⊤ R →+
      Additive ((oneUnits.map (R := Unitization ℤ R) (S := ℤ) ↑(Unitization.fstHom ℤ R)).ker) where
  toFun x := Additive.ofMul
    ⟨(BigWitt.powerSeriesEquiv (Unitization ℤ R) (toBigWitt x)).toMul,
      MonoidHom.mem_ker.mpr (map_powerSeriesEquiv_fst x)⟩
  map_zero' := by
    apply Additive.toMul.injective
    apply Subtype.ext
    simp only [toMul_ofMul, toMul_zero, Subgroup.coe_one, map_zero]
  map_add' x y := by
    apply Additive.toMul.injective
    rw [toMul_add]
    apply Subtype.ext
    simp only [toMul_ofMul, Subgroup.coe_mul, map_add, toMul_add]

private theorem powerSeriesHom_bijective : Function.Bijective (powerSeriesHom (R := R)) := by
  constructor
  · intro x y h
    apply toBigWitt_injective
    apply (BigWitt.powerSeriesEquiv (Unitization ℤ R)).injective
    exact Additive.toMul.injective (congrArg (fun u ↦ u.toMul.val) h)
  · intro u
    let x := (BigWitt.powerSeriesEquiv (Unitization ℤ R)).symm (Additive.ofMul u.toMul.val)
    have hx : (BigWitt.powerSeriesEquiv (Unitization ℤ R) x).toMul = u.toMul.val := by
      simp [x]
    have hzero : BigWittVector.map (R := Unitization ℤ R) (R' := ℤ)
        ↑(Unitization.fstHom ℤ R) x = 0 := by
      apply (BigWitt.powerSeriesEquiv ℤ).injective
      apply Additive.toMul.injective
      rw [← BigWitt.map_powerSeriesEquiv, hx, map_zero, toMul_zero]
      exact u.toMul.property
    obtain ⟨y, hy⟩ := (mem_range_toBigWitt x).mpr hzero
    refine ⟨y, Additive.toMul.injective ?_⟩
    apply Subtype.ext
    simpa only [powerSeriesHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, toMul_ofMul, hy] using hx

/-- The full big Witt comparison on the augmentation kernel of the integral unitization. -/
noncomputable def powerSeriesEquiv (R : Type*) [NonUnitalCommRing R] :
    NonUnitalBigWittVector ⊤ R ≃+
      Additive ((oneUnits.map (R := Unitization ℤ R) (S := ℤ) ↑(Unitization.fstHom ℤ R)).ker) :=
  AddEquiv.ofBijective powerSeriesHom powerSeriesHom_bijective

/-- The nonunital comparison agrees with the unital comparison after inclusion. -/
@[simp] theorem powerSeriesEquiv_apply (x : NonUnitalBigWittVector ⊤ R) :
    (powerSeriesEquiv R x).toMul.val =
      (BigWitt.powerSeriesEquiv (Unitization ℤ R) (toBigWitt x)).toMul := (rfl)

end TauCeti.NonUnitalBigWittVector
