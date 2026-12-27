/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Module.CoefficientWindow
public import TauCeti.RingTheory.LaurentSeries.Rescale
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Rescaling module-valued Laurent series and their finite jets

Dilation by a unit acts on degree `i` by its `i`-th power, including negative degrees.
This action is semilinear over Laurent series and power series. It commutes with
coefficient extension on finite windows. The inverse limit comparison is in the completion file.
-/

public noncomputable section

open scoped PowerSeries LaurentSeries TensorProduct
open HahnModule

namespace HahnModule

open TauCeti.HahnModule

variable {R : Type*} [CommSemiring R] (V : Type*) [AddCommMonoid V] [Module R V]

open LinearMap.GeneralLinearGroup in
/-- For a unit `q`, substitution `X ↦ qX` multiplies each coefficient of degree `i` by
`q ^ i`. The resulting linear automorphisms form a multiplicative family. -/
def rescale : Rˣ →* (HahnModule ℤ R V ≃ₗ[R] HahnModule ℤ R V) :=
  let e : HahnSeries ℤ V ≃ₗ[R] HahnModule ℤ R V := ofLinearEquiv R
  let transport := ((generalLinearEquiv R _).symm.trans (congrLinearEquiv e)).trans
    (generalLinearEquiv R _)
  transport.toMonoidHom.comp (HahnSeries.twistLinearEquiv.comp (zpowersMulHom Rˣ).toMonoidHom)

@[simp]
theorem rescale_symm (q : Rˣ) : (rescale V q).symm = rescale V q⁻¹ := by
  apply LinearEquiv.ext
  intro x
  rw [map_inv, LinearEquiv.coe_inv]

variable {V}

open LinearMap.GeneralLinearGroup in
/-- Under the identification with Hahn series, dilation twists by the powers of `q`. -/
theorem rescale_apply (q : Rˣ) (x : HahnModule ℤ R V) :
    rescale V q x = of R (HahnSeries.twistLinearEquiv (zpowersHom Rˣ q) ((of R).symm x)) := by
  simp [rescale, generalLinearEquiv, zpowersMulHom]

@[simp]
theorem coeff_rescale (q : Rˣ) (x : HahnModule ℤ R V) (i : ℤ) :
    ((of R).symm (rescale V q x)).coeff i = (↑(q ^ i) : R) • ((of R).symm x).coeff i := by
  simp [rescale_apply]

/-- On scalar series, module dilation agrees with the Laurent algebra automorphism. -/
@[simp]
theorem rescale_of (q : Rˣ) (f : R⸨X⸩) :
    rescale R q (of R f) = of R (TauCeti.LaurentSeries.rescale q f) := by
  apply (of R).symm.injective
  ext i
  simp [TauCeti.LaurentSeries.coeff_rescale]

/-- Dilation of a Laurent monomial multiplies its coefficient by the matching power. -/
@[simp]
theorem rescale_single (q : Rˣ) (n : ℤ) (v : V) :
    rescale V q (of R (HahnSeries.single n v)) =
      of R (HahnSeries.single n ((↑(q ^ n) : R) • v)) := by
  simp [rescale_apply]

@[simp]
theorem support_rescale (q : Rˣ) (x : HahnModule ℤ R V) :
    ((of R).symm (rescale V q x)).support = ((of R).symm x).support := by
  simp [rescale_apply]

/-- Parameter dilation is semilinear for the dilation of scalar Laurent series. -/
@[simp]
theorem rescale_smul (q : Rˣ) (p : R⸨X⸩) (x : HahnModule ℤ R V) :
    rescale V q (p • x) = TauCeti.LaurentSeries.rescale q p • rescale V q x := by
  have he : HahnSeries.twist ((Units.coeHom R).comp (zpowersHom Rˣ q)) p =
      TauCeti.LaurentSeries.rescale q p := by
    ext i
    simp [TauCeti.LaurentSeries.coeff_rescale]
  simp only [rescale_apply, HahnSeries.twistLinearEquiv_apply, HahnSeries.of_twistLinearMap_smul,
    he]

/-- Dilation intertwines the power series action with substitution `X ↦ qX`. -/
@[simp]
theorem rescale_powerSeries_smul (q : Rˣ) (p : R⟦X⟧) (x : HahnModule ℤ R V) :
    rescale V q (p • x) = PowerSeries.rescale (q : R) p • rescale V q x := by
  rw [powerSeries_smul, powerSeries_smul, rescale_smul, TauCeti.LaurentSeries.rescale_coe]

@[simp]
theorem rescale_mem_lattice_iff (q : Rˣ) (x : HahnModule ℤ R V) (a : ℤ) :
    rescale V q x ∈ lattice R V a ↔ x ∈ lattice R V a := by
  simp only [mem_lattice_iff, coeff_rescale, IsUnit.smul_eq_zero (Units.isUnit _)]

end HahnModule

namespace TauCeti.HahnModule

open LinearMap

variable {R : Type*} [CommSemiring R] (V : Type*) [AddCommMonoid V] [Module R V]


/-- Dilation by a unit q acts on the lattice with lower bound a by substituting qX for X. -/
def powerSeriesLatticeRescale (q : Rˣ) (a : ℤ) :
    powerSeriesLattice R V a ≃ₗ[R] powerSeriesLattice R V a where
  toFun x := ⟨rescale V q x.val, by
    simpa only [mem_powerSeriesLattice, rescale_mem_lattice_iff] using x.property⟩
  invFun x := ⟨rescale V q⁻¹ x.val, by
    simpa only [mem_powerSeriesLattice, rescale_mem_lattice_iff] using x.property⟩
  left_inv x := Subtype.ext (by
    simpa only [rescale_symm] using (rescale V q).symm_apply_apply x.val)
  right_inv x := Subtype.ext (by
    simpa only [rescale_symm] using (rescale V q).apply_symm_apply x.val)
  map_add' x y := Subtype.ext (map_add (rescale V q) x.val y.val)
  map_smul' r x := Subtype.ext (map_smul (rescale V q) r x.val)

@[simp]
theorem powerSeriesLatticeRescale_apply (q : Rˣ) (a : ℤ) (x : powerSeriesLattice R V a) :
    (powerSeriesLatticeRescale V q a x).val = rescale V q x.val := (rfl)

@[simp]
theorem powerSeriesLatticeRescale_symm (q : Rˣ) (a : ℤ) :
    (powerSeriesLatticeRescale V q a).symm = powerSeriesLatticeRescale V q⁻¹ a := by
  apply LinearEquiv.ext
  intro x
  rfl

@[simp]
theorem powerSeriesLatticeRescale_one (a : ℤ) :
    powerSeriesLatticeRescale V (1 : Rˣ) a = LinearEquiv.refl R _ := by
  apply LinearEquiv.ext
  intro x
  apply Subtype.ext
  rw [powerSeriesLatticeRescale_apply, map_one, LinearEquiv.one_eq_refl, LinearEquiv.refl_apply,
    LinearEquiv.refl_apply]

theorem powerSeriesLatticeRescale_mul (q r : Rˣ) (a : ℤ) :
    powerSeriesLatticeRescale V (q * r) a =
      (powerSeriesLatticeRescale V r a).trans (powerSeriesLatticeRescale V q a) := by
  apply LinearEquiv.ext
  intro x
  apply Subtype.ext
  rw [powerSeriesLatticeRescale_apply, map_mul, LinearEquiv.mul_eq_trans, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, powerSeriesLatticeRescale_apply, powerSeriesLatticeRescale_apply]

/-- Dilation on a lattice is semilinear over the power series ring with respect to
`PowerSeries.rescale q`. -/
@[simp]
theorem powerSeriesLatticeRescale_smul (q : Rˣ) (a : ℤ) (p : R⟦X⟧) (x : powerSeriesLattice R V a) :
    powerSeriesLatticeRescale V q a (p • x) =
      PowerSeries.rescale (q : R) p • powerSeriesLatticeRescale V q a x := by
  apply Subtype.ext
  rw [powerSeriesLatticeRescale_apply, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
    powerSeriesLatticeRescale_apply, rescale_powerSeries_smul]

section Windows
variable {S : Type*} [CommRing S] (W : Type*) [AddCommGroup W] [Module S W]

/-- Dilation on a finite window, also when the window crosses degree zero. -/
def latticeQuotientRescale (q : Sˣ) (a b : ℤ) :
    latticeQuotient S W a b ≃ₗ[S] latticeQuotient S W a b :=
  let e := latticeQuotientEquiv S W a b
  let d : (Finset.Ico a b → W) ≃ₗ[S] (Finset.Ico a b → W) :=
    LinearEquiv.piCongrRight fun k ↦ LinearEquiv.smulOfUnit (q ^ (k : ℤ))
  e.trans (d.trans e.symm)

@[simp]
theorem latticeQuotientEquiv_rescale (q : Sˣ) (a b : ℤ) (x : latticeQuotient S W a b)
    (k : Finset.Ico a b) :
    latticeQuotientEquiv S W a b (latticeQuotientRescale W q a b x) k =
      (↑(q ^ (k : ℤ)) : S) • latticeQuotientEquiv S W a b x k := by
  simp [latticeQuotientRescale, LinearEquiv.smulOfUnit, Units.smul_def]

/-- Dilation acts on representatives by rescaling the Laurent series. -/
@[simp]
theorem latticeQuotientRescale_mk (q : Sˣ) (a b : ℤ) (x : lattice S W a) :
    latticeQuotientRescale W q a b (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨rescale W q x.val,
        (rescale_mem_lattice_iff q _ a).mpr x.property⟩ := by
  apply (latticeQuotientEquiv S W a b).injective
  funext k
  simp only [latticeQuotientEquiv_rescale, latticeQuotientEquiv_mk, coeff_rescale]

/-- Restricting the upper bound commutes with dilation. -/
theorem latticeQuotientProjection_rescale (q : Sˣ) (a : ℤ) {b c : ℤ} (h : b ≤ c)
    (x : latticeQuotient S W a c) :
    latticeQuotientProjection S W a h (latticeQuotientRescale W q a c x) =
      latticeQuotientRescale W q a b (latticeQuotientProjection S W a h x) := by
  induction x using Submodule.Quotient.induction_on with
  | _ y => rw [latticeQuotientRescale_mk, latticeQuotientProjection_mk,
      latticeQuotientProjection_mk, latticeQuotientRescale_mk]

/-- Relaxing the lower bound commutes with dilation. -/
theorem latticeQuotientInclusion_rescale (q : Sˣ) {a b : ℤ} (h : a ≤ b) (c : ℤ)
    (x : latticeQuotient S W b c) :
    latticeQuotientInclusion S W h c (latticeQuotientRescale W q b c x) =
      latticeQuotientRescale W q a c (latticeQuotientInclusion S W h c x) := by
  induction x using Submodule.Quotient.induction_on with
  | _ y => rw [latticeQuotientRescale_mk, latticeQuotientInclusion_mk,
      latticeQuotientInclusion_mk, latticeQuotientRescale_mk]

/-- Window dilation is semilinear for rescaling the scalar power series. -/
@[simp]
theorem latticeQuotientRescale_smul (q : Sˣ) (a b : ℤ) (p : S⟦X⟧)
    (x : latticeQuotient S W a b) :
    latticeQuotientRescale W q a b (p • x) =
      PowerSeries.rescale (q : S) p • latticeQuotientRescale W q a b x := by
  induction x using Submodule.Quotient.induction_on with
  | _ y =>
    rw [smul_latticeQuotient_mk, latticeQuotientRescale_mk, latticeQuotientRescale_mk,
      smul_latticeQuotient_mk]
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    exact rescale_powerSeries_smul q p y.val

@[simp]
theorem latticeQuotientRescale_one (a b : ℤ) :
    latticeQuotientRescale W (1 : Sˣ) a b = LinearEquiv.refl S _ := by
  apply LinearEquiv.ext
  intro x
  apply (latticeQuotientEquiv S W a b).injective
  funext k
  simp

theorem latticeQuotientRescale_mul (q r : Sˣ) (a b : ℤ) :
    latticeQuotientRescale W (q * r) a b =
      (latticeQuotientRescale W r a b).trans (latticeQuotientRescale W q a b) := by
  apply LinearEquiv.ext
  intro x
  apply (latticeQuotientEquiv S W a b).injective
  funext k
  simp [mul_zpow, mul_smul]

@[simp]
theorem latticeQuotientRescale_symm (q : Sˣ) (a b : ℤ) :
    (latticeQuotientRescale W q a b).symm = latticeQuotientRescale W q⁻¹ a b := by
  apply LinearEquiv.ext
  intro x
  apply (latticeQuotientRescale W q a b).injective
  rw [LinearEquiv.apply_symm_apply, ← LinearEquiv.trans_apply, ← latticeQuotientRescale_mul,
    mul_inv_cancel, latticeQuotientRescale_one, LinearEquiv.refl_apply]

/-- Passing to a finite jet intertwines the two dilations. -/
theorem latticeJet_rescale (q : Sˣ) (a : ℤ) (n : ℕ) (x : powerSeriesLattice S W a) :
    latticeJet S W a n (powerSeriesLatticeRescale W q a x) =
      latticeQuotientRescale W q a (a + n) (latticeJet S W a n x) := by
  apply (latticeQuotientEquiv S W a (a + n)).injective
  funext k
  rw [latticeQuotientEquiv_rescale, latticeQuotientEquiv_latticeJet,
    latticeQuotientEquiv_latticeJet]
  simp only [powerSeriesLatticeRescale_apply, coeff_rescale]

variable (A : Type*) [CommRing A] [Algebra S A]

/-- Rescaling before extension of scalars agrees with rescaling by the image unit. -/
theorem latticeQuotientBaseChange_comp_rescale (q : Sˣ) (a b : ℤ) :
    (latticeQuotientBaseChange S W A a b).toLinearMap.comp
        ((latticeQuotientRescale W q a b).toLinearMap.baseChange A) =
      (latticeQuotientRescale (A ⊗[S] W) (Units.map (algebraMap S A) q) a b).toLinearMap.comp
        (latticeQuotientBaseChange S W A a b).toLinearMap := by
  refine LinearMap.ext_one_tmul fun x ↦ ?_
  apply (latticeQuotientEquiv A (A ⊗[S] W) a b).injective
  funext k
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.baseChange_tmul,
    latticeQuotientEquiv_baseChange_tmul, latticeQuotientEquiv_rescale, ← map_zpow,
    Units.coe_map, MonoidHom.coe_ofClass, IsScalarTower.algebraMap_smul, TensorProduct.tmul_smul]

/-- The finite base change comparison intertwines the two dilations on every tensor. -/
theorem latticeQuotientBaseChange_rescale (q : Sˣ) (a b : ℤ)
    (x : A ⊗[S] latticeQuotient S W a b) :
    latticeQuotientBaseChange S W A a b
        ((latticeQuotientRescale W q a b).toLinearMap.baseChange A x) =
      latticeQuotientRescale (A ⊗[S] W) (Units.map (algebraMap S A) q) a b
        (latticeQuotientBaseChange S W A a b x) :=
  LinearMap.congr_fun (latticeQuotientBaseChange_comp_rescale W A q a b) x

variable {U : Type*} [AddCommGroup U] [Module S U] {W}

/-- Dilation commutes with a coefficient map on all module-valued Laurent series. -/
theorem _root_.LinearMap.hahnModuleMap_rescale (f : W →ₗ[S] U) (q : Sˣ)
    (x : HahnModule ℤ S W) :
    f.hahnModuleMap (rescale W q x) = rescale U q (f.hahnModuleMap x) := by
  apply (of S).symm.injective
  ext i
  simp only [LinearMap.coeff_hahnModuleMap, coeff_rescale, map_smul]

/-- A coefficient map intertwines the dilations on the two lattices. -/
theorem _root_.LinearMap.powerSeriesLatticeMap_rescale (f : W →ₗ[S] U) (q : Sˣ) (a : ℤ)
    (x : powerSeriesLattice S W a) :
    powerSeriesLatticeMap f a (powerSeriesLatticeRescale W q a x) =
      powerSeriesLatticeRescale U q a (powerSeriesLatticeMap f a x) := by
  apply Subtype.ext
  rw [powerSeriesLatticeMap_apply, powerSeriesLatticeRescale_apply,
    powerSeriesLatticeRescale_apply, powerSeriesLatticeMap_apply,
    f.hahnModuleMap_rescale]

/-- On any finite window, changing coefficients commutes with dilation. -/
theorem _root_.LinearMap.latticeQuotientMap_rescale (f : W →ₗ[S] U) (q : Sˣ) (a b : ℤ)
    (x : latticeQuotient S W a b) :
    latticeQuotientMap f a b (latticeQuotientRescale W q a b x) =
      latticeQuotientRescale U q a b (latticeQuotientMap f a b x) := by
  apply (latticeQuotientEquiv S U a b).injective
  funext k
  simp only [latticeQuotientEquiv_map, latticeQuotientEquiv_rescale, map_smul]

end Windows
end TauCeti.HahnModule
