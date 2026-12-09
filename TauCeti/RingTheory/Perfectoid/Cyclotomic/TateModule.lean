/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Torsion.TateModule
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.RootSystem
import TauCeti.RingTheory.RootsOfUnity.PadicTateTwist

/-!
# The Tate module of the tilt

Let `A` be a `p`-adically complete ring in which `p` is not a unit, with tilt `A♭ = PreTilt A p`.
The Tate module `ℤ_p(1)` of `A` is `TauCeti.TateModule p (Additive Aˣ)`, the limit of the groups
`μ_(p^n)(A)` of `p ^ n`-th roots of unity, with its `ℤ_p`-module structure. This file describes it
through the tilt. An element `x ∈ A♭` with `x♯ = 1` is a compatible system of `p`-power roots of
unity: its `n`-th level `(x ^ (1 / p ^ n))♯ ∈ A` is a `p ^ n`-th root of unity. These elements
form a subgroup `TauCeti.PreTilt.tateSubgroup A p` of the units of `A♭`, and taking levels is an
isomorphism `TauCeti.PreTilt.tateModuleEquiv` from it onto the Tate module of `A`.

Under this isomorphism `y = c • x` exactly when every level of `y` is the corresponding level of
`x` raised to the residue of `c` modulo `p ^ n` (`TauCeti.PreTilt.eq_smul_iff_untilt_iterate`).
If `A` is a domain and `ε` is a primitive root system, `A` has enough `p`-power roots of unity, so
its Tate module is free of rank one (`TauCeti.PadicTateTwist.nonempty_linearEquiv`,
`TauCeti.PadicTateTwist.finrank`). The element `ε` is a generator: `c ↦ c • ε` is a `ℤ_p`-linear
isomorphism `ℤ_[p] ≃ₗ[ℤ_[p]] TateModule p (Additive Aˣ)`
(`TauCeti.PreTilt.padicIntEquivTateModule`).

## Main definitions and results

* `TauCeti.PreTilt.tateSubgroup`: the tilt units untilting to one.
* `TauCeti.PreTilt.tateModuleEquiv`: the isomorphism
  `Additive (tateSubgroup A p) ≃+ TateModule p (Additive Aˣ)` taking levels, characterized by
  `TauCeti.PreTilt.val_proj_tateModuleEquiv` and
  `TauCeti.PreTilt.untilt_iterate_tateModuleEquiv_symm`.
* `TauCeti.PreTilt.eq_smul_iff_untilt_iterate`: the `ℤ_p`-action on levels.
* `PreTilt.IsPrimitiveRootSystem.toTateSubgroup`: the element of `tateSubgroup A p` given by a
  primitive root system `ε`, with underlying tilt element `ε`
  (`PreTilt.IsPrimitiveRootSystem.val_toTateSubgroup`).
* `TauCeti.PreTilt.padicIntEquivTateModule`: the Tate module is free of rank one on a primitive
  root system `ε`; it sends `c` to `c • ε` (`TauCeti.PreTilt.padicIntEquivTateModule_apply`),
  with levels `TauCeti.PreTilt.val_proj_padicIntEquivTateModule`.

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque 223 (1994), §§1.2.2, 2.3.3.
* O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory*, §4.3.
-/

public noncomputable section

open Ideal _root_.PreTilt

namespace TauCeti.PreTilt

variable (A : Type*) [CommRing A] (p : ℕ) [hp : Fact p.Prime] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (span {(p : A)}) A]

/-- The units of the tilt untilting to one: the compatible systems of `p`-power roots of unity
in `A`. -/
def tateSubgroup : Subgroup (PreTilt A p)ˣ :=
  (Units.map (untilt : PreTilt A p →* A)).ker

variable {A p} in
@[simp]
theorem mem_tateSubgroup {u : (PreTilt A p)ˣ} :
    u ∈ tateSubgroup A p ↔ (u : PreTilt A p).untilt = 1 := by
  rw [tateSubgroup, MonoidHom.mem_ker, Units.ext_iff, Units.coe_map, Units.val_one]

variable {A p}

omit hp [Fact ¬IsUnit (p : A)] [IsAdicComplete (span {(p : A)}) A] in
/-- An element of a level of the Tate module of `A` is determined by its value in `A`. -/
private theorem tateModuleLevel_ext {n : ℕ} {a b : TateModuleLevel p (Additive Aˣ) n}
    (h : ((a : Additive Aˣ).toMul : A) = ((b : Additive Aˣ).toMul : A)) : a = b :=
  Subtype.ext <| Additive.toMul.injective <| Units.ext h

omit hp [Fact ¬IsUnit (p : A)] [IsAdicComplete (span {(p : A)}) A] in
/-- An element of the Tate module of `A` is determined by its levels in `A`. -/
private theorem tateModule_ext_val {y z : TateModule p (Additive Aˣ)}
    (h : ∀ n, ((TateModule.proj n y : Additive Aˣ).toMul : A) =
      ((TateModule.proj n z : Additive Aˣ).toMul : A)) : y = z :=
  TateModule.ext fun n ↦ tateModuleLevel_ext (h n)

/-- The `n`-th level of a tilt unit untilting to one: the untilt of its `p ^ n`-th root, a
`p ^ n`-th root of unity in `A`. -/
private def toTateModuleLevel (n : ℕ) :
    Additive (tateSubgroup A p) →+ TateModuleLevel p (Additive Aˣ) n :=
  AddMonoidHom.mk'
    (fun x ↦ ⟨.ofMul (Units.ofPowEqOne _ _
      (by rw [untilt_iterate_frobeniusEquiv_symm_pow, mem_tateSubgroup.mp x.toMul.property])
      (pow_ne_zero n hp.out.ne_zero)), by
        rw [AddSubgroup.torsionBy.nsmul_iff, ← ofMul_pow, Units.pow_ofPowEqOne, ofMul_one]⟩)
    fun x y ↦ tateModuleLevel_ext <| by
      simp only [toMul_add, toMul_ofMul, AddSubgroup.coe_add, Units.val_mul,
        Units.val_ofPowEqOne, Subgroup.coe_mul, iterate_map_mul, map_mul]

private theorem val_toTateModuleLevel (n : ℕ) (x : Additive (tateSubgroup A p)) :
    ((toTateModuleLevel n x : Additive Aˣ).toMul : A) =
      (((frobeniusEquiv (PreTilt A p) p).symm^[n]) x.toMul.val.val).untilt := by
  simp only [toTateModuleLevel, AddMonoidHom.mk'_apply, toMul_ofMul, Units.val_ofPowEqOne]

/-- The levels of a tilt unit untilting to one, as an element of the Tate module of `A`. -/
private def toTateModule : Additive (tateSubgroup A p) →+ TateModule p (Additive Aˣ) :=
  TateModule.lift toTateModuleLevel fun n ↦ AddMonoidHom.ext fun x ↦ tateModuleLevel_ext <| by
    simp only [AddMonoidHom.comp_apply, tateModuleTransition_apply, toMul_nsmul,
      Units.val_pow_eq_pow_val, val_toTateModuleLevel]
    exact untilt_iterate_frobeniusEquiv_symm_succ_pow _ n

private theorem val_proj_toTateModule (x : Additive (tateSubgroup A p)) (n : ℕ) :
    ((TateModule.proj n (toTateModule x) : Additive Aˣ).toMul : A) =
      (((frobeniusEquiv (PreTilt A p) p).symm^[n]) x.toMul.val.val).untilt := by
  rw [toTateModule, ← AddMonoidHom.comp_apply, TateModule.proj_lift, val_toTateModuleLevel]

/-- The tilt unit untilting to one whose levels are those of `y`, built by `PreTilt.ofRoots`. -/
private def ofTateModule (y : TateModule p (Additive Aˣ)) : Additive (tateSubgroup A p) :=
  -- the levels of `y` form a compatible system of `p`-power roots
  have hf (n : ℕ) : ((TateModule.proj (n + 1) y : Additive Aˣ).toMul : A) ^ p =
      ((TateModule.proj n y : Additive Aˣ).toMul : A) := by
    rw [← Units.val_pow_eq_pow_val, PadicTateTwist.coe_tateModuleProj_succ_pow]
  .ofMul ⟨((isUnit_untilt_iff
    (x := ofRoots (fun n ↦ ((TateModule.proj n y : Additive Aˣ).toMul : A)) hf)).mp
      (by rw [untilt_ofRoots]; exact Units.isUnit _)).unit, by
      rw [mem_tateSubgroup, IsUnit.unit_spec, untilt_ofRoots]
      -- the zeroth level is a first root of unity
      have h : (TateModule.proj 0 y : Additive Aˣ) = 0 := by
        simpa using AddSubgroup.torsionBy.nsmul_iff.mp (TateModule.proj 0 y).property
      rw [h, toMul_zero, Units.val_one]⟩

private theorem untilt_iterate_ofTateModule (y : TateModule p (Additive Aˣ)) (n : ℕ) :
    (((frobeniusEquiv (PreTilt A p) p).symm^[n]) (ofTateModule y).toMul.val.val).untilt =
      ((TateModule.proj n y : Additive Aˣ).toMul : A) := by
  simp only [ofTateModule, toMul_ofMul, IsUnit.unit_spec, untilt_iterate_ofRoots]

variable (A p) in
/-- The Tate module of `A` is the group of tilt units untilting to one, written additively: an
element goes to its levels, the untilts of its `p ^ n`-th roots, and a compatible system of
`p`-power roots of unity comes from `PreTilt.ofRoots`. -/
def tateModuleEquiv : Additive (tateSubgroup A p) ≃+ TateModule p (Additive Aˣ) :=
  .mk' ⟨toTateModule, ofTateModule,
    fun x ↦ Additive.toMul.injective <| Subtype.ext <| Units.ext <|
      ext_untilt_iterate fun n ↦ by rw [untilt_iterate_ofTateModule, val_proj_toTateModule],
    fun y ↦ tateModule_ext_val fun n ↦ by
      rw [val_proj_toTateModule, untilt_iterate_ofTateModule]⟩
    (map_add toTateModule)

/-- The `n`-th level of `tateModuleEquiv A p x` is the untilt of the `p ^ n`-th root of `x`. -/
@[simp]
theorem val_proj_tateModuleEquiv (x : Additive (tateSubgroup A p)) (n : ℕ) :
    ((TateModule.proj n (tateModuleEquiv A p x) : Additive Aˣ).toMul : A) =
      (((frobeniusEquiv (PreTilt A p) p).symm^[n]) x.toMul.val.val).untilt :=
  val_proj_toTateModule x n

/-- The untilt of the `p ^ n`-th root of the tilt element corresponding to `y` is the `n`-th
level of `y`. -/
@[simp]
theorem untilt_iterate_tateModuleEquiv_symm (y : TateModule p (Additive Aˣ)) (n : ℕ) :
    (((frobeniusEquiv (PreTilt A p) p).symm^[n])
      ((tateModuleEquiv A p).symm y).toMul.val.val).untilt =
      ((TateModule.proj n y : Additive Aˣ).toMul : A) := by
  rw [← val_proj_tateModuleEquiv, AddEquiv.apply_symm_apply]

omit [Fact ¬IsUnit (p : A)] [IsAdicComplete (span {(p : A)}) A] in
/-- The `n`-th level of `c • y` is the `n`-th level of `y` raised to the residue of `c` modulo
`p ^ n`. -/
private theorem val_proj_smul (c : ℤ_[p]) (y : TateModule p (Additive Aˣ)) (n : ℕ) :
    ((TateModule.proj n (c • y) : Additive Aˣ).toMul : A) =
      ((TateModule.proj n y : Additive Aˣ).toMul : A) ^ (c.toZModPow n).val := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rw [TateModule.proj_smul, TateModule.coe_zmod_smul, toMul_nsmul, Units.val_pow_eq_pow_val]

/-- `y = c • x` exactly when every level of the tilt element corresponding to `y` is the
corresponding level for `x` raised to the residue of `c` modulo `p ^ n`. -/
theorem eq_smul_iff_untilt_iterate {x y : TateModule p (Additive Aˣ)} {c : ℤ_[p]} :
    y = c • x ↔ ∀ n, (((frobeniusEquiv (PreTilt A p) p).symm^[n])
      ((tateModuleEquiv A p).symm y).toMul.val.val).untilt =
      (((frobeniusEquiv (PreTilt A p) p).symm^[n])
        ((tateModuleEquiv A p).symm x).toMul.val.val).untilt ^ (c.toZModPow n).val := by
  simp only [untilt_iterate_tateModuleEquiv_symm, ← val_proj_smul]
  exact ⟨by rintro rfl n; rfl, tateModule_ext_val⟩

section PrimitiveRootSystem

variable {ε : PreTilt A p}

/-- The element of `tateSubgroup A p` given by a primitive root system `ε`. -/
def _root_.PreTilt.IsPrimitiveRootSystem.toTateSubgroup (hε : IsPrimitiveRootSystem ε) :
    Additive (tateSubgroup A p) :=
  .ofMul ⟨(isUnit_untilt_iff.mp (hε.untilt_eq_one ▸ isUnit_one)).unit, by
    rw [mem_tateSubgroup, IsUnit.unit_spec, hε.untilt_eq_one]⟩

/-- The tilt element of `hε.toTateSubgroup` is `ε`. -/
@[simp]
theorem _root_.PreTilt.IsPrimitiveRootSystem.val_toTateSubgroup (hε : IsPrimitiveRootSystem ε) :
    ((hε.toTateSubgroup.toMul : (PreTilt A p)ˣ) : PreTilt A p) = ε := by
  rw [IsPrimitiveRootSystem.toTateSubgroup, toMul_ofMul, Subgroup.coe_mk, IsUnit.unit_spec]

variable (hε : IsPrimitiveRootSystem ε)
include hε

/-- If `A` is a domain, `c ↦ c • ε` is a bijection from `ℤ_[p]` onto the Tate module of `A`. The
Tate module is free of rank one (`TauCeti.PadicTateTwist.nonempty_linearEquiv`), and `ε` is a
generator: otherwise it would lie in `p` times the Tate module, so its first level, a primitive
`p`-th root of unity, would be one. -/
private theorem bijective_toSpanSingleton_toTateSubgroup [IsDomain A] :
    Function.Bijective
      (LinearMap.toSpanSingleton ℤ_[p] _ (tateModuleEquiv A p hε.toTateSubgroup)) := by
  have (n : ℕ) : HasEnoughRootsOfUnity A (p ^ n) :=
    ⟨⟨_, hε.isPrimitiveRoot_untilt_iterate_frobeniusEquiv_symm n⟩, rootsOfUnity.isCyclic _ _⟩
  obtain ⟨φ⟩ := PadicTateTwist.nonempty_linearEquiv p A
  set e := tateModuleEquiv A p hε.toTateSubgroup
  have hu : IsUnit (φ e) := by
    by_contra h
    obtain ⟨v, hv⟩ := (PadicInt.norm_lt_one_iff_dvd _).mp
      (PadicInt.mem_nonunits.mp (mem_nonunits_iff.mpr h))
    have h1 : TateModule.proj 1 e = 0 := TateModule.proj_eq_zero_iff.mpr
      ⟨φ.symm v, by rw [pow_one, ← Nat.cast_smul_eq_nsmul ℤ_[p], ← map_smul φ.symm, smul_eq_mul,
        ← hv, LinearEquiv.symm_apply_apply]⟩
    have h1' := congrArg (fun z : TateModuleLevel p (Additive Aˣ) 1 ↦ ((z : Additive Aˣ).toMul : A))
      h1
    simp only [e, val_proj_tateModuleEquiv, hε.val_toTateSubgroup, Function.iterate_one,
      ZeroMemClass.coe_zero, toMul_zero, Units.val_one] at h1'
    exact hε.isPrimitiveRoot_untilt_frobeniusEquiv_symm.ne_one hp.out.one_lt h1'
  convert φ.symm.bijective.comp (Units.mulRight hu.unit).bijective using 1
  funext c
  simp only [LinearMap.toSpanSingleton_apply, Function.comp_apply, Units.mulRight_apply,
    IsUnit.unit_spec]
  rw [← smul_eq_mul, map_smul, LinearEquiv.symm_apply_apply]

/-- **The Tate module is free of rank one on a primitive root system.** If `A` is a domain and
`ε` is a primitive root system, `c ↦ c • ε` is a `ℤ_p`-linear isomorphism from `ℤ_[p]` onto the
Tate module of `A`. -/
def padicIntEquivTateModule [IsDomain A] : ℤ_[p] ≃ₗ[ℤ_[p]] TateModule p (Additive Aˣ) :=
  LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton ℤ_[p] _ (tateModuleEquiv A p hε.toTateSubgroup))
    (bijective_toSpanSingleton_toTateSubgroup hε)

/-- `padicIntEquivTateModule hε` sends `c` to `c • ε`. -/
theorem padicIntEquivTateModule_apply [IsDomain A] (c : ℤ_[p]) :
    padicIntEquivTateModule hε c = c • tateModuleEquiv A p hε.toTateSubgroup := by
  rw [padicIntEquivTateModule, LinearEquiv.ofBijective_apply, LinearMap.toSpanSingleton_apply]

/-- `padicIntEquivTateModule hε` sends `1` to the element of the Tate module given by `ε`. -/
@[simp]
theorem padicIntEquivTateModule_one [IsDomain A] :
    padicIntEquivTateModule hε 1 = tateModuleEquiv A p hε.toTateSubgroup := by
  rw [padicIntEquivTateModule_apply, one_smul]

/-- The `n`-th level of the image of `c` under `padicIntEquivTateModule` is the `n`-th level of
`ε` raised to the residue of `c` modulo `p ^ n`. -/
@[simp]
theorem val_proj_padicIntEquivTateModule [IsDomain A] (c : ℤ_[p]) (n : ℕ) :
    ((TateModule.proj n (padicIntEquivTateModule hε c) : Additive Aˣ).toMul : A) =
      (((frobeniusEquiv (PreTilt A p) p).symm^[n]) ε).untilt ^ (c.toZModPow n).val := by
  rw [padicIntEquivTateModule_apply, val_proj_smul, val_proj_tateModuleEquiv,
    hε.val_toTateSubgroup]

end PrimitiveRootSystem

end TauCeti.PreTilt
