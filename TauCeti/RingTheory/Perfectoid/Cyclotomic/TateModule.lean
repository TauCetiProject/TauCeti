/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import TauCeti.Algebra.Module.Torsion.TateModule
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.RootSystem
public import TauCeti.RingTheory.Perfectoid.PreTilt.Map
import TauCeti.Algebra.Module.Equiv.SpanSingleton
import TauCeti.LinearAlgebra.TensorProduct.Cyclic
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
`TauCeti.PadicTateTwist.finrank`). The element `ε` is a generator, since its first level is a
primitive `p`-th root of unity
(`TauCeti.PadicTateTwist.bijective_toSpanSingleton_of_proj_one_ne_zero`): `c ↦ c • ε` is a
`ℤ_p`-linear isomorphism `ℤ_[p] ≃ₗ[ℤ_[p]] TateModule p (Additive Aˣ)`
(`TauCeti.PreTilt.padicIntEquivTateModule`).

## Main definitions and results

* `TauCeti.PreTilt.tateSubgroup`: the tilt units untilting to one, with the constructor
  `PreTilt.toTateSubgroup` from a tilt element untilting to one.
* `TauCeti.PreTilt.tateModuleEquiv`: the isomorphism
  `Additive (tateSubgroup A p) ≃+ TateModule p (Additive Aˣ)` taking levels, characterized by
  `TauCeti.PreTilt.coe_tateModuleProj_tateModuleEquiv` and
  `TauCeti.PreTilt.untilt_iterate_tateModuleEquiv_symm`.
* `TauCeti.PreTilt.eq_smul_iff_untilt_iterate`: the `ℤ_p`-action on levels.
* `PreTilt.IsPrimitiveRootSystem.toTateSubgroup`: the element of `tateSubgroup A p` given by a
  primitive root system `ε`, with underlying tilt element `ε`
  (`PreTilt.IsPrimitiveRootSystem.coe_toTateSubgroup`).
* `TauCeti.PreTilt.padicIntEquivTateModule`: the Tate module is free of rank one on a primitive
  root system `ε`; it sends `c` to `c • ε` (`TauCeti.PreTilt.padicIntEquivTateModule_apply`),
  with levels `TauCeti.PreTilt.coe_tateModuleProj_padicIntEquivTateModule`.
* `PreTilt.IsPrimitiveRootSystem.span_tateModuleEquiv_eq_top`: over a domain, the element given by
  a primitive root system generates the Tate module.
* `PreTilt.IsPrimitiveRootSystem.exists_eq_tmul`: the elements of `M ⊗ ℤ_p(1)` are pure tensors with
  `ε`.
* `PreTilt.IsPrimitiveRootSystem.exists_units_smul_eq`: two primitive root systems differ by a unit
  of `ℤ_p`.

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque 223 (1994), §§1.2.2, 2.3.3.
* O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory*, §4.3.
-/

public noncomputable section

open Ideal _root_.PreTilt

open scoped TensorProduct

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

/-- The element of `tateSubgroup A p` given by a tilt element `x` with `x.untilt = 1`; `x` is a
unit because its untilt is (`PreTilt.isUnit_untilt_iff`). -/
def _root_.PreTilt.toTateSubgroup (x : PreTilt A p) (hx : x.untilt = 1) : tateSubgroup A p :=
  ⟨(isUnit_untilt_iff.mp (hx ▸ isUnit_one)).unit, by rw [mem_tateSubgroup, IsUnit.unit_spec, hx]⟩

/-- The tilt element of `x.toTateSubgroup hx` is `x`. -/
@[simp]
theorem _root_.PreTilt.coe_toTateSubgroup (x : PreTilt A p) (hx : x.untilt = 1) :
    ((x.toTateSubgroup hx : (PreTilt A p)ˣ) : PreTilt A p) = x := by
  rw [_root_.PreTilt.toTateSubgroup, Subgroup.coe_mk, IsUnit.unit_spec]

/-- The `n`-th level of a tilt unit untilting to one: the untilt of its `p ^ n`-th root, a
`p ^ n`-th root of unity in `A`. -/
private def toTateModuleLevel (n : ℕ) :
    Additive (tateSubgroup A p) →+ TateModuleLevel p (Additive Aˣ) n :=
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  AddMonoidHom.mk'
    (fun x ↦ (PadicTateTwist.levelAddEquivRootsOfUnity n).symm <| .ofMul <| rootsOfUnity.mkOfPowEq
      (((frobeniusEquiv (PreTilt A p) p).symm^[n]) x.toMul.val.val).untilt
      (by rw [untilt_iterate_frobeniusEquiv_symm_pow, mem_tateSubgroup.mp x.toMul.property]))
    fun x y ↦ PadicTateTwist.tateModuleLevel_ext <| by
      simp only [PadicTateTwist.coe_levelAddEquivRootsOfUnity_symm, toMul_ofMul,
        rootsOfUnity.coe_mkOfPowEq, toMul_add, AddSubgroup.coe_add, Units.val_mul,
        Subgroup.coe_mul, iterate_map_mul, map_mul]

private theorem coe_toTateModuleLevel (n : ℕ) (x : Additive (tateSubgroup A p)) :
    ((toTateModuleLevel n x : Additive Aˣ).toMul : A) =
      (((frobeniusEquiv (PreTilt A p) p).symm^[n]) x.toMul.val.val).untilt := by
  simp only [toTateModuleLevel, AddMonoidHom.mk'_apply,
    PadicTateTwist.coe_levelAddEquivRootsOfUnity_symm, toMul_ofMul, rootsOfUnity.coe_mkOfPowEq]

/-- The levels of a tilt unit untilting to one, as an element of the Tate module of `A`. -/
private def toTateModule : Additive (tateSubgroup A p) →+ TateModule p (Additive Aˣ) :=
  TateModule.lift toTateModuleLevel fun n ↦ AddMonoidHom.ext fun x ↦
    PadicTateTwist.tateModuleLevel_ext <| by
      simp only [AddMonoidHom.comp_apply, tateModuleTransition_apply, toMul_nsmul,
        Units.val_pow_eq_pow_val, coe_toTateModuleLevel]
      exact untilt_iterate_frobeniusEquiv_symm_succ_pow _ n

private theorem coe_tateModuleProj_toTateModule (x : Additive (tateSubgroup A p)) (n : ℕ) :
    ((TateModule.proj n (toTateModule x) : Additive Aˣ).toMul : A) =
      (((frobeniusEquiv (PreTilt A p) p).symm^[n]) x.toMul.val.val).untilt := by
  rw [toTateModule, ← AddMonoidHom.comp_apply, TateModule.proj_lift, coe_toTateModuleLevel]

/-- The tilt unit untilting to one whose levels are those of `y`, built by `PreTilt.ofRoots`. -/
private def ofTateModule (y : TateModule p (Additive Aˣ)) : Additive (tateSubgroup A p) :=
  -- the levels of `y` form a compatible system of `p`-power roots
  have hf (n : ℕ) : ((TateModule.proj (n + 1) y : Additive Aˣ).toMul : A) ^ p =
      ((TateModule.proj n y : Additive Aˣ).toMul : A) := by
    rw [← Units.val_pow_eq_pow_val, PadicTateTwist.coe_tateModuleProj_succ_pow]
  .ofMul <| (ofRoots (fun n ↦ ((TateModule.proj n y : Additive Aˣ).toMul : A)) hf).toTateSubgroup
    (by
      rw [untilt_ofRoots]
      -- the zeroth level is a first root of unity
      rw [TateModule.coe_proj_zero, toMul_zero, Units.val_one])

private theorem untilt_iterate_ofTateModule (y : TateModule p (Additive Aˣ)) (n : ℕ) :
    (((frobeniusEquiv (PreTilt A p) p).symm^[n]) (ofTateModule y).toMul.val.val).untilt =
      ((TateModule.proj n y : Additive Aˣ).toMul : A) := by
  simp only [ofTateModule, toMul_ofMul, _root_.PreTilt.coe_toTateSubgroup, untilt_iterate_ofRoots]

variable (A p) in
/-- The Tate module of `A` is the group of tilt units untilting to one, written additively: an
element goes to its levels, the untilts of its `p ^ n`-th roots, and a compatible system of
`p`-power roots of unity comes from `PreTilt.ofRoots`. -/
def tateModuleEquiv : Additive (tateSubgroup A p) ≃+ TateModule p (Additive Aˣ) :=
  .mk' ⟨toTateModule, ofTateModule,
    fun x ↦ Additive.toMul.injective <| Subtype.ext <| Units.ext <|
      ext_untilt_iterate fun n ↦ by
        rw [untilt_iterate_ofTateModule, coe_tateModuleProj_toTateModule],
    fun y ↦ PadicTateTwist.ext_coe_tateModuleProj fun n ↦ by
      rw [coe_tateModuleProj_toTateModule, untilt_iterate_ofTateModule]⟩
    (map_add toTateModule)

/-- The `n`-th level of `tateModuleEquiv A p x` is the untilt of the `p ^ n`-th root of `x`. -/
@[simp]
theorem coe_tateModuleProj_tateModuleEquiv (x : Additive (tateSubgroup A p)) (n : ℕ) :
    ((TateModule.proj n (tateModuleEquiv A p x) : Additive Aˣ).toMul : A) =
      (((frobeniusEquiv (PreTilt A p) p).symm^[n]) x.toMul.val.val).untilt :=
  coe_tateModuleProj_toTateModule x n

/-- Applying a ring homomorphism level by level to a Tate system corresponds to applying
the induced map of tilts to its tilt unit. -/
theorem _root_.RingHom.map_tateModuleEquiv {B : Type*} [CommRing B] [Fact ¬IsUnit (p : B)]
    [IsAdicComplete (span {(p : B)}) B] (f : A →+* B) (x : Additive (tateSubgroup A p)) :
    TateModule.map (Units.map f.toMonoidHom).toAdditive (tateModuleEquiv A p x) =
      tateModuleEquiv B p (.ofMul ((PreTilt.map p f x.toMul.val.val).toTateSubgroup
        (by rw [untilt_natural, mem_tateSubgroup.mp x.toMul.property, map_one]))) := by
  apply PadicTateTwist.ext_coe_tateModuleProj
  intro n
  simp only [MonoidHom.coe_tateModuleProj_map_unitsMap, RingHom.coe_toMonoidHom,
    coe_tateModuleProj_tateModuleEquiv, toMul_ofMul, _root_.PreTilt.coe_toTateSubgroup]
  rw [← (PreTilt.map p f).map_iterate_frobeniusEquiv_symm p, untilt_natural]

/-- The untilt of the `p ^ n`-th root of the tilt element corresponding to `y` is the `n`-th
level of `y`. -/
@[simp]
theorem untilt_iterate_tateModuleEquiv_symm (y : TateModule p (Additive Aˣ)) (n : ℕ) :
    (((frobeniusEquiv (PreTilt A p) p).symm^[n])
      ((tateModuleEquiv A p).symm y).toMul.val.val).untilt =
      ((TateModule.proj n y : Additive Aˣ).toMul : A) := by
  rw [← coe_tateModuleProj_tateModuleEquiv, AddEquiv.apply_symm_apply]

/-- `y = c • x` exactly when every level of the tilt element corresponding to `y` is the
corresponding level for `x` raised to the residue of `c` modulo `p ^ n`. -/
theorem eq_smul_iff_untilt_iterate {x y : TateModule p (Additive Aˣ)} {c : ℤ_[p]} :
    y = c • x ↔ ∀ n, (((frobeniusEquiv (PreTilt A p) p).symm^[n])
      ((tateModuleEquiv A p).symm y).toMul.val.val).untilt =
      (((frobeniusEquiv (PreTilt A p) p).symm^[n])
        ((tateModuleEquiv A p).symm x).toMul.val.val).untilt ^ (c.toZModPow n).val := by
  simp only [untilt_iterate_tateModuleEquiv_symm, ← PadicTateTwist.coe_tateModuleProj_smul]
  exact ⟨by rintro rfl n; rfl, PadicTateTwist.ext_coe_tateModuleProj⟩

/-- Without a primitive root system, every compatible system of roots of unity is trivial. -/
theorem subsingleton_tateModule_of_not_exists_isPrimitiveRootSystem
    (he : ¬ ∃ ε : PreTilt A p, IsPrimitiveRootSystem ε) :
    Subsingleton (TateModule p (Additive Aˣ)) := by
  have hu (x : Additive (tateSubgroup A p)) (n : ℕ) :
      (((frobeniusEquiv (PreTilt A p) p).symm^[n]) x.toMul.val.val).untilt = 1 := by
    induction n with
    | zero => exact mem_tateSubgroup.mp x.toMul.property
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact of_not_not fun hn ↦ he ⟨_, ih, hn⟩
  refine ⟨fun x y ↦ ?_⟩
  apply (tateModuleEquiv A p).symm.injective
  exact Additive.toMul.injective <| Subtype.ext <| Units.ext <|
    PreTilt.ext_untilt_iterate fun n ↦ (hu _ n).trans (hu _ n).symm

section PrimitiveRootSystem

variable {ε : PreTilt A p}

/-- The element of `tateSubgroup A p` given by a primitive root system `ε`. -/
def _root_.PreTilt.IsPrimitiveRootSystem.toTateSubgroup (hε : IsPrimitiveRootSystem ε) :
    Additive (tateSubgroup A p) :=
  .ofMul (ε.toTateSubgroup hε.untilt_eq_one)

/-- The primitive system gives the additive form of the subgroup element defined by its untilt. -/
theorem _root_.PreTilt.IsPrimitiveRootSystem.toTateSubgroup_def (hε : IsPrimitiveRootSystem ε) :
    hε.toTateSubgroup = .ofMul (ε.toTateSubgroup hε.untilt_eq_one) :=
  (rfl)

/-- The tilt element of `hε.toTateSubgroup` is `ε`. -/
@[simp]
theorem _root_.PreTilt.IsPrimitiveRootSystem.coe_toTateSubgroup (hε : IsPrimitiveRootSystem ε) :
    ((hε.toTateSubgroup.toMul : (PreTilt A p)ˣ) : PreTilt A p) = ε := by
  rw [IsPrimitiveRootSystem.toTateSubgroup, toMul_ofMul, _root_.PreTilt.coe_toTateSubgroup]

variable (hε : IsPrimitiveRootSystem ε)
include hε

/-- **The Tate module is free of rank one on a primitive root system.** If `A` is a domain and
`ε` is a primitive root system, `c ↦ c • ε` is a `ℤ_p`-linear isomorphism from `ℤ_[p]` onto the
Tate module of `A`. -/
def padicIntEquivTateModule [IsDomain A] : ℤ_[p] ≃ₗ[ℤ_[p]] TateModule p (Additive Aˣ) :=
  have (n : ℕ) : HasEnoughRootsOfUnity A (p ^ n) :=
    ⟨⟨_, hε.isPrimitiveRoot_untilt_iterate_frobeniusEquiv_symm n⟩, rootsOfUnity.isCyclic _ _⟩
  LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton ℤ_[p] _ (tateModuleEquiv A p hε.toTateSubgroup))
    -- `ε` generates: its first level is a primitive `p`-th root of unity, hence not one
    (PadicTateTwist.bijective_toSpanSingleton_of_proj_one_ne_zero fun h ↦
      hε.isPrimitiveRoot_untilt_frobeniusEquiv_symm.ne_one hp.out.one_lt <| by
        simpa only [coe_tateModuleProj_tateModuleEquiv, hε.coe_toTateSubgroup,
          Function.iterate_one, ZeroMemClass.coe_zero, toMul_zero, Units.val_one] using
          congrArg (fun z : TateModuleLevel p (Additive Aˣ) 1 ↦ ((z : Additive Aˣ).toMul : A)) h)

/-- `padicIntEquivTateModule hε` sends `c` to `c • ε`. -/
theorem padicIntEquivTateModule_apply [IsDomain A] (c : ℤ_[p]) :
    padicIntEquivTateModule hε c = c • tateModuleEquiv A p hε.toTateSubgroup := by
  rw [padicIntEquivTateModule, LinearEquiv.ofBijective_apply, LinearMap.toSpanSingleton_apply]

/-- `padicIntEquivTateModule hε` sends `1` to the element of the Tate module given by `ε`. -/
@[simp]
theorem padicIntEquivTateModule_one [IsDomain A] :
    padicIntEquivTateModule hε 1 = tateModuleEquiv A p hε.toTateSubgroup := by
  rw [padicIntEquivTateModule_apply, one_smul]

/-- The element given by a primitive root system `ε` generates the Tate module of a domain. -/
theorem _root_.PreTilt.IsPrimitiveRootSystem.span_tateModuleEquiv_eq_top [IsDomain A] :
    Submodule.span ℤ_[p] {tateModuleEquiv A p hε.toTateSubgroup} = ⊤ := by
  rw [← padicIntEquivTateModule_one hε, LinearEquiv.span_singleton_apply_eq_top_iff]
  exact Ideal.span_singleton_one

/-- The rank-one basis of the Tate module given by the primitive root system `ε`. -/
def _root_.PreTilt.IsPrimitiveRootSystem.tateBasis [IsDomain A] :
    Module.Basis Unit ℤ_[p] (TateModule p (Additive Aˣ)) :=
  (Module.Basis.singleton Unit ℤ_[p]).map (padicIntEquivTateModule hε)

/-- The unique basis vector is the Tate module element represented by `ε`. -/
@[simp]
theorem _root_.PreTilt.IsPrimitiveRootSystem.tateBasis_apply [IsDomain A] (i : Unit) :
    hε.tateBasis i = tateModuleEquiv A p hε.toTateSubgroup := by
  rw [IsPrimitiveRootSystem.tateBasis, Module.Basis.map_apply, Module.Basis.singleton_apply,
    padicIntEquivTateModule_one]

/-- For every `ℤ_p`-module `M`, an element of `M ⊗ ℤ_p(1)` is a pure tensor with a given primitive
root system. -/
theorem _root_.PreTilt.IsPrimitiveRootSystem.exists_eq_tmul [IsDomain A] {M : Type*}
    [AddCommMonoid M] [Module ℤ_[p] M] (x : M ⊗[ℤ_[p]] TateModule p (Additive Aˣ)) :
    ∃ m : M, x = m ⊗ₜ tateModuleEquiv A p hε.toTateSubgroup :=
  TensorProduct.exists_eq_tmul_of_span_singleton_eq_top hε.span_tateModuleEquiv_eq_top x

/-- The `n`-th level of the image of `c` under `padicIntEquivTateModule` is the `n`-th level of
`ε` raised to the residue of `c` modulo `p ^ n`. -/
@[simp]
theorem coe_tateModuleProj_padicIntEquivTateModule [IsDomain A] (c : ℤ_[p]) (n : ℕ) :
    ((TateModule.proj n (padicIntEquivTateModule hε c) : Additive Aˣ).toMul : A) =
      (((frobeniusEquiv (PreTilt A p) p).symm^[n]) ε).untilt ^ (c.toZModPow n).val := by
  rw [padicIntEquivTateModule_apply, PadicTateTwist.coe_tateModuleProj_smul,
    coe_tateModuleProj_tateModuleEquiv, hε.coe_toTateSubgroup]

/-- Two primitive root systems of a domain differ by a unit of `ℤ_p`: the corresponding elements of
the Tate module are unit multiples of each other. -/
theorem _root_.PreTilt.IsPrimitiveRootSystem.exists_units_smul_eq [IsDomain A] {η : PreTilt A p}
    (hη : IsPrimitiveRootSystem η) :
    ∃ u : ℤ_[p]ˣ, (u : ℤ_[p]) • tateModuleEquiv A p hε.toTateSubgroup =
      tateModuleEquiv A p hη.toTateSubgroup :=
  (padicIntEquivTateModule hε).symm.exists_units_smul_eq_of_span_singleton_eq_top
    hε.span_tateModuleEquiv_eq_top hη.span_tateModuleEquiv_eq_top

end PrimitiveRootSystem

end TauCeti.PreTilt
