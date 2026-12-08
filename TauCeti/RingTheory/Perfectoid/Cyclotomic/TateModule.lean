/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Torsion.TateModule
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.RootSystem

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
If `A` is a domain and `ε` is a primitive root system, `c ↦ c • ε` is a `ℤ_p`-linear isomorphism
`ℤ_[p] ≃ₗ[ℤ_[p]] TateModule p (Additive Aˣ)` (`TauCeti.PreTilt.equivOfIsPrimitiveRootSystem`), so
the Tate module is free of rank one and every element is a `ℤ_p`-multiple of the image of `ε`.

## Main definitions and results

* `TauCeti.PreTilt.tateSubgroup`: the tilt units untilting to one.
* `TauCeti.PreTilt.tateModuleEquiv`: the isomorphism
  `Additive (tateSubgroup A p) ≃+ TateModule p (Additive Aˣ)` taking levels, characterized by
  `TauCeti.PreTilt.val_proj_tateModuleEquiv` and
  `TauCeti.PreTilt.untilt_iterate_tateModuleEquiv_symm`.
* `TauCeti.PreTilt.eq_smul_iff_untilt_iterate`: the `ℤ_p`-action on levels.
* `TauCeti.PreTilt.equivOfIsPrimitiveRootSystem`: the Tate module is free of rank one on a
  primitive root system, with levels `TauCeti.PreTilt.val_proj_equivOfIsPrimitiveRootSystem`.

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

/-- The levels of a tilt unit untilting to one, as an element of the Tate module of `A`. -/
private def toTateModule (x : Additive (tateSubgroup A p)) : TateModule p (Additive Aˣ) :=
  TateModule.mk
    (fun n ↦ ⟨.ofMul (Units.ofPowEqOne _ _
      (untilt_iterate_pow_eq_one (mem_tateSubgroup.mp x.toMul.property) n)
      (pow_ne_zero n hp.out.ne_zero)), by
        rw [AddSubgroup.torsionBy.nsmul_iff, ← ofMul_pow, Units.pow_ofPowEqOne, ofMul_one]⟩)
    fun n ↦ Subtype.ext <| Additive.toMul.injective <| Units.ext <| by
      simp only [tateModuleTransition_apply, toMul_nsmul, toMul_ofMul, Units.val_pow_eq_pow_val,
        Units.val_ofPowEqOne]
      exact untilt_iterate_frobeniusEquiv_symm_succ_pow _ n

private theorem val_proj_toTateModule (x : Additive (tateSubgroup A p)) (n : ℕ) :
    ((TateModule.proj n (toTateModule x) : Additive Aˣ).toMul : A) =
      (((frobeniusEquiv (PreTilt A p) p).symm^[n]) x.toMul.val.val).untilt := by
  simp only [toTateModule, TateModule.proj_mk, toMul_ofMul, Units.val_ofPowEqOne]

/-- The tilt unit untilting to one whose levels are those of `y`, built by `PreTilt.ofRoots`. -/
private def ofTateModule (y : TateModule p (Additive Aˣ)) : Additive (tateSubgroup A p) :=
  -- the levels of `y` form a compatible system of `p`-power roots
  have hf (n : ℕ) : ((TateModule.proj (n + 1) y : Additive Aˣ).toMul : A) ^ p =
      ((TateModule.proj n y : Additive Aˣ).toMul : A) := by
    have h := congrArg (fun z : TateModuleLevel p (Additive Aˣ) n ↦
      ((z : Additive Aˣ).toMul : A)) (TateModule.proj_succ y n)
    simp only [tateModuleTransition_apply, toMul_nsmul, Units.val_pow_eq_pow_val] at h
    exact h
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
def tateModuleEquiv : Additive (tateSubgroup A p) ≃+ TateModule p (Additive Aˣ) where
  toFun := toTateModule
  invFun := ofTateModule
  left_inv x := Additive.toMul.injective <| Subtype.ext <| Units.ext <|
    ext_untilt_iterate fun n ↦ by rw [untilt_iterate_ofTateModule, val_proj_toTateModule]
  right_inv y := TateModule.ext fun n ↦ Subtype.ext <| Additive.toMul.injective <| Units.ext <| by
    rw [val_proj_toTateModule, untilt_iterate_ofTateModule]
  map_add' x y := TateModule.ext fun n ↦ Subtype.ext <| Additive.toMul.injective <| Units.ext <| by
    simp only [val_proj_toTateModule, map_add, AddMemClass.coe_add, toMul_add, Units.val_mul,
      Subgroup.coe_mul, iterate_map_mul, map_mul]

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

/-- `y = c • x` exactly when every level of the tilt element corresponding to `y` is the
corresponding level for `x` raised to the residue of `c` modulo `p ^ n`. -/
theorem eq_smul_iff_untilt_iterate {x y : TateModule p (Additive Aˣ)} {c : ℤ_[p]} :
    y = c • x ↔ ∀ n, (((frobeniusEquiv (PreTilt A p) p).symm^[n])
      ((tateModuleEquiv A p).symm y).toMul.val.val).untilt =
      (((frobeniusEquiv (PreTilt A p) p).symm^[n])
        ((tateModuleEquiv A p).symm x).toMul.val.val).untilt ^ (c.toZModPow n).val := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hsmul (n : ℕ) : ((TateModule.proj n (c • x) : Additive Aˣ).toMul : A) =
      ((TateModule.proj n x : Additive Aˣ).toMul : A) ^ (c.toZModPow n).val := by
    rw [TateModule.proj_smul, TateModule.coe_zmod_smul, toMul_nsmul, Units.val_pow_eq_pow_val]
  simp only [untilt_iterate_tateModuleEquiv_symm, ← hsmul]
  exact ⟨by rintro rfl n; rfl, fun h ↦ TateModule.ext fun n ↦
    Subtype.ext <| Additive.toMul.injective <| Units.ext (h n)⟩

section PrimitiveRootSystem

variable {ε : PreTilt A p} (hε : IsPrimitiveRootSystem ε)
include hε

/-- The element of `tateSubgroup A p` given by a primitive root system. -/
private def tateSubgroupOf : Additive (tateSubgroup A p) :=
  .ofMul ⟨(isUnit_untilt_iff.mp (hε.untilt_eq_one ▸ isUnit_one)).unit,
    mem_tateSubgroup.mpr hε.untilt_eq_one⟩

private theorem untilt_iterate_tateSubgroupOf (n : ℕ) :
    (((frobeniusEquiv (PreTilt A p) p).symm^[n])
      (tateSubgroupOf hε).toMul.val.val).untilt =
      (((frobeniusEquiv (PreTilt A p) p).symm^[n]) ε).untilt :=
  -- the unit of `IsUnit.unit` has underlying element `ε` by definition
  (rfl)

/-- The levels of `c • ε` are those of `ε` raised to the residues of `c`. -/
private theorem untilt_iterate_smul_tateSubgroupOf (c : ℤ_[p]) (n : ℕ) :
    (((frobeniusEquiv (PreTilt A p) p).symm^[n])
      ((tateModuleEquiv A p).symm
        (c • tateModuleEquiv A p (tateSubgroupOf hε))).toMul.val.val).untilt =
      (((frobeniusEquiv (PreTilt A p) p).symm^[n]) ε).untilt ^ (c.toZModPow n).val := by
  rw [eq_smul_iff_untilt_iterate.mp rfl n, AddEquiv.symm_apply_apply,
    untilt_iterate_tateSubgroupOf]

/-- For a primitive root system `ε`, `c ↦ c • ε` is injective on `ℤ_[p]`. -/
private theorem smul_tateSubgroupOf_injective :
    Function.Injective fun c : ℤ_[p] ↦ c • tateModuleEquiv A p (tateSubgroupOf hε) := by
  intro c d h
  refine PadicInt.ext_of_toZModPow.mp fun n ↦ ?_
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have h' := untilt_iterate_smul_tateSubgroupOf hε c n
  rw [show c • _ = d • _ from h, untilt_iterate_smul_tateSubgroupOf] at h'
  exact ZMod.val_injective _ <|
    ((hε.isPrimitiveRoot_untilt_iterate_frobeniusEquiv_symm n).pow_inj (ZMod.val_lt _)
      (ZMod.val_lt _) h').symm

/-- If `A` is a domain, every element of the Tate module is a `ℤ_p`-multiple of the image of a
primitive root system `ε`. -/
private theorem exists_eq_smul_tateSubgroupOf [IsDomain A] (y : TateModule p (Additive Aˣ)) :
    ∃ c : ℤ_[p], y = c • tateModuleEquiv A p (tateSubgroupOf hε) := by
  -- `ζ n` is the `n`-th level of `ε` and `f n` the `n`-th level of `y`
  set ζ : ℕ → A := fun n ↦ (((frobeniusEquiv (PreTilt A p) p).symm^[n]) ε).untilt
  set f : ℕ → A := fun n ↦ ((TateModule.proj n y : Additive Aˣ).toMul : A)
  have hζ n : IsPrimitiveRoot (ζ n) (p ^ n) :=
    hε.isPrimitiveRoot_untilt_iterate_frobeniusEquiv_symm n
  have hne n : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have hf n : f n ^ p ^ n = 1 := by
    simp only [f, ← untilt_iterate_tateModuleEquiv_symm]
    exact untilt_iterate_pow_eq_one
      (mem_tateSubgroup.mp ((tateModuleEquiv A p).symm y).toMul.property) n
  choose i hi hpow using fun n ↦
    have := hne n
    (hζ n).eq_pow_of_pow_eq_one (hf n)
  -- the exponents are compatible: `i (n + 1) ≡ i n` modulo `p ^ n`
  have hcompat (n : ℕ) : (p : ℤ) ^ n ∣ (i (n + 1) : ℤ) - i n := by
    have hpow' : ζ n ^ (i (n + 1) % p ^ n) = ζ n ^ i n := calc
      _ = ζ n ^ i (n + 1) := (pow_eq_pow_mod _ (hζ n).pow_eq_one).symm
      _ = (ζ (n + 1) ^ i (n + 1)) ^ p := by
        rw [← pow_mul, mul_comm, pow_mul, untilt_iterate_frobeniusEquiv_symm_succ_pow]
      _ = _ := by
        simp only [hpow, f, ← untilt_iterate_tateModuleEquiv_symm,
          untilt_iterate_frobeniusEquiv_symm_succ_pow]
    have hmod := (hζ n).pow_inj (Nat.mod_lt _ (pow_pos hp.out.pos n)) (hi n) hpow'
    exact_mod_cast (Nat.modEq_iff_dvd (n := p ^ n) (a := i n) (b := i (n + 1))).mp
      (by rw [Nat.ModEq, hmod, Nat.mod_eq_of_lt (hi n)])
  refine ⟨PadicInt.ofIntSeq _ (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub (fun n ↦ (i n : ℤ)) p
    hcompat), eq_smul_iff_untilt_iterate.mpr fun n ↦ ?_⟩
  have := hne n
  rw [untilt_iterate_tateModuleEquiv_symm, AddEquiv.symm_apply_apply,
    untilt_iterate_tateSubgroupOf]
  refine (hpow n).symm.trans (pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff _ _ _).mp ?_)
    (hζ n).pow_eq_one)
  rw [ZMod.natCast_zmod_val, PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub _ _ hcompat,
    Int.cast_natCast]

/-- **The Tate module is free of rank one.** If `A` is a domain and `ε` is a primitive root
system, `c ↦ c • ε` is a `ℤ_p`-linear isomorphism from `ℤ_[p]` onto the Tate module of `A`. -/
def equivOfIsPrimitiveRootSystem [IsDomain A] : ℤ_[p] ≃ₗ[ℤ_[p]] TateModule p (Additive Aˣ) :=
  LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton ℤ_[p] _ (tateModuleEquiv A p (tateSubgroupOf hε)))
    ⟨smul_tateSubgroupOf_injective hε,
      fun y ↦ (exists_eq_smul_tateSubgroupOf hε y).imp fun _ h ↦ h.symm⟩

/-- The `n`-th level of the image of `c` under `equivOfIsPrimitiveRootSystem` is the `n`-th level
of `ε` raised to the residue of `c` modulo `p ^ n`. -/
@[simp]
theorem val_proj_equivOfIsPrimitiveRootSystem [IsDomain A] (c : ℤ_[p]) (n : ℕ) :
    ((TateModule.proj n (equivOfIsPrimitiveRootSystem hε c) : Additive Aˣ).toMul : A) =
      (((frobeniusEquiv (PreTilt A p) p).symm^[n]) ε).untilt ^ (c.toZModPow n).val := by
  rw [← untilt_iterate_tateModuleEquiv_symm, ← untilt_iterate_smul_tateSubgroupOf hε]
  -- `LinearMap.toSpanSingleton` sends `c` to `c • ε` by definition
  rfl

end PrimitiveRootSystem

end TauCeti.PreTilt
