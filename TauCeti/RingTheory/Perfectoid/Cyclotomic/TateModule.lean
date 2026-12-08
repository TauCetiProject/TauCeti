/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Cyclotomic.RootSystem
public import Mathlib.NumberTheory.Padics.RingHoms

/-!
# The Tate module of the tilt

Let `A` be a `p`-adically complete ring in which `p` is not a unit, with tilt `A♭ = PreTilt A p`.
An element `x ∈ A♭` with `x♯ = 1` is a compatible system of `p`-power roots of unity: its `n`-th
level `(x ^ (1 / p ^ n))♯ ∈ A` satisfies `((x ^ (1 / p ^ n))♯) ^ p ^ n = 1`. These
elements form a subgroup `PreTilt.tateSubgroup A p` of the units of `A♭`, and
`PreTilt.TateModule A p` is this group written additively: the Tate module `ℤ_p(1)` of `A`
(for `A = O_C`, the limit of the groups `μ_(p^n)(C)`).

It is a `ℤ_p`-module: the `n`-th level of `c • x` is the `n`-th level of `x` raised to the
residue of `c` modulo `p ^ n` (`PreTilt.TateModule.root_smul`). If `A` is a domain
and `ε` is a primitive root system, `c ↦ c • ε` is a `ℤ_p`-linear isomorphism
`ℤ_[p] ≃ₗ[ℤ_[p]] TateModule A p` (`PreTilt.TateModule.equivOfIsPrimitiveRootSystem`), so the Tate
module is free of rank one and every element is a `ℤ_p`-multiple of `ε`.

## Main definitions and results

* `PreTilt.ofRoots f hf`: the tilt element whose `p ^ n`-th root untilts to `f n`, for a
  compatible sequence `f (n + 1) ^ p = f n` in `A`; with `PreTilt.untilt_iterate_ofRoots`.
* `PreTilt.isUnit_of_untilt_eq_one`: a tilt element untilting to one is a unit.
* `PreTilt.tateSubgroup`, `PreTilt.TateModule`, `PreTilt.TateModule.mk`,
  `PreTilt.TateModule.val`, and the levels `PreTilt.TateModule.root`, which determine an element
  (`PreTilt.TateModule.ext_root`).
* `PreTilt.TateModule.instModulePadicInt` and `PreTilt.TateModule.root_smul`.
* `PreTilt.TateModule.eq_smul_iff`: `y = c • x` exactly when every level of `y` is the
  corresponding level of `x` raised to the residue of `c`.
* `PreTilt.TateModule.equivOfIsPrimitiveRootSystem`: the Tate module is free of rank one on a
  primitive root system.

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque 223 (1994), §§1.2.2, 2.3.3.
* O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory*, §4.3.
-/

public noncomputable section

open Ideal

namespace PreTilt

variable (A : Type*) [CommRing A] (p : ℕ) [hp : Fact p.Prime] [Fact ¬IsUnit (p : A)]

section ofRoots

variable {A p}

/-- The tilt element whose `p ^ n`-th root untilts to `f n`, for a sequence `f` of compatible
`p`-power roots in `A`. -/
def ofRoots (f : ℕ → A) (hf : ∀ n, f (n + 1) ^ p = f n) : PreTilt A p :=
  equivPerfection.symm (Perfection.mapMonoidHom p (Ideal.Quotient.mk (span {(p : A)})) ⟨f, hf⟩)

@[simp]
theorem coeff_ofRoots (f : ℕ → A) (hf : ∀ n, f (n + 1) ^ p = f n) (n : ℕ) :
    coeff n (ofRoots f hf) = Ideal.Quotient.mk (span {(p : A)}) (f n) := by
  rw [ofRoots, coeff_equivPerfection_symm]
  -- the coordinates of `Perfection.mapMonoidHom φ f` are the `φ (f n)`
  rfl

/-- The `p ^ n`-th root of `ofRoots f hf` is `ofRoots` of the shifted sequence. -/
theorem iterate_frobeniusEquiv_symm_ofRoots (f : ℕ → A) (hf : ∀ n, f (n + 1) ^ p = f n)
    (n : ℕ) :
    ((frobeniusEquiv (PreTilt A p) p).symm^[n]) (ofRoots f hf) =
      ofRoots (fun m ↦ f (m + n)) (fun m ↦ by rw [Nat.add_right_comm]; exact hf _) := by
  ext m
  rw [coeff_iterate_frobeniusEquiv_symm, coeff_ofRoots, coeff_ofRoots]

variable [IsAdicComplete (span {(p : A)}) A]

/-- `ofRoots f hf` untilts to `f 0`. -/
@[simp]
theorem untilt_ofRoots (f : ℕ → A) (hf : ∀ n, f (n + 1) ^ p = f n) : (ofRoots f hf).untilt = f 0 :=
  (untilt_equivPerfection_symm _).trans Perfection.teichmuller₀_mapMonoidHom_idealQuotientMk

/-- The `p ^ n`-th root of `ofRoots f hf` untilts to `f n`. -/
@[simp]
theorem untilt_iterate_ofRoots (f : ℕ → A) (hf : ∀ n, f (n + 1) ^ p = f n) (n : ℕ) :
    (((frobeniusEquiv (PreTilt A p) p).symm^[n]) (ofRoots f hf)).untilt = f n := by
  rw [iterate_frobeniusEquiv_symm_ofRoots, untilt_ofRoots, zero_add]

/-- A tilt element is determined by the untilts of its `p`-power roots. -/
theorem ext_untilt_iterate {x y : PreTilt A p}
    (h : ∀ n, (((frobeniusEquiv (PreTilt A p) p).symm^[n]) x).untilt =
      (((frobeniusEquiv (PreTilt A p) p).symm^[n]) y).untilt) : x = y := by
  ext n
  rw [coeff_eq_mk_untilt_iterate, coeff_eq_mk_untilt_iterate, h]

/-- A tilt element untilting to one is a unit. -/
theorem isUnit_of_untilt_eq_one {x : PreTilt A p} (hx : x.untilt = 1) : IsUnit x :=
  isUnit_of_map_unit (coeff 0) x (by rw [← mk_untilt_eq_coeff_zero, hx, map_one]; exact isUnit_one)

/-- The untilt of the `p ^ n`-th root of an element untilting to one is a `p ^ n`-th root of
unity. -/
theorem untilt_iterate_pow_eq_one {x : PreTilt A p} (hx : x.untilt = 1) (n : ℕ) :
    (((frobeniusEquiv (PreTilt A p) p).symm^[n]) x).untilt ^ p ^ n = 1 := by
  rw [untilt_iterate_frobeniusEquiv_symm_pow, hx]

end ofRoots

variable [IsAdicComplete (span {(p : A)}) A]

/-- The units of the tilt untilting to one: the compatible systems of `p`-power roots of unity
in `A`. -/
def tateSubgroup : Subgroup (PreTilt A p)ˣ :=
  (Units.map (untilt : PreTilt A p →* A)).ker

variable {A p} in
@[simp]
theorem mem_tateSubgroup {u : (PreTilt A p)ˣ} :
    u ∈ tateSubgroup A p ↔ (u : PreTilt A p).untilt = 1 := by
  rw [tateSubgroup, MonoidHom.mem_ker, Units.ext_iff, Units.coe_map, Units.val_one]

/-- The Tate module `ℤ_p(1)` of `A`: the compatible systems of `p`-power roots of unity in `A`,
as tilt elements untilting to one, written additively. -/
abbrev TateModule : Type _ := Additive (tateSubgroup A p)

namespace TateModule

variable {A p}

/-- The tilt element underlying an element of the Tate module. -/
def val (x : TateModule A p) : PreTilt A p := ((x.toMul : tateSubgroup A p) : (PreTilt A p)ˣ)

/-- The element of the Tate module given by a tilt element untilting to one. -/
def mk (x : PreTilt A p) (hx : x.untilt = 1) : TateModule A p :=
  .ofMul ⟨(isUnit_of_untilt_eq_one hx).unit, mem_tateSubgroup.mpr hx⟩

@[simp]
theorem val_mk (x : PreTilt A p) (hx : x.untilt = 1) : (mk x hx).val = x :=
  -- the unit of `IsUnit.unit` has underlying element `x` by definition
  (rfl)

@[simp]
theorem untilt_val (x : TateModule A p) : x.val.untilt = 1 :=
  mem_tateSubgroup.mp x.toMul.property

theorem val_injective : Function.Injective (val : TateModule A p → PreTilt A p) :=
  fun _ _ h ↦ Additive.toMul.injective (Subtype.ext (Units.ext h))

@[simp]
theorem val_zero : (0 : TateModule A p).val = 1 :=
  -- zero of `Additive G` is the one of `G`
  (rfl)

@[simp]
theorem val_add (x y : TateModule A p) : (x + y).val = x.val * y.val :=
  -- addition in `Additive G` is multiplication in `G`
  (rfl)

/-- The `n`-th level of `x`: the untilt of the `p ^ n`-th root of `x`, a `p ^ n`-th root of unity
in `A` (`PreTilt.TateModule.root_pow_eq_one`). -/
def root (x : TateModule A p) (n : ℕ) : A :=
  (((frobeniusEquiv (PreTilt A p) p).symm^[n]) x.val).untilt

/-- The defining formula of `PreTilt.TateModule.root`. -/
theorem root_def (x : TateModule A p) (n : ℕ) :
    x.root n = (((frobeniusEquiv (PreTilt A p) p).symm^[n]) x.val).untilt := (rfl)

/-- The levels of `mk x hx` are the untilts of the `p`-power roots of `x`. -/
@[simp]
theorem root_mk (x : PreTilt A p) (hx : x.untilt = 1) (n : ℕ) :
    (mk x hx).root n = (((frobeniusEquiv (PreTilt A p) p).symm^[n]) x).untilt := (rfl)

/-- The `n`-th level is a `p ^ n`-th root of unity. -/
theorem root_pow_eq_one (x : TateModule A p) (n : ℕ) : x.root n ^ p ^ n = 1 :=
  untilt_iterate_pow_eq_one x.untilt_val n

/-- The levels are compatible: the `p`-th power of the `(n + 1)`-st level is the `n`-th. -/
theorem root_succ_pow (x : TateModule A p) (n : ℕ) : x.root (n + 1) ^ p = x.root n :=
  untilt_iterate_frobeniusEquiv_symm_succ_pow _ n

/-- An element of the Tate module is determined by its levels. -/
theorem ext_root {x y : TateModule A p} (h : ∀ n, x.root n = y.root n) : x = y :=
  val_injective (PreTilt.ext_untilt_iterate h)

@[simp]
theorem root_zero (n : ℕ) : (0 : TateModule A p).root n = 1 := by
  rw [root_def, val_zero, iterate_map_one, map_one]

@[simp]
theorem root_add (x y : TateModule A p) (n : ℕ) : (x + y).root n = x.root n * y.root n := by
  rw [root_def, val_add, iterate_map_mul, map_mul, root_def, root_def]

/-- Powers of the `n`-th level only depend on the exponent modulo `p ^ n`. -/
theorem root_pow_congr (x : TateModule A p) (n : ℕ) {a b : ℕ} (h : (a : ZMod (p ^ n)) = b) :
    x.root n ^ a = x.root n ^ b :=
  pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff a b _).mp h) (x.root_pow_eq_one n)

instance instSMulPadicInt : SMul ℤ_[p] (TateModule A p) where
  smul c x := mk (ofRoots (fun n ↦ x.root n ^ (c.toZModPow n).val) fun n ↦ by
      rw [← pow_mul, mul_comm, pow_mul, root_succ_pow]
      refine x.root_pow_congr n ?_
      rw [ZMod.natCast_val, PadicInt.cast_toZModPow _ _ n.le_succ, ZMod.natCast_zmod_val])
    (by simp [root_def])

/-- The `n`-th level of `c • x` is the `n`-th level of `x` raised to the residue of `c` modulo
`p ^ n`. -/
@[simp]
theorem root_smul (c : ℤ_[p]) (x : TateModule A p) (n : ℕ) :
    (c • x).root n = x.root n ^ (c.toZModPow n).val :=
  untilt_iterate_ofRoots _ _ n

/-- `y = c • x` exactly when every level of `y` is the corresponding level of `x` raised to the
residue of `c`. -/
theorem eq_smul_iff {x y : TateModule A p} {c : ℤ_[p]} :
    y = c • x ↔ ∀ n, y.root n = x.root n ^ (c.toZModPow n).val :=
  ⟨by rintro rfl n; exact root_smul c x n, fun h ↦ ext_root fun n ↦ by rw [h, root_smul]⟩

instance instModulePadicInt : Module ℤ_[p] (TateModule A p) where
  one_smul x := ext_root fun n ↦ by
    rw [root_smul, map_one]
    conv_rhs => rw [← pow_one (x.root n)]
    exact x.root_pow_congr n (by simp)
  mul_smul c d x := ext_root fun n ↦ by
    rw [root_smul, root_smul, root_smul, ← pow_mul]
    exact x.root_pow_congr n (by simp [mul_comm])
  smul_zero c := ext_root fun n ↦ by simp
  smul_add c x y := ext_root fun n ↦ by simp [mul_pow]
  add_smul c d x := ext_root fun n ↦ by
    rw [root_add, root_smul, root_smul, root_smul, ← pow_add]
    exact x.root_pow_congr n (by simp)
  zero_smul x := ext_root fun n ↦ by simp

section PrimitiveRootSystem

variable {ε : PreTilt A p} (hε : IsPrimitiveRootSystem ε)
include hε

/-- For a primitive root system `ε`, `c ↦ c • ε` is injective on `ℤ_[p]`. -/
theorem smul_mk_injective :
    Function.Injective fun c : ℤ_[p] ↦ c • mk ε hε.untilt_eq_one := by
  intro c d h
  refine PadicInt.ext_of_toZModPow.mp fun n ↦ ?_
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have h' := congrArg (root · n) h
  simp only [root_smul, root_mk] at h'
  exact ZMod.val_injective _ <|
    (hε.isPrimitiveRoot_untilt_iterate_frobeniusEquiv_symm n).pow_inj (ZMod.val_lt _)
      (ZMod.val_lt _) h'

/-- If `A` is a domain, every element of the Tate module is a `ℤ_p`-multiple of a primitive root
system `ε`. -/
theorem exists_eq_smul_mk [IsDomain A] (y : TateModule A p) :
    ∃ c : ℤ_[p], y = c • mk ε hε.untilt_eq_one := by
  set ε' := mk ε hε.untilt_eq_one
  have hζ n : IsPrimitiveRoot (ε'.root n) (p ^ n) :=
    hε.isPrimitiveRoot_untilt_iterate_frobeniusEquiv_symm n
  have hne n : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  choose i hi hpow using fun n ↦
    have := hne n
    (hζ n).eq_pow_of_pow_eq_one (y.root_pow_eq_one n)
  -- the exponents are compatible: `i (n + 1) ≡ i n` modulo `p ^ n`
  have hcompat (n : ℕ) : (p : ℤ) ^ n ∣ (i (n + 1) : ℤ) - i n := by
    have hpow' : ε'.root n ^ (i (n + 1) % p ^ n) = ε'.root n ^ i n := calc
      _ = ε'.root n ^ i (n + 1) := (pow_eq_pow_mod _ (hζ n).pow_eq_one).symm
      _ = (ε'.root (n + 1) ^ i (n + 1)) ^ p := by
        rw [← pow_mul, mul_comm, pow_mul, root_succ_pow]
      _ = _ := by rw [hpow, root_succ_pow, hpow]
    have hmod := (hζ n).pow_inj (Nat.mod_lt _ (pow_pos hp.out.pos n)) (hi n) hpow'
    exact_mod_cast (Nat.modEq_iff_dvd (n := p ^ n) (a := i n) (b := i (n + 1))).mp
      (by rw [Nat.ModEq, hmod, Nat.mod_eq_of_lt (hi n)])
  refine ⟨PadicInt.ofIntSeq _ (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub (fun n ↦ (i n : ℤ)) p
    hcompat), eq_smul_iff.mpr fun n ↦ ?_⟩
  have := hne n
  rw [← hpow n]
  refine ε'.root_pow_congr n ?_
  rw [ZMod.natCast_zmod_val, PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub _ _ hcompat,
    Int.cast_natCast]

/-- **The Tate module is free of rank one.** If `A` is a domain and `ε` is a primitive root
system, `c ↦ c • ε` is a `ℤ_p`-linear isomorphism from `ℤ_[p]` onto the Tate module. -/
def equivOfIsPrimitiveRootSystem [IsDomain A] : ℤ_[p] ≃ₗ[ℤ_[p]] TateModule A p :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℤ_[p] _ (mk ε hε.untilt_eq_one))
    ⟨smul_mk_injective hε, fun y ↦ (exists_eq_smul_mk hε y).imp fun _ h ↦ h.symm⟩

@[simp]
theorem equivOfIsPrimitiveRootSystem_apply [IsDomain A] (c : ℤ_[p]) :
    equivOfIsPrimitiveRootSystem hε c = c • mk ε hε.untilt_eq_one :=
  -- `LinearMap.toSpanSingleton` sends `c` to `c • ε` by definition
  (rfl)

end PrimitiveRootSystem

end TateModule

end PreTilt
