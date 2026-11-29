/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.PNat.Prime
public import Mathlib.Topology.Algebra.OpenSubgroup
public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Decomposition
import TauCeti.Algebra.Group.Subgroup.Pi
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.PrincipalUnits
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Level
import TauCeti.Topology.Algebra.Group.Profinite.Limit

/-!
# Units of the profinite integers

An element of the profinite integers `Additive zHat` is a unit exactly when all of its finite
reductions are units, equivalently when all of its `ℓ`-adic components are units. The product
decomposition of the profinite integers therefore restricts to a topological group isomorphism
between their unit group and the product of the groups `ℤ_[ℓ]ˣ`.

A compatible family of characters `G →* (ZMod n)ˣ` consequently assembles uniquely into a
character `G →* (Additive zHat)ˣ`. The assembled character is continuous whenever all of its
finite-level characters are continuous.

The kernels of the reductions `(Additive zHat)ˣ →* (ZMod n)ˣ` form the open principal congruence
subgroups `TauCeti.zHat.unitsCongruenceSubgroup n`, with join
`unitsCongruenceSubgroup (PNat.gcd m n) = unitsCongruenceSubgroup m ⊔ unitsCongruenceSubgroup n`
via the primewise unit decomposition.

## Main definitions

* `TauCeti.zHat.unitsEquivPiPadicInt`: the topological group isomorphism
  `(Additive zHat)ˣ ≃ₜ* ∀ ℓ : Nat.Primes, ℤ_[ℓ]ˣ`.
* `TauCeti.zHat.unitsLift`: the character into the profinite units assembled from compatible
  characters at every finite level.
* `TauCeti.zHat.unitsCongruenceSubgroup`: the principal congruence subgroup of level `n : ℕ+` in
  `(Additive zHat)ˣ`.
* `OpenSubgroup.zHatUnitsLevel`, `OpenSubgroup.zHatUnitsLevelPNat`: the minimal positive `N` with
  `unitsCongruenceSubgroup N ≤ U` for an open subgroup `U ≤ (Additive zHat)ˣ`.

## Main results

* `TauCeti.zHat.isUnit_iff_toZMod`, `TauCeti.zHat.isUnit_iff_component`: the finite-level and
  `ℓ`-adic unit criteria.
* `TauCeti.zHat.map_toZMod_unitsLift`, `TauCeti.zHat.unitsLift_unique`: the characterizing
  property of the assembled character.
* `TauCeti.zHat.continuous_unitsLift`: continuity is detected at the finite levels.
* `TauCeti.zHat.unitsMap_toZMod_surjective`: reduction of profinite units modulo every positive
  integer `n` is surjective onto `(ZMod n)ˣ`.
* `TauCeti.zHat.surjective_of_forall_surjective_unitsMap_toZMod`: a continuous map from a compact
  space into `(Additive zHat)ˣ` is surjective when it is surjective at every finite level.
* `TauCeti.zHat.unitsCongruenceSubgroup_one`, `TauCeti.zHat.unitsCongruenceSubgroup_two`,
  `TauCeti.zHat.unitsCongruenceSubgroup_le_unitsCongruenceSubgroup_of_dvd`,
  `TauCeti.zHat.mem_unitsCongruenceSubgroup_iff_forall_component`,
  `TauCeti.zHat.unitsCongruenceSubgroup_gcd_eq_sup`,
  `TauCeti.zHat.nhds_one_hasBasis_unitsCongruenceSubgroup`: level-one, level-two, divisibility,
  primewise membership, join, and neighborhood-basis laws for `unitsCongruenceSubgroup`.
* `OpenSubgroup.exists_unitsCongruenceSubgroup_le`, `OpenSubgroup.unitsCongruenceSubgroup_le_iff`,
  `OpenSubgroup.zHatUnitsLevel_top`, `OpenSubgroup.zHatUnitsLevel_eq_one_iff`,
  `OpenSubgroup.zHatUnitsLevel_dvd_of_le`,
  `OpenSubgroup.zHatUnitsLevel_unitsCongruenceSubgroup_dvd`:
  level theory for open subgroups of `(Additive zHat)ˣ`.

## References

* L. Ribes and P. Zalesskii, *Profinite Groups*, Sections 2.3 and 4.1.
-/

public section

namespace TauCeti

namespace zHat

universe u v

/-- A profinite integer is a unit exactly when each of its `ℓ`-adic components is a unit. -/
theorem isUnit_iff_component (a : Additive zHat.{u}) :
    IsUnit a ↔ ∀ (ℓ : ℕ) (_ : Fact ℓ.Prime), IsUnit (component ℓ a) := by
  constructor
  · exact fun ha ℓ _ ↦ ha.map (component ℓ)
  · intro h
    rw [← MulEquiv.isUnit_map ringEquivPiPadicInt.{u}, Pi.isUnit_iff]
    exact fun ℓ ↦ by simpa only [ringEquivPiPadicInt_apply] using h ℓ ⟨ℓ.property⟩

/-- A profinite integer is a unit exactly when its reduction modulo every positive integer is a
unit. -/
theorem isUnit_iff_toZMod (a : Additive zHat.{u}) :
    IsUnit a ↔ ∀ n : ℕ+, IsUnit (toZMod n a) := by
  refine ⟨fun ha n ↦ ha.map (toZMod n), fun h ↦ (isUnit_iff_component a).2 fun ℓ hℓ ↦ ?_⟩
  by_contra hunit
  have hdvd : (ℓ : ℤ_[ℓ]) ∣ component ℓ a :=
    PadicInt.norm_lt_one_iff_dvd _ |>.mp (PadicInt.not_isUnit_iff.mp hunit)
  have hz : PadicInt.toZModPow 1 (component ℓ a) = 0 :=
    (PadicInt.toZModPow_eq_zero_iff_dvd 1 _).2 (by simpa using hdvd)
  have hlevel : IsUnit (PadicInt.toZModPow 1 (component ℓ a)) := by
    rw [toZModPow_component]
    exact h _
  have : Nontrivial (ZMod (ℓ ^ 1)) :=
    ZMod.nontrivial_iff.mpr (by simpa using hℓ.out.ne_one)
  rw [hz] at hlevel
  exact not_isUnit_zero hlevel

/-- **The unit-group decomposition of the profinite integers.** The product decomposition
`Additive zHat ≃+* ∀ ℓ, ℤ_[ℓ]` restricts to an isomorphism of topological groups on units. -/
noncomputable def unitsEquivPiPadicInt :
    (Additive zHat.{u})ˣ ≃ₜ* ∀ ℓ : Nat.Primes, ℤ_[ℓ]ˣ :=
  let e : Additive zHat.{u} ≃ₜ* (∀ ℓ : Nat.Primes, ℤ_[ℓ]) :=
    { toMulEquiv := ringEquivPiPadicInt.toMulEquiv
      continuous_toFun := continuous_ringEquivPiPadicInt
      continuous_invFun := continuous_ringEquivPiPadicInt_symm }
  (Units.mapContinuousMulEquiv e).trans ContinuousMulEquiv.piUnits

/-- The `ℓ`-adic coordinate of the unit-group decomposition is induced by `zHat.component ℓ`. -/
@[simp]
theorem unitsEquivPiPadicInt_apply (a : (Additive zHat.{u})ˣ) (ℓ : Nat.Primes) :
    unitsEquivPiPadicInt a ℓ = Units.map (component ℓ) a := by
  rw [unitsEquivPiPadicInt, ContinuousMulEquiv.trans_apply]
  apply Units.ext
  refine (MulEquiv.val_piUnits_apply _ _).trans ?_
  rw [Units.mapContinuousMulEquiv_apply, Units.coe_map, Units.coe_map]
  exact ringEquivPiPadicInt_apply (a : Additive zHat.{u}) ℓ

/-- The `ℓ`-adic component of the inverse unit-group decomposition is the prescribed unit. -/
@[simp]
theorem component_unitsEquivPiPadicInt_symm (a : ∀ ℓ : Nat.Primes, ℤ_[ℓ]ˣ)
    (ℓ : Nat.Primes) :
    component ℓ (unitsEquivPiPadicInt.symm a : Additive zHat.{u}) = a ℓ := by
  have h := congrFun (unitsEquivPiPadicInt.apply_symm_apply a) ℓ
  rw [unitsEquivPiPadicInt_apply] at h
  exact congrArg Units.val h

section UnitsLift

variable {G : Type v} [Monoid G]
variable (χ : ∀ n : ℕ+, G →* (ZMod n)ˣ)
variable (hχ : ∀ (m n : ℕ+) (h : (n : ℕ) ∣ m) (g : G),
  ZMod.unitsMap h (χ m g) = χ n g)

include hχ

private theorem unitsCoe_compatible (g : G) (m n : ℕ+) (h : (m : ℕ) ∣ n) :
    ZMod.castHom h (ZMod m) (χ n g : ZMod n) = (χ m g : ZMod m) := by
  exact congrArg Units.val (hχ n m h g)

private noncomputable def unitsLiftValue (g : G) : Additive zHat.{u} :=
  (existsUnique_forall_toZMod_eq (fun n ↦ (χ n g : ZMod n))
    (unitsCoe_compatible χ hχ g)).exists.choose

private theorem toZMod_unitsLiftValue (g : G) (n : ℕ+) :
    toZMod n (unitsLiftValue χ hχ g) = (χ n g : ZMod n) :=
  (existsUnique_forall_toZMod_eq (fun n ↦ (χ n g : ZMod n))
    (unitsCoe_compatible χ hχ g)).exists.choose_spec n

private noncomputable def unitsLiftMonoid : G →* Additive zHat.{u} :=
  { toFun := unitsLiftValue χ hχ
    map_one' := ext_of_toZMod fun n ↦ by
      rw [toZMod_unitsLiftValue, map_one, map_one, Units.val_one]
    map_mul' := fun g g' ↦ ext_of_toZMod fun n ↦ by
      rw [toZMod_unitsLiftValue, map_mul, map_mul, toZMod_unitsLiftValue,
        toZMod_unitsLiftValue, Units.val_mul] }

private theorem unitsLiftMonoid_apply (g : G) :
    unitsLiftMonoid χ hχ g = unitsLiftValue χ hχ g := rfl

private theorem isUnit_unitsLiftMonoid (g : G) : IsUnit (unitsLiftMonoid χ hχ g) :=
  (isUnit_iff_toZMod _).2 fun n ↦ by
    simpa only [unitsLiftMonoid_apply, toZMod_unitsLiftValue] using Units.isUnit (χ n g)

/-- **Assembly of compatible finite-level characters.** A family of characters
`χ n : G →* (ZMod n)ˣ` compatible with reduction along divisibility assembles into a character
`G →* (Additive zHat)ˣ`, characterized by `zHat.map_toZMod_unitsLift`. -/
noncomputable def unitsLift : G →* (Additive zHat.{u})ˣ :=
  IsUnit.liftRight (unitsLiftMonoid χ hχ) (isUnit_unitsLiftMonoid χ hχ)

/-- The underlying profinite integer of the assembled character has the prescribed reduction
modulo `n`. -/
@[simp]
theorem toZMod_coe_unitsLift (n : ℕ+) (g : G) :
    toZMod n (unitsLift.{u, v} χ hχ g : Additive zHat.{u}) = (χ n g : ZMod n) := by
  rw [unitsLift, IsUnit.coe_liftRight]
  exact toZMod_unitsLiftValue χ hχ g n

/-- The reduction modulo `n` of the assembled character is its prescribed level-`n` character. -/
@[simp]
theorem map_toZMod_unitsLift (n : ℕ+) (g : G) :
    Units.map (toZMod.{u} n) (unitsLift.{u, v} χ hχ g) = χ n g := by
  apply Units.ext
  simp only [Units.coe_map, MonoidHom.coe_ofClass, toZMod_coe_unitsLift]

/-- The compatible finite-level reductions uniquely determine the assembled character. -/
theorem unitsLift_unique (ψ : G →* (Additive zHat.{u})ˣ)
    (hψ : ∀ (n : ℕ+) (g : G), Units.map (toZMod.{u} n) (ψ g) = χ n g) :
    ψ = unitsLift.{u, v} χ hχ := by
  apply MonoidHom.ext
  intro g
  apply Units.ext
  apply ext_of_toZMod
  intro n
  have hn := congrArg Units.val
    ((hψ n g).trans (map_toZMod_unitsLift χ hχ n g).symm)
  simp only [Units.coe_map, MonoidHom.coe_ofClass] at hn
  exact hn

/-- The assembled character is continuous whenever all of its finite-level characters are
continuous. -/
theorem continuous_unitsLift [TopologicalSpace G]
    (hcont : ∀ n : ℕ+, Continuous (χ n)) : Continuous (unitsLift.{u, v} χ hχ) := by
  apply Units.continuous_iff.mpr
  constructor
  · apply continuous_iff_forall_continuous_toZMod.mpr
    intro n
    exact (Units.continuous_val.comp (hcont n)).congr fun g ↦
      (toZMod_coe_unitsLift χ hχ n g).symm
  · apply continuous_iff_forall_continuous_toZMod.mpr
    intro n
    exact (Units.continuous_coe_inv.comp (hcont n)).congr fun g ↦ by
      simpa only [Function.comp_apply, Units.coe_map_inv, RingHom.toMonoidHom_eq_coe,
        MonoidHom.coe_ofClass] using
        congrArg Units.val (congrArg Inv.inv (map_toZMod_unitsLift χ hχ n g).symm)

end UnitsLift

/-- **Reduction of profinite units modulo `n` is surjective.** Every unit of `ℤ/nℤ` lifts to a
unit of `ℤ̂`: lifting the residue representative `a ∈ ℕ` coprime to `n` to `a` in each `ℓ`-adic
factor with `ℓ ∣ n` and to `1` in all other factors produces a profinite unit reducing to it. -/
theorem unitsMap_toZMod_surjective (n : ℕ+) :
    Function.Surjective (Units.map (toZMod.{u} n).toMonoidHom) := fun v ↦ by
  classical
  let a : ℕ := (v : ZMod n).val
  have hcop : a.Coprime n := ZMod.val_coe_unit_coprime v
  have hunit (ℓ : Nat.Primes) (hℓ : (ℓ : ℕ) ∣ n) : IsUnit (a : ℤ_[ℓ]) := by
    have : Fact (ℓ : ℕ).Prime := ⟨ℓ.property⟩
    exact PadicInt.isUnit_natCast_of_coprime (hcop.symm.coprime_dvd_left hℓ)
  let f : ∀ ℓ : Nat.Primes, ℤ_[ℓ]ˣ := fun ℓ ↦
    if hℓ : (ℓ : ℕ) ∣ n then (hunit ℓ hℓ).unit else 1
  refine ⟨unitsEquivPiPadicInt.symm f, Units.ext ?_⟩
  rw [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
  refine ZMod.eq_of_forall_cast_eq_of_prime_pow_dvd fun p k hp hk hpk ↦ ?_
  have : Fact p.Prime := ⟨hp⟩
  have hpn : p ∣ n := (dvd_pow_self p hk).trans hpk
  rw [cast_toZMod_eq_toZModPow_component n hpk,
    component_unitsEquivPiPadicInt_symm f ⟨p, hp⟩]
  simp only [f, hpn, ↓reduceDIte, IsUnit.unit_spec, map_natCast, a]
  rw [← ZMod.cast_natCast hpk, ZMod.natCast_zmod_val]

/-- **Surjectivity onto the profinite units is detected at the finite levels.** A continuous map
from a compact space into `(Additive zHat)ˣ` is surjective once each of its reductions onto
`(ZMod n)ˣ` is surjective. -/
theorem surjective_of_forall_surjective_unitsMap_toZMod {X : Type*} [TopologicalSpace X]
    [CompactSpace X] {f : X → (Additive zHat.{u})ˣ} (hf : Continuous f)
    (h : ∀ n : ℕ+, Function.Surjective fun x ↦ (Units.map (toZMod.{u} n) (f x) : (ZMod n)ˣ)) :
    Function.Surjective f := by
  intro a
  refine (exists_eq_of_forall_exists_toZMod_eq (Units.continuous_val.comp hf) a fun n ↦ ?_).imp
    fun x hx ↦ Units.ext hx
  obtain ⟨x, hx⟩ := h n (Units.map (toZMod.{u} n) a)
  refine ⟨x, ?_⟩
  simpa only [Function.comp_apply, Units.coe_map, MonoidHom.coe_ofClass] using
    congrArg Units.val hx

section Congruence

/-- The principal congruence subgroup of level `n : ℕ+` in `(Additive zHat)ˣ`, consisting of
units reducing to `1` modulo `n`. -/
noncomputable def unitsCongruenceSubgroup (n : ℕ+) : OpenSubgroup (Additive zHat.{u})ˣ where
  toSubgroup := (Units.map (toZMod.{u} n).toMonoidHom).ker
  isOpen' := (isOpen_discrete {1}).preimage (Continuous.units_map _ (continuous_toZMod n))

/-- The underlying subgroup of `unitsCongruenceSubgroup n` is the kernel of reduction modulo `n` on
units. -/
theorem toSubgroup_unitsCongruenceSubgroup (n : ℕ+) :
    (unitsCongruenceSubgroup.{u} n).toSubgroup = (Units.map (toZMod.{u} n).toMonoidHom).ker :=
  (rfl)

@[simp]
theorem mem_unitsCongruenceSubgroup_iff (n : ℕ+) (a : (Additive zHat.{u})ˣ) :
    a ∈ unitsCongruenceSubgroup.{u} n ↔ Units.map (toZMod.{u} n).toMonoidHom a = 1 :=
  Iff.rfl

/-- `unitsCongruenceSubgroup 1` is the whole unit group `(Additive zHat)ˣ`. -/
@[simp]
theorem unitsCongruenceSubgroup_one : unitsCongruenceSubgroup.{u} 1 = ⊤ :=
  OpenSubgroup.ext fun a ↦ by
    simp only [mem_unitsCongruenceSubgroup_iff, OpenSubgroup.mem_top, iff_true]
    apply Units.ext
    simp only [PNat.one_coe]
    exact Subsingleton.elim _ _

/-- `unitsCongruenceSubgroup 2` is the whole unit group `(Additive zHat)ˣ`, since `(ZMod 2)ˣ` is
trivial. -/
@[simp]
theorem unitsCongruenceSubgroup_two : unitsCongruenceSubgroup.{u} 2 = ⊤ :=
  OpenSubgroup.ext fun a ↦ by
    simp only [mem_unitsCongruenceSubgroup_iff, OpenSubgroup.mem_top, iff_true]
    apply Units.ext
    exact (by decide : ∀ x : ZMod ((2 : ℕ+) : ℕ), x ≠ 0 → x = 1) _ (Units.ne_zero _)

/-- `unitsCongruenceSubgroup n ≤ unitsCongruenceSubgroup m` whenever `m ∣ n`. -/
theorem unitsCongruenceSubgroup_le_unitsCongruenceSubgroup_of_dvd {m n : ℕ+} (h : (m : ℕ) ∣ n) :
    unitsCongruenceSubgroup.{u} n ≤ unitsCongruenceSubgroup.{u} m := by
  have hcomp : Units.map (toZMod.{u} m).toMonoidHom =
      (Units.map (ZMod.castHom h (ZMod m)).toMonoidHom).comp
        (Units.map (toZMod.{u} n).toMonoidHom) := by
    rw [← Units.map_comp]
    congr 1
    exact MonoidHom.ext fun x ↦ (cast_toZMod h x).symm
  rw [← OpenSubgroup.toSubgroup_le, toSubgroup_unitsCongruenceSubgroup,
    toSubgroup_unitsCongruenceSubgroup, hcomp, ← MonoidHom.comap_ker]
  exact MonoidHom.ker_le_comap _ _

/-- Membership in `unitsCongruenceSubgroup n` is checked prime-power by prime-power on the
`ℓ`-adic components. -/
theorem mem_unitsCongruenceSubgroup_iff_forall_component {n : ℕ+} {a : (Additive zHat.{u})ˣ} :
    a ∈ unitsCongruenceSubgroup.{u} n ↔ ∀ ℓ : Nat.Primes,
      Units.map (PadicInt.toZModPow ((n : ℕ).factorization ℓ)).toMonoidHom
        (unitsEquivPiPadicInt a ℓ) = 1 := by
  constructor
  · intro ha ℓ
    have hdvd : (ℓ : ℕ) ^ (n : ℕ).factorization ℓ ∣ n := Nat.ordProj_dvd n ℓ
    let m : ℕ+ := ⟨(ℓ : ℕ) ^ (n : ℕ).factorization ℓ, pow_pos ℓ.property.pos _⟩
    have hm := unitsCongruenceSubgroup_le_unitsCongruenceSubgroup_of_dvd (m := m) hdvd ha
    rw [mem_unitsCongruenceSubgroup_iff] at hm
    apply Units.ext
    have hval : toZMod.{u} m (a : Additive zHat.{u}) = 1 := by
      simpa [Units.coe_map] using congrArg Units.val hm
    simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      unitsEquivPiPadicInt_apply, Units.val_one]
    exact (toZModPow_component ℓ ((n : ℕ).factorization ℓ) _).trans hval
  · intro h
    rw [mem_unitsCongruenceSubgroup_iff]
    refine ZMod.units_eq_of_forall_unitsMap_eq_of_prime_pow_dvd fun p k hp _ hpk ↦ ?_
    have : Fact p.Prime := ⟨hp⟩
    have hle : k ≤ (n : ℕ).factorization p :=
      (hp.pow_dvd_iff_le_factorization n.ne_zero).mp hpk
    have hcast : ZMod.unitsMap hpk (Units.map (toZMod.{u} n).toMonoidHom a) =
        ZMod.unitsMap (pow_dvd_pow p hle)
          (Units.map (PadicInt.toZModPow ((n : ℕ).factorization p)).toMonoidHom
            (unitsEquivPiPadicInt a ⟨p, hp⟩)) := by
      apply Units.ext
      rw [unitsEquivPiPadicInt_apply a ⟨p, hp⟩]
      simp only [ZMod.unitsMap_val, Units.coe_map, MonoidHom.coe_ofClass,
        RingHom.toMonoidHom_eq_coe, cast_toZMod_eq_toZModPow_component n hpk,
        PadicInt.cast_toZModPow k _ hle]
    rw [hcast, h ⟨p, hp⟩, map_one, map_one]

/-- **Join law for principal congruence subgroups of `ℤ̂ˣ`:**
`unitsCongruenceSubgroup (PNat.gcd m n) = unitsCongruenceSubgroup m ⊔ unitsCongruenceSubgroup n`. -/
theorem unitsCongruenceSubgroup_gcd_eq_sup (m n : ℕ+) :
    unitsCongruenceSubgroup.{u} (PNat.gcd m n) =
      unitsCongruenceSubgroup.{u} m ⊔ unitsCongruenceSubgroup.{u} n := by
  have hmem (k : ℕ+) (a : (Additive zHat.{u})ˣ) :
      a ∈ unitsCongruenceSubgroup.{u} k ↔ ∀ ℓ : Nat.Primes,
        letI : Fact (ℓ : ℕ).Prime := ⟨ℓ.property⟩
        unitsEquivPiPadicInt a ℓ ∈ TauCeti.unitsPrincipal ℓ ((k : ℕ).factorization ℓ) := by
    simp only [TauCeti.mem_unitsPrincipal_iff_toZModPow]
    refine mem_unitsCongruenceSubgroup_iff_forall_component.{u}.trans (forall_congr' fun ℓ ↦ ?_)
    simp [Units.ext_iff]
  apply OpenSubgroup.toSubgroup_injective
  rw [OpenSubgroup.toSubgroup_sup]
  refine Subgroup.eq_sup_of_mulEquiv_pi_antitone unitsEquivPiPadicInt.toMulEquiv
    (fun ℓ e ↦ letI : Fact (ℓ : ℕ).Prime := ⟨ℓ.property⟩; TauCeti.unitsPrincipal ℓ e)
    (fun ℓ ↦ letI : Fact (ℓ : ℕ).Prime := ⟨ℓ.property⟩; TauCeti.unitsPrincipal_antitone ℓ)
    (a := fun ℓ ↦ (m : ℕ).factorization ℓ) (b := fun ℓ ↦ (n : ℕ).factorization ℓ)
    (hmem m) (hmem n) fun a ↦ ?_
  refine (hmem (PNat.gcd m n) a).trans (forall_congr' fun ℓ ↦ ?_)
  have hmin : ((m : ℕ).factorization ℓ) ⊓ ((n : ℕ).factorization ℓ) =
      min ((m : ℕ).factorization ℓ) ((n : ℕ).factorization ℓ) :=
    eq_min inf_le_left inf_le_right fun h₁ h₂ ↦ le_inf h₁ h₂
  have he : (PNat.gcd m n : ℕ).factorization ℓ =
      min ((m : ℕ).factorization ℓ) ((n : ℕ).factorization ℓ) := by
    rw [PNat.gcd_coe, Nat.factorization_gcd m.ne_zero n.ne_zero, Finsupp.inf_apply, hmin]
  rw [he]
  exact Iff.rfl

section
open scoped Topology

/-- The principal congruence subgroups `unitsCongruenceSubgroup n` form a neighborhood basis of
`1` in `(Additive zHat)ˣ`. -/
theorem nhds_one_hasBasis_unitsCongruenceSubgroup :
    (𝓝 (1 : (Additive zHat.{u})ˣ)).HasBasis (fun _ : ℕ+ ↦ True)
      fun n ↦ (unitsCongruenceSubgroup.{u} n : Set (Additive zHat.{u})ˣ) := by
  refine TauCeti.hasBasis_nhds_one_of_directed_of_iInf_eq_bot
    (fun m n ↦ ⟨m * n,
      unitsCongruenceSubgroup_le_unitsCongruenceSubgroup_of_dvd
        (PNat.mul_coe m n ▸ dvd_mul_right (m : ℕ) n),
      unitsCongruenceSubgroup_le_unitsCongruenceSubgroup_of_dvd
        (PNat.mul_coe m n ▸ dvd_mul_left (n : ℕ) m)⟩)
    (fun n ↦ (unitsCongruenceSubgroup.{u} n).isOpen) ?_
  ext a
  simp only [Subgroup.mem_iInf, OpenSubgroup.mem_toSubgroup, mem_unitsCongruenceSubgroup_iff,
    Subgroup.mem_bot, Units.ext_iff, Units.coe_map, MonoidHom.coe_ofClass,
    RingHom.toMonoidHom_eq_coe, Units.val_one]
  simpa only [map_one] using (ext_iff_toZMod (a := (a : Additive zHat.{u})) (b := 1)).symm

end

end Congruence

end zHat

end TauCeti

namespace OpenSubgroup

universe u

/-- Every open subgroup of `(Additive zHat)ˣ` contains a principal congruence subgroup
`unitsCongruenceSubgroup n`. -/
theorem exists_unitsCongruenceSubgroup_le (U : OpenSubgroup (Additive TauCeti.zHat.{u})ˣ) :
    ∃ n : ℕ+, TauCeti.zHat.unitsCongruenceSubgroup.{u} n ≤ U := by
  obtain ⟨n, -, hn⟩ :=
    TauCeti.zHat.nhds_one_hasBasis_unitsCongruenceSubgroup.{u}.mem_iff.mp U.mem_nhds_one
  exact ⟨n, hn⟩

/-- The **level** of an open subgroup `U` of `(Additive zHat)ˣ`: the least positive integer `N`
such that `zHat.unitsCongruenceSubgroup N ≤ U`. -/
noncomputable def zHatUnitsLevel (U : OpenSubgroup (Additive TauCeti.zHat.{u})ˣ) : ℕ :=
  U.pnatLevel TauCeti.zHat.unitsCongruenceSubgroup.{u} exists_unitsCongruenceSubgroup_le

/-- The level of an open subgroup of `(Additive zHat)ˣ` is positive. -/
theorem zHatUnitsLevel_pos (U : OpenSubgroup (Additive TauCeti.zHat.{u})ˣ) :
    0 < U.zHatUnitsLevel :=
  U.pnatLevel_pos TauCeti.zHat.unitsCongruenceSubgroup.{u} exists_unitsCongruenceSubgroup_le

/-- The level of an open subgroup of `(Additive zHat)ˣ`, bundled as a positive natural number. -/
noncomputable def zHatUnitsLevelPNat (U : OpenSubgroup (Additive TauCeti.zHat.{u})ˣ) : ℕ+ :=
  U.pnatLevelPNat TauCeti.zHat.unitsCongruenceSubgroup.{u} exists_unitsCongruenceSubgroup_le

@[simp]
theorem coe_zHatUnitsLevelPNat (U : OpenSubgroup (Additive TauCeti.zHat.{u})ˣ) :
    (U.zHatUnitsLevelPNat : ℕ) = U.zHatUnitsLevel :=
  U.coe_pnatLevelPNat TauCeti.zHat.unitsCongruenceSubgroup.{u} exists_unitsCongruenceSubgroup_le

/-- Every open subgroup of `(Additive zHat)ˣ` contains
`zHat.unitsCongruenceSubgroup U.zHatUnitsLevelPNat`. -/
theorem unitsCongruenceSubgroup_zHatUnitsLevel_le
    (U : OpenSubgroup (Additive TauCeti.zHat.{u})ˣ) :
    TauCeti.zHat.unitsCongruenceSubgroup.{u} U.zHatUnitsLevelPNat ≤ U :=
  U.apply_pnatLevel_le TauCeti.zHat.unitsCongruenceSubgroup.{u} exists_unitsCongruenceSubgroup_le

/-- `zHat.unitsCongruenceSubgroup N ≤ U` if and only if `U.zHatUnitsLevel` divides `N`. -/
theorem unitsCongruenceSubgroup_le_iff {U : OpenSubgroup (Additive TauCeti.zHat.{u})ˣ}
    {N : ℕ+} :
    TauCeti.zHat.unitsCongruenceSubgroup.{u} N ≤ U ↔ U.zHatUnitsLevel ∣ N :=
  apply_le_iff_pnatLevel_dvd
    (fun h ↦ TauCeti.zHat.unitsCongruenceSubgroup_le_unitsCongruenceSubgroup_of_dvd h)
    TauCeti.zHat.unitsCongruenceSubgroup_gcd_eq_sup

/-- The whole unit group `(Additive zHat)ˣ` has level `1`. -/
@[simp]
theorem zHatUnitsLevel_top :
    (⊤ : OpenSubgroup (Additive TauCeti.zHat.{u})ˣ).zHatUnitsLevel = 1 :=
  pnatLevel_top
    (fun h ↦ TauCeti.zHat.unitsCongruenceSubgroup_le_unitsCongruenceSubgroup_of_dvd h)
    TauCeti.zHat.unitsCongruenceSubgroup_gcd_eq_sup

/-- An open subgroup of `(Additive zHat)ˣ` has level `1` if and only if it is the whole unit
group `(Additive zHat)ˣ`. -/
@[simp]
theorem zHatUnitsLevel_eq_one_iff (U : OpenSubgroup (Additive TauCeti.zHat.{u})ˣ) :
    U.zHatUnitsLevel = 1 ↔ U = ⊤ :=
  pnatLevel_eq_one_iff
    (fun h ↦ TauCeti.zHat.unitsCongruenceSubgroup_le_unitsCongruenceSubgroup_of_dvd h)
    TauCeti.zHat.unitsCongruenceSubgroup_gcd_eq_sup TauCeti.zHat.unitsCongruenceSubgroup_one.{u} U

/-- Inclusion reverses divisibility of levels for open subgroups of `(Additive zHat)ˣ`:
if `U₁ ≤ U₂`, then `U₂.zHatUnitsLevel ∣ U₁.zHatUnitsLevel`. -/
theorem zHatUnitsLevel_dvd_of_le {U₁ U₂ : OpenSubgroup (Additive TauCeti.zHat.{u})ˣ}
    (h : U₁ ≤ U₂) : U₂.zHatUnitsLevel ∣ U₁.zHatUnitsLevel :=
  pnatLevel_dvd_of_le
    (fun hd ↦ TauCeti.zHat.unitsCongruenceSubgroup_le_unitsCongruenceSubgroup_of_dvd hd)
    TauCeti.zHat.unitsCongruenceSubgroup_gcd_eq_sup h

/-- The level of `zHat.unitsCongruenceSubgroup N` divides `N`. -/
theorem zHatUnitsLevel_unitsCongruenceSubgroup_dvd (N : ℕ+) :
    (TauCeti.zHat.unitsCongruenceSubgroup.{u} N).zHatUnitsLevel ∣ N :=
  pnatLevel_apply_dvd
    (fun hd ↦ TauCeti.zHat.unitsCongruenceSubgroup_le_unitsCongruenceSubgroup_of_dvd hd)
    TauCeti.zHat.unitsCongruenceSubgroup_gcd_eq_sup N

end OpenSubgroup
