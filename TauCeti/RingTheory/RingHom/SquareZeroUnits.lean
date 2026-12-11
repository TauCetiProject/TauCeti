/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Units.Hom
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Group.TypeTags.Hom
public import TauCeti.RingTheory.RingHom.SquareZero

/-!
# The unit short exact sequence of a square-zero surjection

Let `π : B →+* T` be a surjective homomorphism of commutative rings with square-zero kernel
`(ker π)² = ⊥` and let `μ ∈ ker π`. Using the additive map
`RingHom.squareZeroMul π hπ hsq μ hμ : T →+ B` sending `π x ↦ μ * x`, the relation
`(μ s) * (μ t) = 0` shows that `t ↦ 1 - μ t` is a group homomorphism
`RingHom.oneSubSquareZeroMul : Multiplicative T →* Bˣ` (equivalently
`RingHom.oneSubSquareZeroMulAdd : T →+ Additive Bˣ`).

Because `ker π` is nilpotent, `Units.map π.toMonoidHom : Bˣ →* Tˣ` is surjective
(`RingHom.unitsMap_surjective_of_ker_sq_eq_bot`). When the additive sequence
`0 → T → B → T → 0` given by `squareZeroMul` and `π` is exact, the induced unit sequence
`0 → T → Bˣ → Tˣ → 0` is short exact: `oneSubSquareZeroMul` is injective
(`RingHom.oneSubSquareZeroMul_injective`), its image is `ker (Units.map π.toMonoidHom)`
(`RingHom.ker_unitsMap_eq_range_oneSubSquareZeroMul`), and the construction is natural with respect
to commuting squares of square-zero surjections (`RingHom.unitsMap_oneSubSquareZeroMul_natural`).

## Main definitions and results

* `RingHom.squareZeroMul_mul_squareZeroMul`: the product of any two values of `squareZeroMul` is
  zero.
* `RingHom.oneSubSquareZeroMul`, `RingHom.oneSubSquareZeroMul_val`,
  `RingHom.oneSubSquareZeroMulAdd`, `RingHom.oneSubSquareZeroMulAdd_val`: the homomorphism
  `t ↦ 1 - μ t` into `Bˣ` (and `Additive Bˣ`) and its underlying ring element.
* `RingHom.unitsMap_oneSubSquareZeroMul`: `Units.map π` kills the image of `oneSubSquareZeroMul`.
* `RingHom.unitsMap_surjective_of_ker_sq_eq_bot`: `Units.map π : Bˣ →* Tˣ` is surjective.
* `RingHom.oneSubSquareZeroMul_injective`: injectivity of `oneSubSquareZeroMul` from injectivity
  of `squareZeroMul`.
* `RingHom.unitsMap_eq_one_iff_exists_oneSubSquareZeroMul` and
  `RingHom.ker_unitsMap_eq_range_oneSubSquareZeroMul`: exactness at `Bˣ`.
* `RingHom.unitsMap_oneSubSquareZeroMul_natural`: naturality along commuting squares `(f, g)`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/Cohomology/PointClass/ProjectiveNonvanishing.lean` (`New.Variety.thickeningOver.oneSubMu`
and `New.Variety.thickeningOver.shortExact_oneSubMu`), generalized from Fontaine thickenings of
`p`-adic tests to arbitrary surjective ring homomorphisms with square-zero kernel.
-/

public section

namespace RingHom

section SquareZeroUnits

variable {B T : Type*} [CommRing B] [CommRing T]
variable (π : B →+* T) (hπ : Function.Surjective π) (hsq : RingHom.ker π ^ 2 = ⊥)

/-- Any lift of a unit along a surjective ring homomorphism with square-zero kernel is a unit, so
`Units.map π.toMonoidHom : Bˣ →* Tˣ` is surjective. -/
theorem unitsMap_surjective_of_ker_sq_eq_bot
    (hπ : Function.Surjective π) (hsq : RingHom.ker π ^ 2 = ⊥) :
    Function.Surjective (Units.map π.toMonoidHom) := fun u ↦ by
  obtain ⟨b, hb⟩ := hπ u.val
  obtain ⟨c, hc⟩ := hπ (↑u⁻¹ : T)
  have hd : b * c - 1 ∈ RingHom.ker π := by
    rw [RingHom.mem_ker, map_sub, map_mul, map_one, hb, hc, Units.mul_inv, sub_self]
  have hd2 : (b * c - 1) * (b * c - 1) = 0 := by
    have h := Ideal.mul_mem_mul hd hd
    rwa [← pow_two, hsq, Ideal.mem_bot] at h
  have hmul : b * (c * (2 - b * c)) = 1 := by
    calc b * (c * (2 - b * c)) = 1 - (b * c - 1) * (b * c - 1) := by ring
      _ = 1 := by rw [hd2, sub_zero]
  exact ⟨⟨b, c * (2 - b * c), hmul, (mul_comm _ b).trans hmul⟩, Units.ext hb⟩

section WithGenerator

variable (μ : B) (hμ : π μ = 0)

/-- The product of any two values of `squareZeroMul` vanishes in `B`. -/
@[simp]
theorem squareZeroMul_mul_squareZeroMul (s t : T) :
    π.squareZeroMul hπ hsq μ hμ s * π.squareZeroMul hπ hsq μ hμ t = 0 := by
  rw [mul_squareZeroMul, map_squareZeroMul, zero_mul, map_zero]

/-- The homomorphism `t ↦ 1 - μ t` from `Multiplicative T` into `Bˣ`. -/
noncomputable def oneSubSquareZeroMul : Multiplicative T →* Bˣ :=
  MonoidHom.toHomUnits
    { toFun t := 1 - π.squareZeroMul hπ hsq μ hμ t.toAdd
      map_one' := by
        rw [toAdd_one, map_zero, sub_zero]
      map_mul' s t := by
        have hmul : π.squareZeroMul hπ hsq μ hμ s.toAdd *
            π.squareZeroMul hπ hsq μ hμ t.toAdd = 0 :=
          squareZeroMul_mul_squareZeroMul π hπ hsq μ hμ s.toAdd t.toAdd
        rw [toAdd_mul, map_add, mul_sub, sub_mul, sub_mul, mul_one, one_mul, hmul, sub_zero,
          sub_sub, mul_one] }

/-- The underlying ring element of `oneSubSquareZeroMul` at `t` is `1 - μ t`. -/
@[simp]
theorem oneSubSquareZeroMul_val (t : Multiplicative T) :
    ((π.oneSubSquareZeroMul hπ hsq μ hμ t : Bˣ) : B) =
      1 - π.squareZeroMul hπ hsq μ hμ t.toAdd := by
  rfl

/-- Additive version `T →+ Additive Bˣ` of `oneSubSquareZeroMul`. -/
noncomputable def oneSubSquareZeroMulAdd : T →+ Additive Bˣ :=
  MonoidHom.toAdditiveRight (π.oneSubSquareZeroMul hπ hsq μ hμ)

/-- The underlying ring element of `oneSubSquareZeroMulAdd` at `t` is `1 - μ t`. -/
@[simp]
theorem oneSubSquareZeroMulAdd_val (t : T) :
    ((Additive.toMul (π.oneSubSquareZeroMulAdd hπ hsq μ hμ t) : Bˣ) : B) =
      1 - π.squareZeroMul hπ hsq μ hμ t := by
  rfl

/-- Composing `oneSubSquareZeroMul` with `Units.map π` is trivial. -/
@[simp]
theorem unitsMap_oneSubSquareZeroMul (t : Multiplicative T) :
    Units.map π.toMonoidHom (π.oneSubSquareZeroMul hπ hsq μ hμ t) = 1 := by
  ext
  simp [Units.coe_map, map_sub, map_one, map_squareZeroMul]

/-- If `squareZeroMul` is injective, then `oneSubSquareZeroMul` is injective. -/
theorem oneSubSquareZeroMul_injective
    (hinj : Function.Injective (π.squareZeroMul hπ hsq μ hμ)) :
    Function.Injective (π.oneSubSquareZeroMul hπ hsq μ hμ) := fun s t hst ↦ by
  have hval : 1 - π.squareZeroMul hπ hsq μ hμ s.toAdd =
      1 - π.squareZeroMul hπ hsq μ hμ t.toAdd :=
    congrArg Units.val hst
  exact Multiplicative.toAdd.injective (hinj (sub_right_injective hval))

/-- If `squareZeroMul` surjects onto `ker π`, then a unit `u : Bˣ` maps to `1` in `Tˣ` if and
only if it lies in the image of `oneSubSquareZeroMul`. -/
theorem unitsMap_eq_one_iff_exists_oneSubSquareZeroMul
    (hexact : ∀ b : B, π b = 0 ↔ ∃ t : T, π.squareZeroMul hπ hsq μ hμ t = b) (u : Bˣ) :
    Units.map π.toMonoidHom u = 1 ↔ ∃ t : Multiplicative T,
      π.oneSubSquareZeroMul hπ hsq μ hμ t = u := by
  have hsub : π (1 - u.val) = 1 - π u.val := by rw [map_sub, map_one]
  have hiff : π u.val = 1 ↔ ∃ t : T, 1 - π.squareZeroMul hπ hsq μ hμ t = u.val := by
    calc π u.val = 1 ↔ π (1 - u.val) = 0 := by rw [hsub, sub_eq_zero, eq_comm]
      _ ↔ ∃ t : T, π.squareZeroMul hπ hsq μ hμ t = 1 - u.val := hexact (1 - u.val)
      _ ↔ ∃ t : T, 1 - π.squareZeroMul hπ hsq μ hμ t = u.val :=
        exists_congr fun _ ↦ eq_comm.trans sub_eq_iff_comm
  constructor
  · intro hu
    obtain ⟨t, ht⟩ := hiff.mp (congrArg Units.val hu)
    exact ⟨Multiplicative.ofAdd t, Units.ext ht⟩
  · rintro ⟨t, rfl⟩
    exact unitsMap_oneSubSquareZeroMul π hπ hsq μ hμ t

/-- Exactness at `Bˣ`: if `squareZeroMul` surjects onto `ker π`, then the kernel of
`Units.map π.toMonoidHom` equals the range of `oneSubSquareZeroMul`. -/
theorem ker_unitsMap_eq_range_oneSubSquareZeroMul
    (hexact : ∀ b : B, π b = 0 ↔ ∃ t : T, π.squareZeroMul hπ hsq μ hμ t = b) :
    MonoidHom.ker (Units.map π.toMonoidHom) = (π.oneSubSquareZeroMul hπ hsq μ hμ).range := by
  ext u
  exact unitsMap_eq_one_iff_exists_oneSubSquareZeroMul π hπ hsq μ hμ hexact u

end WithGenerator

/-- Naturality of `oneSubSquareZeroMul` under a commuting square `(f, g)` of square-zero
surjections carrying `μ₁` to `μ₂`. -/
theorem unitsMap_oneSubSquareZeroMul_natural {B₁ T₁ B₂ T₂ : Type*}
    [CommRing B₁] [CommRing T₁] [CommRing B₂] [CommRing T₂]
    (π₁ : B₁ →+* T₁) (hπ₁ : Function.Surjective π₁) (hsq₁ : RingHom.ker π₁ ^ 2 = ⊥)
    (μ₁ : B₁) (hμ₁ : π₁ μ₁ = 0)
    (π₂ : B₂ →+* T₂) (hπ₂ : Function.Surjective π₂) (hsq₂ : RingHom.ker π₂ ^ 2 = ⊥)
    (μ₂ : B₂) (hμ₂ : π₂ μ₂ = 0)
    (f : B₁ →+* B₂) (g : T₁ →+* T₂) (hcomm : π₂.comp f = g.comp π₁) (hμ : f μ₁ = μ₂)
    (t : Multiplicative T₁) :
    Units.map f.toMonoidHom (π₁.oneSubSquareZeroMul hπ₁ hsq₁ μ₁ hμ₁ t) =
      π₂.oneSubSquareZeroMul hπ₂ hsq₂ μ₂ hμ₂ (Multiplicative.ofAdd (g t.toAdd)) := by
  obtain ⟨x, hx⟩ := hπ₁ t.toAdd
  ext
  have hgx : g (π₁ x) = π₂ (f x) := (RingHom.congr_fun hcomm x).symm
  simp only [Units.coe_map, oneSubSquareZeroMul_val, toAdd_ofAdd, ← hx, hgx, squareZeroMul_apply]
  exact (map_sub f 1 (μ₁ * x)).trans (by rw [map_one, map_mul, hμ])

end SquareZeroUnits

end RingHom
