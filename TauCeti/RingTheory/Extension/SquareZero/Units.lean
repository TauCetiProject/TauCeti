/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.RingTheory.Extension.SquareZero.Basic
import Mathlib.Algebra.Homology.ShortComplex.Ab

/-!
# The units short exact sequence of a square-zero extension

For a square-zero extension `0 → M → E → B → 0` of commutative `A`-algebras
(`TauCeti.SquareZeroExtension`), the map `m ↦ 1 + ι m` embeds `M` into `Eˣ`, and an element of
`E` is a unit iff its image in `B` is a unit. This yields the short exact sequence
`0 → M → Eˣ → Bˣ → 1`, which splits as `Multiplicative M × Bˣ ≃* Eˣ` when `E` splits.

## Main definitions and results

* `TauCeti.SquareZeroExtension.oneAdd`, `val_oneAdd_neg`, `oneAddMulHom`, `oneAddHom`: the map
  `m ↦ 1 + E.ι m` into `E.Ringˣ` (with inverse `1 - E.ι m`).
* `TauCeti.SquareZeroExtension.isUnit_iff_isUnit_π`, `unitsMap_eq_one_iff`, `exact_units`,
  `oneAdd_injective`, `oneAddHom_injective`, `unitsMap_surjective`: exactness of
  `0 → M → Eˣ → Bˣ → 1`.
* `TauCeti.SquareZeroExtension.Splitting.unitsEquiv`: `Multiplicative M × Bˣ ≃* E.Ringˣ`.
* `TauCeti.SquareZeroExtension.unitsShortComplex`, `unitsShortComplex_shortExact`: the short exact
  sequence in `AddCommGrpCat`.

## Attribution

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`647eeedb4f`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/Cohomology/PointClass/ProjectiveNonvanishing.lean` (`New.Variety.thickeningOver.oneSubMu`
and `New.Variety.thickeningOver.shortExact_oneSubMu`).
-/

public section
universe w u v t
namespace TauCeti.SquareZeroExtension
open CategoryTheory
section General

variable {A : Type u} {B : Type v} {M : Type t} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module B M] (E : SquareZeroExtension.{w} A B M)

/-- The unit `1 + E.ι m` of a square-zero extension, with explicit inverse `1 - E.ι m`. -/
def oneAdd (m : M) : E.Ringˣ where
  val := 1 + E.ι m
  inv := 1 - E.ι m
  val_inv := by rw [add_mul, one_mul, mul_sub, mul_one, E.ι_mul_ι, sub_zero, sub_add_cancel]
  inv_val := by rw [sub_mul, one_mul, mul_add, mul_one, E.ι_mul_ι, add_zero, add_sub_cancel_right]

@[simp] theorem val_oneAdd (m : M) : (E.oneAdd m : E.Ring) = 1 + E.ι m := by rfl
@[simp] theorem val_oneAdd_inv (m : M) : ((E.oneAdd m)⁻¹ : E.Ringˣ).val = 1 - E.ι m := by rfl
theorem val_oneAdd_neg (m : M) : (E.oneAdd (-m) : E.Ring) = 1 - E.ι m := by simp [sub_eq_add_neg]

/-- The group homomorphism `Multiplicative M →* E.Ringˣ` sending `m` to `1 + E.ι m`. -/
def oneAddMulHom : Multiplicative M →* E.Ringˣ where
  toFun m := E.oneAdd (Multiplicative.toAdd m)
  map_one' := Units.ext (by simp)
  map_mul' m n := Units.ext (by simp [mul_add, add_mul, E.ι_mul_ι, add_assoc])

@[simp] theorem oneAddMulHom_ofAdd (m : M) :
    E.oneAddMulHom (Multiplicative.ofAdd m) = E.oneAdd m := by rfl

/-- The additive group homomorphism `M →+ Additive E.Ringˣ` sending `m` to `1 + E.ι m`. -/
def oneAddHom : M →+ Additive E.Ringˣ := E.oneAddMulHom.toAdditiveRight

@[simp] theorem oneAddHom_apply (m : M) : E.oneAddHom m = Additive.ofMul (E.oneAdd m) := by rfl

theorem oneAdd_injective : Function.Injective E.oneAdd := fun _ _ h ↦
  E.ι_injective (add_left_cancel (congrArg Units.val h))
theorem oneAddHom_injective : Function.Injective E.oneAddHom :=
  Additive.ofMul.injective.comp E.oneAdd_injective
@[simp] theorem unitsMap_oneAdd (m : M) : Units.map E.π.toMonoidHom (E.oneAdd m) = 1 :=
  Units.ext (by simp)

/-- A unit of `E.Ring` maps to `1` in `Bˣ` iff it is of the form `1 + E.ι m`. -/
theorem unitsMap_eq_one_iff (u : E.Ringˣ) :
    Units.map E.π.toMonoidHom u = 1 ↔ ∃ m : M, E.oneAdd m = u := by
  refine ⟨fun hu ↦ ?_, fun ⟨m, hm⟩ ↦ hm ▸ E.unitsMap_oneAdd m⟩
  have hπ : E.π (u.val - 1) = 0 := by
    rw [map_sub, map_one, sub_eq_zero]
    exact congrArg Units.val hu
  obtain ⟨m, hm⟩ := (E.exact (u.val - 1)).mp hπ
  exact ⟨m, Units.ext (by simp [hm])⟩

/-- An element of `E.Ring` is a unit iff its image under `E.π` is a unit in `B`. -/
theorem isUnit_iff_isUnit_π (x : E.Ring) : IsUnit x ↔ IsUnit (E.π x) := by
  refine ⟨fun hx ↦ hx.map E.π, fun ⟨v, hv⟩ ↦ ?_⟩
  obtain ⟨y, hy⟩ := E.π_surjective (v⁻¹ : Bˣ).val
  have hπ : E.π (1 - x * y) = 0 := by
    rw [map_sub, map_one, map_mul, ← hv, hy, Units.mul_inv, sub_self]
  obtain ⟨m, hm⟩ := (E.exact (1 - x * y)).mp hπ
  have hxy : x * y = 1 - E.ι m := by rw [hm, sub_sub_cancel]
  refine isUnit_iff_exists_inv.mpr ⟨y * (1 + E.ι m), ?_⟩
  rw [← mul_assoc, hxy, sub_mul, one_mul, mul_add, mul_one, E.ι_mul_ι, add_zero,
    add_sub_cancel_right]

/-- The projection `E.Ringˣ →* Bˣ` is surjective. -/
theorem unitsMap_surjective : Function.Surjective (Units.map E.π.toMonoidHom) := fun v ↦ by
  obtain ⟨x, hx⟩ := E.π_surjective v.val
  exact ⟨((E.isUnit_iff_isUnit_π x).mpr (hx.symm ▸ v.isUnit)).unit, Units.ext hx⟩

/-- Exactness of `M → Additive E.Ringˣ → Additive Bˣ`. -/
theorem exact_units : Function.Exact E.oneAddHom (Units.map E.π.toMonoidHom).toAdditive :=
  fun u ↦ (E.unitsMap_eq_one_iff (Additive.toMul u)).trans <|
    exists_congr fun _ ↦ ⟨fun h ↦ by simp [h], fun h ↦ congrArg Additive.toMul h⟩

variable {E}

/-- Morphisms of square-zero extensions intertwine `oneAdd`. -/
@[simp] theorem Hom.unitsMap_oneAdd {F : SquareZeroExtension.{w} A B M} (f : Hom E F) (m : M) :
    Units.map f.toAlgHom.toMonoidHom (E.oneAdd m) = F.oneAdd m :=
  Units.ext (by simp)

/-- A splitting decomposes `E.Ringˣ` as `Multiplicative M × Bˣ`. -/
noncomputable def Splitting.unitsEquiv (s : E.Splitting) : Multiplicative M × Bˣ ≃* E.Ringˣ :=
  let φ : Multiplicative M × Bˣ →* E.Ringˣ :=
    { toFun p := E.oneAddMulHom p.fst * Units.map s.toAlgHom.toMonoidHom p.snd
      map_one' := by simp
      map_mul' p q := by simp [mul_assoc, mul_left_comm] }
  have hπs (u : Bˣ) : Units.map E.π.toMonoidHom (Units.map s.toAlgHom.toMonoidHom u) = u :=
    Units.ext (by simp)
  have hπm (m : Multiplicative M) : Units.map E.π.toMonoidHom (E.oneAddMulHom m) = 1 :=
    E.unitsMap_oneAdd _
  MulEquiv.ofBijective φ
    ⟨fun ⟨m₁, u₁⟩ ⟨m₂, u₂⟩ h ↦ by
      have hu : u₁ = u₂ := by
        have hπ := congrArg (Units.map E.π.toMonoidHom) h
        simpa only [φ, MonoidHom.coe_mk, OneHom.coe_mk, map_mul, hπm, one_mul, hπs] using hπ
      subst hu
      exact Prod.ext
        (Multiplicative.toAdd.injective (E.oneAdd_injective (mul_right_cancel h))) rfl,
    fun u ↦ by
      let b : Bˣ := Units.map E.π.toMonoidHom u
      have hker :
          Units.map E.π.toMonoidHom (u * (Units.map s.toAlgHom.toMonoidHom b)⁻¹) = 1 := by
        rw [map_mul, map_inv, hπs, mul_inv_cancel]
      obtain ⟨m, hm⟩ := (E.unitsMap_eq_one_iff _).mp hker
      exact ⟨(Multiplicative.ofAdd m, b), by simp [φ, hm]⟩⟩

@[simp] theorem Splitting.unitsEquiv_apply (s : E.Splitting) (m : Multiplicative M) (u : Bˣ) :
    s.unitsEquiv (m, u) = E.oneAdd (Multiplicative.toAdd m) * Units.map s.toAlgHom.toMonoidHom u :=
  by rfl

end General

section ShortComplex

variable {A : Type u} {B M : Type w} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module B M] (E : SquareZeroExtension.{w} A B M)

/-- The short complex `M → Additive E.Ringˣ → Additive Bˣ` in `AddCommGrpCat`. -/
def unitsShortComplex : ShortComplex AddCommGrpCat.{w} :=
  ShortComplex.mk (AddCommGrpCat.ofHom E.oneAddHom)
    (AddCommGrpCat.ofHom (Units.map E.π.toMonoidHom).toAdditive)
    (AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun m ↦ by
      simpa using congrArg Additive.ofMul (E.unitsMap_oneAdd m))

/-- The short complex `0 → M → Additive E.Ringˣ → Additive Bˣ → 0` is short exact. -/
theorem unitsShortComplex_shortExact : E.unitsShortComplex.ShortExact := by
  have : Mono E.unitsShortComplex.f :=
    (AddCommGrpCat.mono_iff_injective _).mpr E.oneAddHom_injective
  have : Epi E.unitsShortComplex.g := (AddCommGrpCat.epi_iff_surjective _).mpr fun b ↦
    let ⟨u, hu⟩ := E.unitsMap_surjective (Additive.toMul b)
    ⟨Additive.ofMul u, congrArg Additive.ofMul hu⟩
  exact ShortComplex.ShortExact.mk <|
    (ShortComplex.ab_exact_iff _).mpr fun u h ↦ (E.exact_units u).mp h

end ShortComplex
end TauCeti.SquareZeroExtension
