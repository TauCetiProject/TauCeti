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
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-!
# The units short exact sequence of a square-zero extension

For a square-zero extension `0 → M → E → B → 0` of commutative `A`-algebras
(`TauCeti.SquareZeroExtension`), the map `m ↦ 1 + ι m` embeds `M` into `Eˣ`, and an element of
`E` is a unit iff its image in `B` is a unit. This yields the short exact sequence
`0 → M → Eˣ → Bˣ → 1`, which splits as `Multiplicative M × Bˣ ≃* Eˣ` when `E` splits.

## Main definitions and results

* `TauCeti.SquareZeroExtension.oneAdd`, `val_oneAdd_neg`, `oneAdd_add`, `oneAddMulHom`,
  `oneAddMulHom_ofAdd`, `oneAddHom`: the map `m ↦ 1 + E.ι m` into `E.Ringˣ` (with inverse
  `1 - E.ι m`) and its group-law lemmas.
* `TauCeti.SquareZeroExtension.isLocalHom_π`, `isUnit_iff_isUnit_π`, `unitsMap_eq_one_iff`,
  `exact_oneAddHom_unitsMap`, `oneAdd_injective`, `oneAddHom_injective`, `unitsMap_surjective`:
  exactness of `0 → M → Eˣ → Bˣ → 1`.
* `TauCeti.SquareZeroExtension.Splitting.unitsHom`, `Splitting.unitsHom_injective`,
  `Splitting.unitsHom_surjective`, `Splitting.unitsEquiv`: `Multiplicative M × Bˣ ≃* E.Ringˣ`.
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
  val_inv := by simp [mul_sub, add_mul, E.ι_mul_ι]
  inv_val := by simp [sub_mul, mul_add, E.ι_mul_ι]

@[simp] theorem val_oneAdd (m : M) : (E.oneAdd m : E.Ring) = 1 + E.ι m := (rfl)
@[simp] theorem val_inv_oneAdd (m : M) : ((E.oneAdd m)⁻¹ : E.Ringˣ).val = 1 - E.ι m := (rfl)
theorem val_oneAdd_neg (m : M) : (E.oneAdd (-m) : E.Ring) = 1 - E.ι m := by simp [sub_eq_add_neg]

/-- The group homomorphism `Multiplicative M →* E.Ringˣ` sending `m` to `1 + E.ι m`. -/
def oneAddMulHom : Multiplicative M →* E.Ringˣ where
  toFun m := E.oneAdd (Multiplicative.toAdd m)
  map_one' := Units.ext (by simp)
  map_mul' m n := Units.ext (by simp [mul_add, add_mul, E.ι_mul_ι, add_assoc])

@[simp] theorem oneAddMulHom_apply (m : Multiplicative M) :
    E.oneAddMulHom m = E.oneAdd m.toAdd := (rfl)

theorem oneAddMulHom_ofAdd (m : M) :
    E.oneAddMulHom (Multiplicative.ofAdd m) = E.oneAdd m := (rfl)

@[simp] theorem oneAdd_zero : E.oneAdd 0 = 1 := by
  simpa using E.oneAddMulHom.map_one

theorem oneAdd_add (m n : M) : E.oneAdd (m + n) = E.oneAdd m * E.oneAdd n := by
  simpa using E.oneAddMulHom.map_mul (Multiplicative.ofAdd m) (Multiplicative.ofAdd n)

@[simp] theorem oneAdd_neg (m : M) : E.oneAdd (-m) = (E.oneAdd m)⁻¹ := by
  simpa using E.oneAddMulHom.map_inv (Multiplicative.ofAdd m)

/-- The additive group homomorphism `M →+ Additive E.Ringˣ` sending `m` to `1 + E.ι m`. -/
def oneAddHom : M →+ Additive E.Ringˣ := E.oneAddMulHom.toAdditiveRight

@[simp] theorem oneAddHom_apply (m : M) : E.oneAddHom m = Additive.ofMul (E.oneAdd m) := (rfl)

theorem oneAdd_injective : Function.Injective E.oneAdd := fun _ _ h ↦
  E.ι_injective (add_left_cancel (congrArg Units.val h))

@[simp] theorem oneAdd_inj {m n : M} : E.oneAdd m = E.oneAdd n ↔ m = n :=
  E.oneAdd_injective.eq_iff

theorem oneAddHom_injective : Function.Injective E.oneAddHom :=
  Additive.ofMul.injective.comp E.oneAdd_injective

@[simp] theorem unitsMap_oneAdd (m : M) : Units.map E.π.toMonoidHom (E.oneAdd m) = 1 :=
  Units.ext (by simp)

@[simp] theorem unitsMap_comp_oneAddHom :
    (Units.map E.π.toMonoidHom).toAdditive.comp E.oneAddHom = 0 :=
  AddMonoidHom.ext fun m ↦ by simp [Units.ext_iff]

/-- A unit of `E.Ring` maps to `1` in `Bˣ` iff it is of the form `1 + E.ι m`. -/
theorem unitsMap_eq_one_iff (u : E.Ringˣ) :
    Units.map E.π.toMonoidHom u = 1 ↔ ∃ m : M, E.oneAdd m = u := by
  refine ⟨fun hu ↦ ?_, fun ⟨m, hm⟩ ↦ hm ▸ E.unitsMap_oneAdd m⟩
  have hπ : E.π (u.val - 1) = 0 := by
    rw [map_sub, map_one, sub_eq_zero]
    exact congrArg Units.val hu
  obtain ⟨m, hm⟩ := (E.exact (u.val - 1)).mp hπ
  exact ⟨m, Units.ext (by simp [hm])⟩

/-- The projection `E.π` is a local homomorphism, since its kernel has square zero. -/
instance isLocalHom_π : IsLocalHom E.π := by
  have hker : RingHom.ker E.π.toRingHom ≤ nilradical E.Ring := fun x hx ↦
    ⟨2, by rw [Ideal.zero_eq_bot, ← E.sq_ker_π]; exact Ideal.pow_mem_pow hx 2⟩
  have h := (RingHom.isLocalHom_iff_ker_le_jacobson E.π_surjective).mpr
    (hker.trans (nilradical_le_jacobson _))
  exact ⟨h.map_nonunit⟩

/-- An element of `E.Ring` is a unit iff its image under `E.π` is a unit in `B`. -/
theorem isUnit_iff_isUnit_π (x : E.Ring) : IsUnit x ↔ IsUnit (E.π x) :=
  (isUnit_map_iff E.π x).symm

/-- The projection `E.Ringˣ →* Bˣ` is surjective. -/
theorem unitsMap_surjective : Function.Surjective (Units.map E.π.toMonoidHom) :=
  IsLocalRing.surjective_units_map_of_local_ringHom E.π.toRingHom E.π_surjective
    ⟨IsLocalHom.map_nonunit (f := E.π)⟩

/-- Exactness of `M → Additive E.Ringˣ → Additive Bˣ`. -/
theorem exact_oneAddHom_unitsMap :
    Function.Exact E.oneAddHom (Units.map E.π.toMonoidHom).toAdditive :=
  fun u ↦ (E.unitsMap_eq_one_iff (Additive.toMul u)).trans <|
    exists_congr fun _ ↦
      ⟨fun h ↦ by simp [h], fun h ↦ by rw [← h, oneAddHom_apply, toMul_ofMul]⟩

variable {E}

/-- Morphisms of square-zero extensions intertwine `oneAdd`. -/
@[simp] theorem Hom.unitsMap_oneAdd {F : SquareZeroExtension.{w} A B M} (f : Hom E F) (m : M) :
    Units.map f.toAlgHom.toMonoidHom (E.oneAdd m) = F.oneAdd m :=
  Units.ext (by simp)

/-- The group homomorphism `Multiplicative M × Bˣ →* E.Ringˣ` induced by a splitting. -/
def Splitting.unitsHom (s : E.Splitting) : Multiplicative M × Bˣ →* E.Ringˣ where
  toFun p := E.oneAddMulHom p.fst * Units.map s.toAlgHom.toMonoidHom p.snd
  map_one' := by simp
  map_mul' p q := by simp [oneAdd_add, mul_assoc, mul_left_comm]

@[simp] theorem Splitting.unitsHom_apply (s : E.Splitting) (m : Multiplicative M) (u : Bˣ) :
    s.unitsHom (m, u) = E.oneAdd m.toAdd * Units.map s.toAlgHom.toMonoidHom u := (rfl)

@[simp] theorem Splitting.unitsMap_unitsHom (s : E.Splitting) (p : Multiplicative M × Bˣ) :
    Units.map E.π.toMonoidHom (s.unitsHom p) = p.snd := by
  cases p
  simp [Units.ext_iff]

theorem Splitting.unitsHom_injective (s : E.Splitting) : Function.Injective s.unitsHom := by
  rintro ⟨m₁, u₁⟩ ⟨m₂, u₂⟩ h
  have hu : u₁ = u₂ := by
    have hπ := congrArg (Units.map E.π.toMonoidHom) h
    rwa [Splitting.unitsMap_unitsHom, Splitting.unitsMap_unitsHom] at hπ
  subst hu
  rw [Splitting.unitsHom_apply, Splitting.unitsHom_apply] at h
  exact Prod.ext (Multiplicative.toAdd.injective (E.oneAdd_injective (mul_right_cancel h))) rfl

theorem Splitting.unitsHom_surjective (s : E.Splitting) : Function.Surjective s.unitsHom :=
  fun u ↦ by
    let b : Bˣ := Units.map E.π.toMonoidHom u
    have hker : Units.map E.π.toMonoidHom (u * (Units.map s.toAlgHom.toMonoidHom b)⁻¹) = 1 := by
      rw [map_mul, map_inv]
      have hs : Units.map E.π.toMonoidHom (Units.map s.toAlgHom.toMonoidHom b) = b :=
        Units.ext (by simp)
      rw [hs, mul_inv_cancel]
    obtain ⟨m, hm⟩ := (E.unitsMap_eq_one_iff _).mp hker
    exact ⟨(Multiplicative.ofAdd m, b), by simp [hm]⟩

/-- A splitting decomposes `E.Ringˣ` as `Multiplicative M × Bˣ`. -/
noncomputable def Splitting.unitsEquiv (s : E.Splitting) : Multiplicative M × Bˣ ≃* E.Ringˣ :=
  MulEquiv.ofBijective s.unitsHom ⟨s.unitsHom_injective, s.unitsHom_surjective⟩

@[simp] theorem Splitting.unitsEquiv_apply (s : E.Splitting) (m : Multiplicative M) (u : Bˣ) :
    s.unitsEquiv (m, u) = E.oneAdd m.toAdd * Units.map s.toAlgHom.toMonoidHom u := (rfl)

@[simp] theorem Splitting.unitsEquiv_symm_apply_snd (s : E.Splitting) (u : E.Ringˣ) :
    (s.unitsEquiv.symm u).snd = Units.map E.π.toMonoidHom u := by
  have h := congrArg (Units.map E.π.toMonoidHom) (s.unitsEquiv.apply_symm_apply u)
  rw [← Prod.eta (s.unitsEquiv.symm u), Splitting.unitsEquiv_apply] at h
  simpa [Units.ext_iff] using h

@[simp] theorem Splitting.oneAdd_toAdd_unitsEquiv_symm_fst (s : E.Splitting) (u : E.Ringˣ) :
    E.oneAdd (s.unitsEquiv.symm u).fst.toAdd =
      u * (Units.map s.toAlgHom.toMonoidHom (Units.map E.π.toMonoidHom u))⁻¹ := by
  have h := s.unitsEquiv.apply_symm_apply u
  rw [← Prod.eta (s.unitsEquiv.symm u), Splitting.unitsEquiv_apply,
    Splitting.unitsEquiv_symm_apply_snd] at h
  exact eq_mul_inv_of_mul_eq h

end General

section ShortComplex

variable {A : Type u} {B M : Type w} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module B M] (E : SquareZeroExtension.{w} A B M)

/-- The short complex `M → Additive E.Ringˣ → Additive Bˣ` in `AddCommGrpCat`. -/
-- Exposed so that the objects and maps of the short complex are definitionally available.
@[expose, simps]
def unitsShortComplex : ShortComplex AddCommGrpCat.{w} where
  X₁ := AddCommGrpCat.of M
  X₂ := AddCommGrpCat.of (Additive E.Ringˣ)
  X₃ := AddCommGrpCat.of (Additive Bˣ)
  f := AddCommGrpCat.ofHom E.oneAddHom
  g := AddCommGrpCat.ofHom (Units.map E.π.toMonoidHom).toAdditive
  zero := AddCommGrpCat.hom_ext E.unitsMap_comp_oneAddHom

/-- The short complex `0 → M → Additive E.Ringˣ → Additive Bˣ → 0` is short exact. -/
theorem unitsShortComplex_shortExact : E.unitsShortComplex.ShortExact := by
  have : Mono E.unitsShortComplex.f :=
    (AddCommGrpCat.mono_iff_injective _).mpr E.oneAddHom_injective
  have : Epi E.unitsShortComplex.g := (AddCommGrpCat.epi_iff_surjective _).mpr fun b ↦
    let ⟨u, hu⟩ := E.unitsMap_surjective (Additive.toMul b)
    ⟨Additive.ofMul u, congrArg Additive.ofMul hu⟩
  exact ShortComplex.ShortExact.mk <|
    (ShortComplex.ab_exact_iff _).mpr fun u h ↦ (E.exact_oneAddHom_unitsMap u).mp h

end ShortComplex
end TauCeti.SquareZeroExtension
