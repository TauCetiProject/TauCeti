/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Basic
public import TauCeti.Algebra.Homology.ShortComplex.FunctorCategory
public import TauCeti.RingTheory.Extension.SquareZero.Basic

import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Algebra.Homology.ShortComplex.Ab

/-!
# Short exact sequence of units for square-zero extensions

Given `ι : M →+ R` into a commutative ring `R` with square-zero image (`∀ m n, ι m * ι n = 0`),
the unipotent map `m ↦ 1 + ι m` is a homomorphism `M →+ Additive Rˣ` with inverse `1 - ι m`.
When `π : R →+* B` is surjective with kernel `range ι` and `ι` is injective, the sequence
`0 → M → Additive Rˣ → Additive Bˣ → 0` is short exact. We package this for
`TauCeti.SquareZeroExtension` and functorially in `C ⥤ AddCommGrpCat`.

## Provenance

The functorial units short exact sequence generalizes `New.Variety.thickeningOver.oneSubMu` and
`New.Variety.thickeningOver.shortExact_oneSubMu` in
`src/Lib/Cohomology/PointClass/ProjectiveNonvanishing.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), using
`m ↦ 1 + ι m` (the negation of `m ↦ 1 - ι m`) over arbitrary square-zero extensions.
-/

public section

universe w u

namespace TauCeti

open CategoryTheory

namespace SquareZero

section Ring

variable {M R B : Type*} [AddCommGroup M] [CommRing R] [CommRing B]

/-- For `ι : M →+ R` with square-zero image, the homomorphism `m ↦ 1 + ι m` to `Additive Rˣ`. -/
def oneAdd (ι : M →+ R) (hsq : ∀ m n, ι m * ι n = 0) : M →+ Additive Rˣ :=
  MonoidHom.toAdditiveRight
    { toFun := fun m ↦ ⟨1 + ι (Multiplicative.toAdd m), 1 - ι (Multiplicative.toAdd m),
        by simp [mul_sub, add_mul, hsq], by simp [sub_mul, mul_add, hsq]⟩
      map_one' := Units.ext (by simp)
      map_mul' := fun _ _ ↦ Units.ext (by simp [mul_add, add_mul, hsq, add_assoc]) }

@[simp] theorem oneAdd_val (ι : M →+ R) (hsq : ∀ m n, ι m * ι n = 0) (m : M) :
    ((oneAdd ι hsq m).toMul : R) = 1 + ι m := (rfl)

/-- If `ι` is injective, then `m ↦ 1 + ι m` is injective. -/
theorem oneAdd_injective {ι : M →+ R} (hsq : ∀ m n, ι m * ι n = 0)
    (hι : Function.Injective ι) : Function.Injective (oneAdd ι hsq) := fun _ _ h ↦
  hι (add_left_cancel (congrArg (fun u : Additive Rˣ ↦ (u.toMul : R)) h))

/-- The additive group homomorphism `Additive Rˣ →+ Additive Bˣ` induced by a ring map `π`. -/
def unitsMap (π : R →+* B) : Additive Rˣ →+ Additive Bˣ :=
  MonoidHom.toAdditive (Units.map π.toMonoidHom)

@[simp] theorem unitsMap_val (π : R →+* B) (u : Additive Rˣ) :
    ((unitsMap π u).toMul : B) = π (u.toMul : R) := (rfl)

/-- Surjectivity on units for a surjective ring map whose kernel has square zero. -/
theorem unitsMap_surjective {ι : M →+ R} {π : R →+* B} (hsq : ∀ m n, ι m * ι n = 0)
    (hπ : Function.Surjective π) (hex : Function.Exact ι π) : Function.Surjective (unitsMap π) := by
  intro u
  obtain ⟨x, hx⟩ := hπ (u.toMul : B)
  obtain ⟨y, hy⟩ := hπ ((u.toMul⁻¹ : Bˣ) : B)
  obtain ⟨m, hm⟩ := (hex (x * y - 1)).mp (by rw [map_sub, map_mul, map_one, hx, hy, Units.mul_inv,
    sub_self])
  have hmul : x * (y * (1 - ι m)) = 1 := by
    rw [← mul_assoc, eq_add_of_sub_eq' hm.symm]; simp [mul_sub, add_mul, hsq]
  exact ⟨Additive.ofMul ⟨x, y * (1 - ι m), hmul, by rw [mul_comm, hmul]⟩,
    Additive.toMul.injective (Units.ext hx)⟩

/-- Exactness of `M → Additive Rˣ → Additive Bˣ` at `Additive Rˣ`. -/
theorem exact_oneAdd_unitsMap {ι : M →+ R} {π : R →+* B} (hsq : ∀ m n, ι m * ι n = 0)
    (hex : Function.Exact ι π) : Function.Exact (oneAdd ι hsq) (unitsMap π) := fun u ↦
  ⟨fun hu ↦ by
      have hπu : π (u.toMul : R) = 1 := congrArg (fun v : Additive Bˣ ↦ (v.toMul : B)) hu
      obtain ⟨m, hm⟩ := (hex ((u.toMul : R) - 1)).mp (by rw [map_sub, map_one, hπu, sub_self])
      exact ⟨m, Additive.toMul.injective (Units.ext (by simpa [oneAdd_val] using
        (eq_add_of_sub_eq' hm.symm).symm))⟩,
    fun ⟨m, hm⟩ ↦ hm ▸ Additive.toMul.injective (Units.ext (by simp [hex.apply_apply_eq_zero m]))⟩

end Ring

section Functor

/-- The forgetful functor from commutative rings to their underlying additive groups. -/
abbrev addForget : CommRingCat.{w} ⥤ AddCommGrpCat.{w} :=
  forget₂ CommRingCat.{w} RingCat.{w} ⋙ forget₂ RingCat.{w} AddCommGrpCat.{w}

/-- The functor sending a commutative ring `R` to its group of units written additively. -/
def unitsFunctor : CommRingCat.{w} ⥤ AddCommGrpCat.{w} where
  obj R := AddCommGrpCat.of (Additive Rˣ)
  map f := AddCommGrpCat.ofHom (unitsMap f.hom)
  map_id _ := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ ↦
    Additive.toMul.injective (Units.ext rfl))
  map_comp _ _ := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ ↦
    Additive.toMul.injective (Units.ext rfl))

variable {C : Type*} [Category* C] {M : C ⥤ AddCommGrpCat.{w}} {E B : C ⥤ CommRingCat.{w}}

/-- Extract the underlying additive map `M.obj c →+ E.obj c` at an object `c`. -/
def toAddHom (ι : M ⟶ E ⋙ addForget.{w}) (c : C) : M.obj c →+ E.obj c := (ι.app c).hom

/-- The natural transformation `M ⟶ E ⋙ unitsFunctor` given objectwise by `m ↦ 1 + ι m`. -/
def oneAddNatTrans (ι : M ⟶ E ⋙ addForget.{w})
    (hsq : ∀ c m n, toAddHom ι c m * toAddHom ι c n = 0) : M ⟶ E ⋙ unitsFunctor.{w} where
  app c := AddCommGrpCat.ofHom (oneAdd (toAddHom ι c) (hsq c))
  naturality c d f := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun m ↦
    Additive.toMul.injective <| Units.ext <| by
      have hnat : (E.map f).hom (toAddHom ι c m) = toAddHom ι d ((M.map f).hom m) :=
        (ConcreteCategory.congr_hom (ι.naturality f) m).symm
      have hval : (1 : E.obj d) + toAddHom ι d ((M.map f).hom m) =
          (E.map f).hom (1 + toAddHom ι c m) := by rw [map_add, map_one, hnat]
      exact hval

/-- The functorial short complex `0 → M → Eˣ → Bˣ → 0` for a square-zero extension of functors. -/
def unitsShortComplexFunctor (ι : M ⟶ E ⋙ addForget.{w}) (π : E ⟶ B)
    (hsq : ∀ c m n, toAddHom ι c m * toAddHom ι c n = 0)
    (hex : ∀ c, Function.Exact (toAddHom ι c) (π.app c).hom) :
    ShortComplex (C ⥤ AddCommGrpCat.{w}) :=
  ShortComplex.mk (oneAddNatTrans ι hsq) (Functor.whiskerRight π unitsFunctor.{w}) <| by
    ext c : 2
    exact AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun m ↦
      (exact_oneAdd_unitsMap (hsq c) (hex c) _).mpr ⟨m, rfl⟩

/-- A functorial square-zero extension `0 → M → E → B → 0` induces a short exact sequence
`0 → M → Eˣ → Bˣ → 0` in `C ⥤ AddCommGrpCat`. -/
theorem shortExact_unitsShortComplexFunctor (ι : M ⟶ E ⋙ addForget.{w}) (π : E ⟶ B)
    (hsq : ∀ c m n, toAddHom ι c m * toAddHom ι c n = 0)
    (hι : ∀ c, Function.Injective (toAddHom ι c))
    (hex : ∀ c, Function.Exact (toAddHom ι c) (π.app c).hom)
    (hπ : ∀ c, Function.Surjective (π.app c).hom) :
    (unitsShortComplexFunctor ι π hsq hex).ShortExact :=
  ShortComplex.shortExact_of_forall_function_exact (fun c ↦ oneAdd_injective (hsq c) (hι c))
    (fun c ↦ exact_oneAdd_unitsMap (hsq c) (hex c))
    (fun c ↦ unitsMap_surjective (hsq c) (hπ c) (hex c))

end Functor

end SquareZero

namespace SquareZeroExtension

variable {A : Type u} {B M : Type w} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module B M] (E : SquareZeroExtension.{w} A B M)

/-- The short complex `0 → M → Additive E.Ringˣ → Additive Bˣ → 0` in `AddCommGrpCat`. -/
def unitsShortComplex : ShortComplex AddCommGrpCat.{w} :=
  ShortComplex.mk (AddCommGrpCat.ofHom (SquareZero.oneAdd E.ι E.ι_mul_ι))
    (AddCommGrpCat.ofHom (SquareZero.unitsMap E.π.toRingHom)) <|
    AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun m ↦
      (SquareZero.exact_oneAdd_unitsMap E.ι_mul_ι E.exact _).mpr ⟨m, rfl⟩

/-- The units sequence `0 → M → Additive E.Ringˣ → Additive Bˣ → 0` of a square-zero extension is
short exact in `AddCommGrpCat`. -/
theorem shortExact_unitsShortComplex : E.unitsShortComplex.ShortExact :=
  ShortComplex.ShortExact.mk'
    ((ShortComplex.ab_exact_iff_function_exact _).mpr
      (SquareZero.exact_oneAdd_unitsMap E.ι_mul_ι E.exact))
    ((AddCommGrpCat.mono_iff_injective _).mpr (SquareZero.oneAdd_injective E.ι_mul_ι E.ι_injective))
    ((AddCommGrpCat.epi_iff_surjective _).mpr
      (SquareZero.unitsMap_surjective E.ι_mul_ι E.π_surjective E.exact))

end SquareZeroExtension

end TauCeti
