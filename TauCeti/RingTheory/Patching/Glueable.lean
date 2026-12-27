/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Patching.Data
public import TauCeti.RingTheory.Patching.GlueingPair
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import Mathlib.CategoryTheory.ObjectProperty.Retract
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Glueable modules

Let `R → R'` be a map of commutative rings and `f ∈ R`. Write `M[f^∞]` for the `f`-power torsion
of an `R`-module `M`, `R_f` for a localization of `R` away from `f` and `R'_f` for a localization
of `R'` away from the image `f'` of `f`. Following the Stacks project, `M` is *glueable* for
`(R → R', f)` when `m ↦ 1 ⊗ m` is injective on `M[f^∞]` (`TauCeti.IsGlueable`).

Since the kernel of `M → R_f ⊗[R] M` is `M[f^∞]`, glueability says exactly that the diagonal
`M → (R' ⊗[R] M) × (R_f ⊗[R] M)` is injective. When `(R → R', f)` is a glueing pair, the
square `R → R'`, `R_f → R'_f` is exact, and over an exact square the patching sequence
`M → (R' ⊗[R] M) × (R_f ⊗[R] M) → R'_f ⊗[R] M → 0` of every module is exact. So for a glueing
pair, `M` is glueable exactly when the sequence

`0 → M → (R' ⊗[R] M) × (R_f ⊗[R] M) → R'_f ⊗[R] M → 0`

is exact, and exactly when `M` is recovered as the module of sections of its canonical patching
datum `Can M = (R' ⊗[R] M, R_f ⊗[R] M, can)`. Glueable modules are the source category of the
Beauville–Laszlo theorem, which identifies them with patching data over the square.

Exactness in the middle also makes `M[f^∞] → (R' ⊗[R] M)[f^∞]` surjective, so for a glueing pair
`M` is glueable exactly when this map of torsion submodules is bijective (Stacks, Tag 0BNW).
Flat modules are glueable (Stacks, Tag 0BNX), and so is every module without `f`-power
torsion, for instance every module on which `f` acts injectively or every module over `R` when
`f` is a unit. A submodule of a glueable module is glueable, so glueable modules form a full
subcategory of `ModuleCat R` that is closed under subobjects, and hence under retracts and
isomorphisms.

## Main definitions

* `TauCeti.IsGlueable R' f M`: `M` is glueable for `(R → R', f)`.
* `TauCeti.glueableModules R' f`: the glueable modules, as a property of objects of
  `ModuleCat R`.

## Main results

* `TauCeti.isGlueable_iff_injective_patchingDiagonal`: `M` is glueable if and only if the diagonal
  `M → (R' ⊗[R] M) × (R_f ⊗[R] M)` is injective.
* `TauCeti.GlueingPair.isGlueable_iff_bijOn`: for a glueing pair, `M` is glueable if and only if
  `M[f^∞] → (R' ⊗[R] M)[f^∞]` is bijective (Stacks, Tag 0BNW).
* `TauCeti.ExactSquare.isGlueable_iff_bijective_canUnit`: over an exact square with one side
  `R_f`, `M` is glueable if and only if it is recovered from its canonical patching datum.
* `TauCeti.GlueingPair.isGlueable_of_flat`: flat modules are glueable (Stacks, Tag 0BNX).
* `TauCeti.isGlueable_of_isSMulRegular`: a module on which `f` acts injectively is glueable.
* `TauCeti.IsGlueable.of_injective`: a module with an injective linear map to a glueable module is
  glueable.

## References

* [The Stacks Project, Tag 0BNI](https://stacks.math.columbia.edu/tag/0BNI), glueable
  modules: Tags 0BNW and 0BNX.
-/

public section

open TensorProduct

namespace TauCeti

universe u v

section Definition

variable {R : Type*} (R' : Type*) [CommRing R] [CommRing R'] [Algebra R R'] (f : R)
  (M : Type*) [AddCommGroup M] [Module R M]

/-- An `R`-module `M` is *glueable* for the pair `(R → R', f)` when the map `m ↦ 1 ⊗ m` from `M`
to `R' ⊗[R] M` is injective on the `f`-power torsion of `M`. Equivalently, the diagonal
`M → (R' ⊗[R] M) × M_f` is injective (`TauCeti.isGlueable_iff_injective_patchingDiagonal`); for a
glueing pair, whose square is exact, this says that `0 → M → (R' ⊗[R] M) × M_f → R'_f ⊗[R] M → 0`
is exact. -/
def IsGlueable : Prop :=
  Set.InjOn (TensorProduct.mk R R' M 1) (Submodule.torsion' R M (Submonoid.powers f))

variable {R' f M}

/-- `M` is glueable for `(R → R', f)` exactly when no nonzero `f`-power torsion element `m` of `M`
has `1 ⊗ m = 0` in `R' ⊗[R] M`. -/
theorem isGlueable_iff :
    IsGlueable R' f M ↔ ∀ m ∈ Submodule.torsion' R M (Submonoid.powers f),
      (1 : R') ⊗ₜ[R] m = 0 → m = 0 := by
  rw [IsGlueable, ← LinearMap.disjoint_ker_iff_injOn, LinearMap.disjoint_ker]
  simp only [TensorProduct.mk_apply]

/-- A module without `f`-power torsion is glueable for every `R → R'`; this covers every module
when `f` is a unit. -/
theorem isGlueable_of_isSMulRegular (hf : IsSMulRegular M f) : IsGlueable R' f M :=
  isGlueable_iff.mpr fun m hm _ ↦ by rwa [hf.torsion'_powers_eq_bot, Submodule.mem_bot] at hm

/-- If `g : M → N` is injective and `N` is glueable for `(R → R', f)`, then so is `M`. In
particular submodules of glueable modules, and modules isomorphic to glueable ones, are
glueable. -/
theorem IsGlueable.of_injective {N : Type*} [AddCommGroup N] [Module R N] (hN : IsGlueable R' f N)
    {g : M →ₗ[R] N} (hg : Function.Injective g) : IsGlueable R' f M :=
  isGlueable_iff.mpr fun m ⟨s, hs⟩ hm ↦ hg <| by
    refine (isGlueable_iff.mp hN (g m) ⟨s, ?_⟩ ?_).trans (map_zero g).symm
    · rw [Submonoid.smul_def, ← map_smul, ← Submonoid.smul_def, hs, map_zero]
    · simpa using congr(g.baseChange R' $hm)

end Definition

section Category

open CategoryTheory

variable {R : Type u} (R' : Type*) [CommRing R] [CommRing R'] [Algebra R R'] (f : R)

/-- The `R`-modules that are glueable for `(R → R', f)` (`TauCeti.IsGlueable`), as a property of
objects of `ModuleCat R`. Its full subcategory is the source of the Beauville–Laszlo
equivalence. -/
def glueableModules : ObjectProperty (ModuleCat.{v} R) :=
  fun M ↦ IsGlueable R' f M

variable {R' f} in
/-- An object of `ModuleCat R` satisfies `TauCeti.glueableModules R' f` exactly when it is
glueable for `(R → R', f)`. -/
@[simp]
theorem glueableModules_iff {M : ModuleCat.{v} R} : glueableModules R' f M ↔ IsGlueable R' f M :=
  (Iff.rfl)

/-- A subobject of a glueable module is glueable. In particular the glueable modules are closed
under isomorphisms. -/
instance : (glueableModules R' f : ObjectProperty (ModuleCat.{v} R)).IsClosedUnderSubobjects where
  prop_of_mono g _ hN := glueableModules_iff.mpr <|
    (glueableModules_iff.mp hN).of_injective ((ModuleCat.mono_iff_injective g).mp ‹_›)

/-- A retract of a glueable module is glueable, since it is a subobject. -/
instance : (glueableModules R' f : ObjectProperty (ModuleCat.{v} R)).IsStableUnderRetracts where
  of_retract r hN := (glueableModules R' f).prop_of_mono r.i hN

end Category

section Localization

variable {R R' R₂ : Type*} [CommRing R] [CommRing R'] [CommRing R₂] [Algebra R R'] [Algebra R R₂]
  {f : R} [IsLocalization.Away f R₂] {M : Type*} [AddCommGroup M] [Module R M]

variable (R₂) in
/-- `M` is glueable for `(R → R', f)` if and only if the diagonal
`M → (R' ⊗[R] M) × (R_f ⊗[R] M)`, `m ↦ (1 ⊗ m, 1 ⊗ m)`, is injective: its kernel consists of the
`f`-power torsion elements `m` with `1 ⊗ m = 0` in `R' ⊗[R] M`. -/
theorem isGlueable_iff_injective_patchingDiagonal :
    IsGlueable R' f M ↔ Function.Injective (patchingDiagonal R R' R₂ M) := by
  rw [isGlueable_iff, injective_iff_map_eq_zero,
    ← IsLocalizedModule.ker_eq_torsion' (Submonoid.powers f) (TensorProduct.mk R R₂ M 1)]
  simp only [LinearMap.mem_ker, TensorProduct.mk_apply, patchingDiagonal_apply, Prod.mk_eq_zero]
  exact ⟨fun h m hm ↦ h m hm.2 hm.1, fun h m hm hm' ↦ h m ⟨hm', hm⟩⟩

end Localization

section GlueingPair

variable {R : Type u} {R' : Type v} [CommRing R] [CommRing R'] [Algebra R R'] {f : R}
  {M : Type*} [AddCommGroup M] [Module R M]

/-- **The torsion criterion for glueable modules** (Stacks, Tag 0BNW). For a glueing pair
`(R → R', f)`, an `R`-module `M` is glueable if and only if `m ↦ 1 ⊗ m` restricts to a bijection
from the `f`-power torsion of `M` onto the `f`-power torsion of `R' ⊗[R] M`. Surjectivity holds for
every module (`TauCeti.ExactSquare.surjOn_torsion'`). -/
theorem GlueingPair.isGlueable_iff_bijOn (h : GlueingPair R' f) :
    IsGlueable R' f M ↔ Set.BijOn (TensorProduct.mk R R' M 1)
      (Submodule.torsion' R M (Submonoid.powers f))
      (Submodule.torsion' R (R' ⊗[R] M) (Submonoid.powers f)) := by
  obtain ⟨L, _, _, _, _, _, _, _, hsq⟩ := h.exists_exactSquare (Localization.Away f)
  refine ⟨fun hM ↦ ⟨fun m ⟨s, hs⟩ ↦ ⟨s, ?_⟩, hM, hsq.surjOn_torsion' M⟩, fun hb ↦ hb.injOn⟩
  rw [Submonoid.smul_def] at hs ⊢
  rw [← LinearMap.map_smul, hs, map_zero]

/-- For a glueing pair `(R → R', f)`, every flat `R`-module is glueable
(Stacks, Tag 0BNX). -/
theorem GlueingPair.isGlueable_of_flat (h : GlueingPair R' f) [Module.Flat R M] :
    IsGlueable R' f M := by
  obtain ⟨L, _, _, _, _, _, _, _, hsq⟩ := h.exists_exactSquare (Localization.Away f)
  exact (isGlueable_iff_injective_patchingDiagonal (Localization.Away f)).mpr
    (hsq.injective_patchingDiagonal M)

end GlueingPair

section Recovery

variable {R R' : Type u} (R₂ L : Type u) [CommRing R] [CommRing R'] [CommRing R₂] [CommRing L]
  [Algebra R R'] [Algebra R R₂] [Algebra R L] [Algebra R' L] [Algebra R₂ L]
  [IsScalarTower R R' L] [IsScalarTower R R₂ L] {f : R} [IsLocalization.Away f R₂]
  (M : Type u) [AddCommGroup M] [Module R M]

/-- Over an exact square `R → R'`, `R_f → L`, an `R`-module `M` is glueable if and only if it
is recovered from its canonical patching datum `Can M = (R' ⊗[R] M, R_f ⊗[R] M, can)`: the unit
`M → sections (Can M)`, `m ↦ (1 ⊗ m, 1 ⊗ m)`, is bijective. -/
theorem ExactSquare.isGlueable_iff_bijective_canUnit (h : ExactSquare R R' R₂ L) :
    IsGlueable R' f M ↔ Function.Bijective (PatchingData.canUnit R R' R₂ L M) := by
  rw [isGlueable_iff_injective_patchingDiagonal R₂]
  refine ⟨h.bijective_canUnit M, fun hb m n hmn ↦ hb.1 (Subtype.ext ?_)⟩
  rw [PatchingData.coe_canUnit_apply, PatchingData.coe_canUnit_apply]
  simpa only [patchingDiagonal_apply] using hmn

end Recovery

end TauCeti
