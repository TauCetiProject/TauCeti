/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Patching.Data
public import TauCeti.RingTheory.Patching.GlueingPair
import Mathlib.RingTheory.Localization.BaseChange
import TauCeti.Algebra.Module.LocalizedModule.Kernel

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
`M` is glueable exactly when this map of torsion submodules is bijective (Stacks, Lemma 15.92.10).
Flat modules are glueable (Stacks, Remark 15.92.11), and so is every module without `f`-power
torsion, for instance every module on which `f` acts injectively or every module over `R` when
`f` is a unit.

## Main definitions

* `TauCeti.IsGlueable R' f M`: `M` is glueable for `(R → R', f)`.

## Main results

* `TauCeti.isGlueable_iff_injective_patchingDiagonal`: `M` is glueable if and only if the diagonal
  `M → (R' ⊗[R] M) × (R_f ⊗[R] M)` is injective.
* `TauCeti.ExactSquare.surjOn_torsion'`: over an exact square `R → R'`, `R_f → R'_f`, every
  `f`-power torsion element of `R' ⊗[R] M` comes from an `f`-power torsion element of `M`.
* `TauCeti.GlueingPair.isGlueable_iff_bijOn`: for a glueing pair, `M` is glueable if and only if
  `M[f^∞] → (R' ⊗[R] M)[f^∞]` is bijective (Stacks, Lemma 15.92.10).
* `TauCeti.GlueingPair.isGlueable_iff_bijective_canUnit`: for a glueing pair, `M` is glueable if
  and only if it is recovered as the sections of its canonical patching datum.
* `TauCeti.GlueingPair.isGlueable_of_flat`: flat modules are glueable (Stacks, Remark 15.92.11).
* `TauCeti.isGlueable_of_isSMulRegular`: a module on which `f` acts injectively is glueable.

## References

* [The Stacks Project, Section 15.92](https://stacks.math.columbia.edu/tag/0BNI), glueable
  modules: Lemma 15.92.10 (Tag 0BNW) and Remark 15.92.11 (Tag 0BNX).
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

end Definition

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

section ExactSquare

variable {R R' R₂ L : Type*} [CommRing R] [CommRing R'] [CommRing R₂] [CommRing L]
  [Algebra R R'] [Algebra R R₂] [Algebra R L] [Algebra R' L] [Algebra R₂ L]
  [IsScalarTower R R' L] [IsScalarTower R R₂ L] {f : R} [IsLocalization.Away f R₂]
  (M : Type*) [AddCommGroup M] [Module R M]

/-- Over an exact square `R → R'`, `R_f → L`, every `f`-power torsion element `t` of
`R' ⊗[R] M` is `1 ⊗ m` for an `f`-power torsion element `m` of `M` (Stacks, Lemma 15.92.10): the
pair `(t, 0)` vanishes in `L ⊗[R] M`, where `f` acts invertibly, so it comes from `M`. For a
glueing pair the overlap `L` is a localization `R'_f`. -/
theorem ExactSquare.surjOn_torsion' (h : ExactSquare R R' R₂ L) :
    Set.SurjOn (TensorProduct.mk R R' M 1) (Submodule.torsion' R M (Submonoid.powers f))
      (Submodule.torsion' R (R' ⊗[R] M) (Submonoid.powers f)) := by
  rintro t ⟨⟨_, n, rfl⟩, ht⟩
  rw [Submonoid.smul_def] at ht
  have hu : IsUnit (algebraMap R L (f ^ n)) := by
    rw [IsScalarTower.algebraMap_apply R R₂ L, map_pow]
    exact ((IsLocalization.Away.algebraMap_isUnit (S := R₂) f).pow n).map (algebraMap R₂ L)
  have h0 : patchingDifference R R' R₂ L M (t, 0) = 0 := by
    rw [patchingDifference_apply, map_zero, sub_zero, ← hu.smul_eq_zero, algebraMap_smul,
      ← LinearMap.map_smul, ht, map_zero]
  obtain ⟨m, hm⟩ := (h.exact_patchingDiagonal_patchingDifference M (t, 0)).mp h0
  rw [patchingDiagonal_apply, Prod.mk.injEq] at hm
  refine ⟨m, ?_, hm.1⟩
  rw [← IsLocalizedModule.ker_eq_torsion' (Submonoid.powers f) (TensorProduct.mk R R₂ M 1)]
  exact hm.2

end ExactSquare

section GlueingPair

variable {R : Type u} {R' : Type v} [CommRing R] [CommRing R'] [Algebra R R'] {f : R}
  {M : Type*} [AddCommGroup M] [Module R M]

/-- A glueing pair has an exact square of localizations `R → R'`, `R_f → R'_f`. This lets the
statements below avoid choosing the two localizations. -/
private theorem GlueingPair.exists_exactSquare (h : GlueingPair R' f) :
    ∃ (R₂ : Type u) (L : Type v) (_ : CommRing R₂) (_ : CommRing L) (_ : Algebra R R₂)
      (_ : Algebra R L) (_ : Algebra R' L) (_ : Algebra R₂ L) (_ : IsScalarTower R R' L)
      (_ : IsScalarTower R R₂ L) (_ : IsLocalization.Away f R₂)
      (_ : IsLocalization.Away (algebraMap R R' f) L), ExactSquare R R' R₂ L := by
  let : Algebra (Localization.Away f) (Localization.Away (algebraMap R R' f)) :=
    (IsLocalization.Away.map (Localization.Away f) (Localization.Away (algebraMap R R' f))
      (algebraMap R R') f).toAlgebra
  have : IsScalarTower R (Localization.Away f) (Localization.Away (algebraMap R R' f)) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ by
      rw [RingHom.algebraMap_toAlgebra, IsLocalization.Away.map, IsLocalization.map_eq,
        IsScalarTower.algebraMap_apply R R' (Localization.Away (algebraMap R R' f))]
  exact ⟨Localization.Away f, Localization.Away (algebraMap R R' f), inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, h.exactSquare _ _⟩

/-- **The torsion criterion for glueable modules** (Stacks, Lemma 15.92.10). For a glueing pair
`(R → R', f)`, an `R`-module `M` is glueable if and only if `m ↦ 1 ⊗ m` restricts to a bijection
from the `f`-power torsion of `M` onto the `f`-power torsion of `R' ⊗[R] M`. Surjectivity holds for
every module (`TauCeti.ExactSquare.surjOn_torsion'`). -/
theorem GlueingPair.isGlueable_iff_bijOn (h : GlueingPair R' f) :
    IsGlueable R' f M ↔ Set.BijOn (TensorProduct.mk R R' M 1)
      (Submodule.torsion' R M (Submonoid.powers f))
      (Submodule.torsion' R (R' ⊗[R] M) (Submonoid.powers f)) := by
  obtain ⟨R₂, L, _, _, _, _, _, _, _, _, _, _, hsq⟩ := h.exists_exactSquare
  refine ⟨fun hM ↦ ⟨fun m ⟨s, hs⟩ ↦ ⟨s, ?_⟩, hM, hsq.surjOn_torsion' M⟩, fun hb ↦ hb.injOn⟩
  rw [Submonoid.smul_def] at hs ⊢
  rw [← LinearMap.map_smul, hs, map_zero]

/-- **Flat modules are glueable** (Stacks, Remark 15.92.11): tensoring the exact square of a
glueing pair with a flat module keeps its diagonal injective. -/
theorem GlueingPair.isGlueable_of_flat (h : GlueingPair R' f) [Module.Flat R M] :
    IsGlueable R' f M := by
  obtain ⟨R₂, L, _, _, _, _, _, _, _, _, _, _, hsq⟩ := h.exists_exactSquare
  exact (isGlueable_iff_injective_patchingDiagonal R₂).mpr (hsq.injective_patchingDiagonal M)

end GlueingPair

section Recovery

variable {R R' : Type u} (R₂ L : Type u) [CommRing R] [CommRing R'] [CommRing R₂] [CommRing L]
  [Algebra R R'] [Algebra R R₂] [Algebra R L] [Algebra R' L] [Algebra R₂ L]
  [IsScalarTower R R' L] [IsScalarTower R R₂ L] {f : R} [IsLocalization.Away f R₂]
  [IsLocalization.Away (algebraMap R R' f) L] (M : Type u) [AddCommGroup M] [Module R M]

/-- For a glueing pair `(R → R', f)`, an `R`-module `M` is glueable if and only if it is recovered
from its canonical patching datum `Can M = (R' ⊗[R] M, R_f ⊗[R] M, can)` over the square
`R → R'`, `R_f → R'_f`: the unit `M → sections (Can M)`, `m ↦ (1 ⊗ m, 1 ⊗ m)`, is bijective. -/
theorem GlueingPair.isGlueable_iff_bijective_canUnit (h : GlueingPair R' f) :
    IsGlueable R' f M ↔ Function.Bijective (PatchingData.canUnit R R' R₂ L M) := by
  rw [isGlueable_iff_injective_patchingDiagonal R₂]
  refine ⟨(h.exactSquare R₂ L).bijective_canUnit M, fun hb m n hmn ↦ hb.1 (Subtype.ext ?_)⟩
  rw [PatchingData.coe_canUnit_apply, PatchingData.coe_canUnit_apply]
  simpa only [patchingDiagonal_apply] using hmn

end Recovery

end TauCeti
