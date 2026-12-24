/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Patching.Data
public import TauCeti.RingTheory.Patching.GlueingPair
import TauCeti.LinearAlgebra.Exact
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension
import TauCeti.LinearAlgebra.TensorProduct.TensorKer
import TauCeti.LinearAlgebra.TensorProduct.Torsion
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.RingTheory.Flat.TensorProduct
import TauCeti.RingTheory.FormalGlueing.Torsion
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.LocalRing.Module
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
`M` is glueable exactly when this map of torsion submodules is bijective (Stacks, Lemma 15.92.10).
Flat modules are glueable (Stacks, Remark 15.92.11), and so is every module without `f`-power
torsion, for instance every module on which `f` acts injectively or every module over `R` when
`f` is a unit.

## Main definitions

* `TauCeti.IsGlueable R' f M`: `M` is glueable for `(R → R', f)`.

## Main results

* `TauCeti.isGlueable_iff_injective_patchingDiagonal`: `M` is glueable if and only if the diagonal
  `M → (R' ⊗[R] M) × (R_f ⊗[R] M)` is injective.
* `TauCeti.GlueingPair.isGlueable_iff_bijOn`: for a glueing pair, `M` is glueable if and only if
  `M[f^∞] → (R' ⊗[R] M)[f^∞]` is bijective (Stacks, Lemma 15.92.10).
* `TauCeti.ExactSquare.isGlueable_iff_bijective_canUnit`: over an exact square with one side
  `R_f`, `M` is glueable if and only if it is recovered from its canonical patching datum.
* `TauCeti.GlueingPair.isGlueable_of_flat`: flat modules are glueable (Stacks, Remark 15.92.11).
* `TauCeti.isGlueable_of_isSMulRegular`: a module on which `f` acts injectively is glueable.
* `TauCeti.GlueingPair.flat_iff`: for a glueing pair, an `R`-module `M` is flat if and only if
  `R' ⊗[R] M` is flat over `R'` and `M_f` is flat over `R_f`.

## References

* [The Stacks Project, Section 15.92](https://stacks.math.columbia.edu/tag/0BNI), glueable
  modules: Lemma 15.92.10 (Tag 0BNW) and Remark 15.92.11 (Tag 0BNX).
* A. Beauville and Y. Laszlo, *Un lemme de descente*, C. R. Acad. Sci. Paris Sér. I Math. 320
  (1995), 335–340: descent of flatness.
-/

public section

open TensorProduct

namespace TauCeti

universe u v w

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

/-- For a glueing pair `(R → R', f)`, every flat `R`-module is glueable
(Stacks, Remark 15.92.11). -/
theorem GlueingPair.isGlueable_of_flat (h : GlueingPair R' f) [Module.Flat R M] :
    IsGlueable R' f M := by
  obtain ⟨R₂, L, _, _, _, _, _, _, _, _, _, _, hsq⟩ := h.exists_exactSquare
  exact (isGlueable_iff_injective_patchingDiagonal R₂).mpr (hsq.injective_patchingDiagonal M)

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

section Flat

variable {R : Type u} {R' : Type v} [CommRing R] [CommRing R'] [Algebra R R'] {f : R}

/-- For a glueing pair, an `R`-module killed by a power of `f` is its own base change to
`R'`. -/
private theorem GlueingPair.mk_bijective_of_pow_smul_eq_zero (h : GlueingPair R' f)
    {N : Type*} [AddCommGroup N] [Module R N] {n : ℕ} (hN : ∀ x : N, f ^ n • x = 0) :
    Function.Bijective (TensorProduct.mk R R' N 1) :=
  tensorProduct_mk_bijective_of_isTorsionBySet (h.quotientMap_bijective n)
    ((Module.isTorsionBySet_span_singleton_iff _).mpr hN)

/-- For a glueing pair, a module in which every element is killed by a power of `f` maps
injectively to its base change to `R'`. -/
private theorem GlueingPair.mk_injective_of_forall_exists_pow_smul_eq_zero (h : GlueingPair R' f)
    {T : Type*} [AddCommGroup T] [Module R T] (hT : ∀ t : T, ∃ n : ℕ, f ^ n • t = 0) :
    Function.Injective (TensorProduct.mk R R' T 1) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  -- `t ⊗ 1` already vanishes over a finitely generated submodule, which one power of `f` kills
  let t' : Submodule.span R {t} := ⟨t, Submodule.mem_span_singleton_self t⟩
  have h0 : (Submodule.span R {t}).subtype.rTensor R' (t' ⊗ₜ 1) =
      (Submodule.span R {t}).subtype.rTensor R' 0 := by
    have := congrArg (TensorProduct.comm R R' T) ht
    rwa [TensorProduct.mk_apply, TensorProduct.comm_tmul, map_zero,
      show (0 : T ⊗[R] R') = (Submodule.span R {t}).subtype.rTensor R' 0 by rw [map_zero]] at this
  obtain ⟨N, hNfg, hle, hN⟩ :=
    Submodule.FG.exists_rTensor_fg_inclusion_eq (Submodule.fg_span_singleton t) h0
  obtain ⟨s, rfl⟩ := hNfg
  choose n hn using hT
  have hkill (x : Submodule.span R (s : Set T)) : f ^ s.sup n • x = 0 := by
    have hspan : Submodule.span R (s : Set T) ≤ Submodule.torsionBy R T (f ^ s.sup n) := by
      refine Submodule.span_le.mpr fun y hy ↦ (Submodule.mem_torsionBy_iff _ _).mpr ?_
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := n) hy)
      rw [hk, add_comm, pow_add, mul_smul, hn, smul_zero]
    exact Subtype.ext ((Submodule.mem_torsionBy_iff _ _).mp (hspan x.property))
  have hx : Submodule.inclusion hle t' = 0 := by
    refine (h.mk_bijective_of_pow_smul_eq_zero hkill).injective ?_
    have := congrArg (TensorProduct.comm R _ R') hN
    rw [map_zero, map_zero, LinearMap.rTensor_tmul, TensorProduct.comm_tmul] at this
    rw [map_zero]
    exact this
  exact congrArg Subtype.val hx

variable {M : Type*} [AddCommGroup M] [Module R M] [Module.Flat R' (R' ⊗[R] M)]
  {K F : Type*} [AddCommGroup K] [Module R K] [AddCommGroup F] [Module R F] [Module.Flat R F]
  {i : K →ₗ[R] F} {π : F →ₗ[R] M}

omit [Module.Flat R' (R' ⊗[R] M)] [Module.Flat R F] in
/-- Over an exact square, let `0 → K → F → M → 0` be exact and `M` glueable. If
`a : R' ⊗[R] K` and `b : R_f ⊗[R] K` have images in `F` which agree on the overlap, then these
images come from a single `k : K`. -/
private theorem ExactSquare.exists_eq_one_tmul_of_patchingDifference_eq_zero
    {R₂ L : Type*} [CommRing R₂] [CommRing L] [Algebra R R₂] [Algebra R L] [Algebra R' L]
    [Algebra R₂ L] [IsScalarTower R R' L] [IsScalarTower R R₂ L] [Module.Flat R R₂]
    (hsq : ExactSquare R R' R₂ L) (hM : Function.Injective (patchingDiagonal R R' R₂ M))
    (hi : Function.Injective i) (hex : Function.Exact i π) {a : R' ⊗[R] K} {b : R₂ ⊗[R] K}
    (hab : patchingDifference R R' R₂ L F (i.baseChange R' a, i.baseChange R₂ b) = 0) :
    ∃ k : K, i.baseChange R' a = 1 ⊗ₜ i k ∧ b = 1 ⊗ₜ k := by
  obtain ⟨x, hx⟩ := (hsq.exact_patchingDiagonal_patchingDifference F _).mp hab
  rw [patchingDiagonal_apply, Prod.mk.injEq] at hx
  have hπ : π x = 0 := by
    refine hM ?_
    have hπi : π ∘ₗ i = 0 := hex.linearMap_comp_eq_zero
    rw [map_zero, patchingDiagonal_apply, Prod.mk_eq_zero]
    constructor
    · rw [← LinearMap.baseChange_tmul, hx.1, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
        hπi, LinearMap.baseChange_zero, LinearMap.zero_apply]
    · rw [← LinearMap.baseChange_tmul, hx.2, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
        hπi, LinearMap.baseChange_zero, LinearMap.zero_apply]
  obtain ⟨k, rfl⟩ := (hex x).mp hπ
  refine ⟨k, hx.1.symm, Module.Flat.lTensor_preserves_injective_linearMap (M := R₂) i hi ?_⟩
  rw [LinearMap.lTensor_tmul, ← LinearMap.baseChange_eq_lTensor]
  exact hx.2.symm

/-- Over an exact square, let `i : K → F` be injective with `F` flat. An element of `R' ⊗[R] K`
which vanishes both in `R' ⊗[R] F` and over the overlap is zero. -/
private theorem ExactSquare.eq_zero_of_baseChange_eq_zero_of_rTensor_eq_zero
    {R₂ L : Type*} [CommRing R₂] [CommRing L] [Algebra R R₂] [Algebra R L] [Algebra R' L]
    [Algebra R₂ L] [IsScalarTower R R' L] [IsScalarTower R R₂ L]
    (hsq : ExactSquare R R' R₂ L) (hi : Function.Injective i) {z : R' ⊗[R] K}
    (hzF : i.baseChange R' z = 0)
    (hzL : (IsScalarTower.toAlgHom R R' L).toLinearMap.rTensor K z = 0) : z = 0 := by
  obtain ⟨k, hk⟩ := (hsq.exact_patchingDiagonal_patchingDifference K (z, 0)).mp (by
    rw [patchingDifference_apply, map_zero, sub_zero]
    exact hzL)
  rw [patchingDiagonal_apply, Prod.mk.injEq] at hk
  have hik : i k = 0 := by
    refine hsq.injective_patchingDiagonal F ?_
    rw [map_zero, patchingDiagonal_apply, ← LinearMap.baseChange_tmul,
      ← LinearMap.baseChange_tmul, hk.1, hk.2, hzF, map_zero, Prod.mk_zero_zero]
  rw [(injective_iff_map_eq_zero i).mp hi k hik, tmul_zero] at hk
  exact hk.1.symm

omit [Module.Flat R' (R' ⊗[R] M)] in
/-- Let `0 → K → F → M → 0` be exact with `F` flat and `M` glueable. Then every element of the
kernel of `R' ⊗[R] K → R' ⊗[R] F` is `f` times another element of this kernel. -/
private theorem GlueingPair.exists_smul_eq_of_baseChange_eq_zero (h : GlueingPair R' f)
    (hM : IsGlueable R' f M) (hi : Function.Injective i) (hex : Function.Exact i π)
    {t : R' ⊗[R] K} (ht : i.baseChange R' t = 0) :
    ∃ u, i.baseChange R' u = 0 ∧ f • u = t := by
  obtain ⟨R₂, L, _, _, _, _, _, _, _, _, _, _, hsq⟩ := h.exists_exactSquare
  have : Module.Flat R R₂ := IsLocalization.flat R₂ (Submonoid.powers f)
  let φ (X : Type _) [AddCommGroup X] [Module R X] : R' ⊗[R] X →ₗ[R] L ⊗[R] X :=
    (IsScalarTower.toAlgHom R R' L).toLinearMap.rTensor X
  obtain ⟨c, hc⟩ : ∃ c : L, algebraMap R L f * c = 1 := by
    have := IsLocalization.Away.algebraMap_isUnit (S := L) (algebraMap R R' f)
    rw [← IsScalarTower.algebraMap_apply] at this
    exact this.exists_right_inv
  obtain ⟨⟨a, b⟩, hab⟩ := hsq.surjective_patchingDifference K (c • φ K t)
  -- the images of `a` and `b` in `F` agree over the overlap
  have hF : patchingDifference R R' R₂ L F (i.baseChange R' a, i.baseChange R₂ b) = 0 := by
    have key := congr(i.baseChange L $hab)
    have hφ : i.baseChange L (φ K t) = 0 := by
      rw [← LinearMap.rTensor_baseChange, ht, map_zero]
    rw [map_smul, hφ, smul_zero, patchingDifference_apply, map_sub] at key
    rw [patchingDifference_apply]
    dsimp only
    simp only [LinearMap.rTensor_baseChange]
    exact key
  obtain ⟨k, ha, hb⟩ := hsq.exists_eq_one_tmul_of_patchingDifference_eq_zero
    ((isGlueable_iff_injective_patchingDiagonal R₂).mp hM) hi hex hF
  have hau : i.baseChange R' (a - 1 ⊗ₜ k) = 0 := by
    rw [map_sub, LinearMap.baseChange_tmul, ha, sub_self]
  refine ⟨a - 1 ⊗ₜ k, hau, ?_⟩
  -- `f • u - t` vanishes in `F` and over the overlap
  refine sub_eq_zero.mp (hsq.eq_zero_of_baseChange_eq_zero_of_rTensor_eq_zero hi ?_ ?_)
  · rw [map_sub, LinearMap.map_smul_of_tower, hau, ht, smul_zero, sub_zero]
  have hu : φ K (a - 1 ⊗ₜ k) = c • φ K t := by
    rw [← hab, hb, patchingDifference_apply, map_sub]
    simp [φ]
  change φ K (f • (a - 1 ⊗ₜ k) - t) = 0
  rw [map_sub, map_smul, hu, ← algebraMap_smul L f, smul_smul, hc, one_smul, sub_self]

/-- Let `0 → K → F → M → 0` be exact with `F` flat, `M` glueable and `R' ⊗[R] M` flat over `R'`.
Then `N ⊗[R] K → N ⊗[R] F` is injective for every `N` killed by a power of `f`. -/
private theorem GlueingPair.lTensor_injective_of_pow_smul_eq_zero (h : GlueingPair R' f)
    (hM : IsGlueable R' f M) (hi : Function.Injective i) (hex : Function.Exact i π)
    (hπ : Function.Surjective π) {N : Type*} [AddCommGroup N] [Module R N] {n : ℕ}
    (hN : ∀ x : N, f ^ n • x = 0) : Function.Injective (i.lTensor N) := by
  -- first for a module `P` over `R'`
  have key (P : Type (max v _)) [AddCommGroup P] [Module R P] [Module R' P]
      [IsScalarTower R R' P] (hP : ∀ p : P, f ^ n • p = 0) : Function.Injective (i.lTensor P) := by
    have hdiv (m : ℕ) (t : R' ⊗[R] K) (ht : i.baseChange R' t = 0) :
        ∃ u, i.baseChange R' u = 0 ∧ f ^ m • u = t := by
      induction m generalizing t with
      | zero => exact ⟨t, ht, by rw [pow_zero, one_smul]⟩
      | succ m ih =>
        obtain ⟨u, hu, rfl⟩ := h.exists_smul_eq_of_baseChange_eq_zero hM hi hex ht
        obtain ⟨w, hw, rfl⟩ := ih u hu
        exact ⟨w, hw, by rw [pow_succ', mul_smul]⟩
    have : Subsingleton (P ⊗[R'] LinearMap.ker (i.baseChange R')) := by
      have hPI : Module.IsTorsionBySet R' P (Ideal.span {algebraMap R R' (f ^ n)}) :=
        (Module.isTorsionBySet_span_singleton_iff _).mpr fun p ↦ by
          rw [algebraMap_smul]; exact hP p
      have htop : Ideal.span {algebraMap R R' (f ^ n)} •
          (⊤ : Submodule R' (LinearMap.ker (i.baseChange R'))) = ⊤ := by
        refine eq_top_iff.mpr fun t _ ↦ ?_
        obtain ⟨u, hu, htu⟩ := hdiv n t.val t.property
        have : t = algebraMap R R' (f ^ n) • (⟨u, hu⟩ : LinearMap.ker (i.baseChange R')) :=
          Subtype.ext (by rw [Submodule.coe_smul, algebraMap_smul]; exact htu.symm)
        rw [this]
        exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial
      exact subsingleton_tensorProduct_of_isTorsionBySet_left hPI htop
    have hexπ : Function.Exact (i.baseChange R') (π.baseChange R') := by
      simpa only [LinearMap.baseChange_eq_lTensor] using lTensor_exact R' hex hπ
    have hπ' : Function.Surjective (π.baseChange R') := by
      simpa only [LinearMap.baseChange_eq_lTensor] using LinearMap.lTensor_surjective R' hπ
    have hinj : Function.Injective ((i.baseChange R').lTensor P) :=
      LinearMap.lTensor_injective_of_subsingleton_tensor_ker hexπ hπ' P
    exact (i.injective_lTensor_baseChange_iff R' P).mp hinj
  have hP : Function.Injective (i.lTensor (R' ⊗[R] N)) :=
    key _ fun p ↦ isTorsionBy_tensorProduct_right (R := R) (S := R) (r := f ^ n) hN (x := p)
  let E := LinearEquiv.ofBijective _ (h.mk_bijective_of_pow_smul_eq_zero hN)
  have hs : Function.Injective ((TensorProduct.mk R R' N 1).rTensor K) := (E.rTensor K).injective
  have := hP.comp hs
  rw [← LinearMap.coe_comp, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor,
    LinearMap.coe_comp] at this
  exact this.of_comp

/-- Let `M` be a glueable module over a glueing pair with `R' ⊗[R] M` flat over `R'`. If a power
of `f` maps `A` into the submodule `J`, then `M ⊗[R] J → M ⊗[R] A` is injective. -/
private theorem GlueingPair.lTensor_subtype_injective_of_pow_smul_mem (h : GlueingPair R' f)
    (hM : IsGlueable R' f M) {A : Type*} [AddCommGroup A] [Module R A] (J : Submodule R A) {n : ℕ}
    (hJ : ∀ x : A, f ^ n • x ∈ J) : Function.Injective (J.subtype.lTensor M) := by
  -- a presentation `0 → K → F → M → 0` with `F` free
  let π : (M →₀ R) →ₗ[R] M := Finsupp.linearCombination R id
  let i : LinearMap.ker π →ₗ[R] (M →₀ R) := (LinearMap.ker π).subtype
  have hi : Function.Injective i := Submodule.injective_subtype _
  have hex : Function.Exact i π := LinearMap.exact_subtype_ker_map π
  have hπ : Function.Surjective π := Finsupp.linearCombination_id_surjective R M
  have hC (x : A ⧸ J) : f ^ n • x = 0 :=
    (Module.isTorsionBy_quotient_iff J _).mpr hJ (x := x)
  have hL : Function.Injective (i.lTensor (A ⧸ J)) :=
    h.lTensor_injective_of_pow_smul_eq_zero (K := LinearMap.ker π) (F := M →₀ R) hM hi hex hπ hC
  have hK : Function.Injective (i.rTensor (A ⧸ J)) :=
    (LinearMap.lTensor_inj_iff_rTensor_inj _ i).mp hL
  exact lTensor_injective_of_exact_of_exact_of_rTensor_injective
    (M₁ := LinearMap.ker π) (M₂ := M →₀ R) hex hπ
    (LinearMap.exact_subtype_mkQ J) J.mkQ_surjective hK
    (Module.Flat.lTensor_preserves_injective_linearMap _ J.injective_subtype)

/-- For a glueing pair with `R' ⊗[R] M` flat over `R'`, an injective linear map `c : N → R` from a
module killed by a power of `f` stays injective after tensoring with `M`. -/
private theorem GlueingPair.rTensor_injective_of_pow_smul_eq_zero (h : GlueingPair R' f)
    {N : Type*} [AddCommGroup N] [Module R N] {n : ℕ} (hN : ∀ x : N, f ^ n • x = 0)
    {c : N →ₗ[R] R} (hc : Function.Injective c) : Function.Injective (c.rTensor M) := by
  have hb := h.mk_bijective_of_pow_smul_eq_zero hN
  let g : R' ⊗[R] N →ₗ[R'] R' :=
    (AlgebraTensorModule.rid R R' R').toLinearMap ∘ₗ c.baseChange R'
  have hg : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    obtain ⟨x, rfl⟩ := hb.surjective w
    have hx : algebraMap R R' (c x) = 0 := by
      simpa [g, Algebra.algebraMap_eq_smul_one] using hw
    have htor : c x ∈ Submodule.torsion' R R (Submonoid.powers f) :=
      ⟨⟨_, n, rfl⟩, by
        rw [Submonoid.smul_def, ← map_smul]
        exact (congrArg c (hN x)).trans c.map_zero⟩
    have hc0 : c x = 0 :=
      h.torsion_bijOn.injOn htor (zero_mem _) (by rw [hx, map_zero])
    have : x = 0 := hc (hc0.trans c.map_zero.symm)
    rw [this, map_zero]
  have hG := (LinearMap.injective_rTensor_iff_injective_rTensor_restrictScalars M g).mp
    (Module.Flat.rTensor_preserves_injective_linearMap (M := R' ⊗[R] M) g hg)
  have hgs : g.restrictScalars R ∘ₗ TensorProduct.mk R R' N 1 = Algebra.linearMap R R' ∘ₗ c := by
    ext x
    simp [g, Algebra.algebraMap_eq_smul_one]
  let E := LinearEquiv.ofBijective _ hb
  have hs : Function.Injective ((TensorProduct.mk R R' N 1).rTensor M) := (E.rTensor M).injective
  have := hG.comp hs
  rw [← LinearMap.coe_comp, ← LinearMap.rTensor_comp, hgs, LinearMap.rTensor_comp,
    LinearMap.coe_comp] at this
  exact this.of_comp

variable (R₂ : Type*) [CommRing R₂] [Algebra R R₂] [IsLocalization.Away f R₂]

/-- For a glueing pair, a glueable module which is flat on both pieces is flat. -/
private theorem GlueingPair.flat_of_isGlueable (h : GlueingPair R' f) (hM : IsGlueable R' f M)
    [Module.Flat R₂ (R₂ ⊗[R] M)] : Module.Flat R M := by
  have : Module.Flat R R₂ := IsLocalization.flat R₂ (Submonoid.powers f)
  have : Module.Flat R (R₂ ⊗[R] M) := Module.Flat.trans R R₂ _
  refine Module.Flat.iff_lTensor_injective'.mpr fun I ↦ ?_
  rw [injective_iff_map_eq_zero]
  intro y hy
  -- over `R_f` the module is flat, so a power of `f` kills `y`
  obtain ⟨n, hn⟩ : ∃ n : ℕ, f ^ n • y = 0 := by
    have h0 : (TensorProduct.mk R R₂ M 1).rTensor I y = 0 :=
      Module.Flat.rTensor_apply_eq_zero_of_lTensor_apply_eq_zero _ I.injective_subtype hy
    have h1 : AlgebraTensorModule.rTensor R I (TensorProduct.mk R R₂ M 1) y = 0 := by
      rw [AlgebraTensorModule.coe_rTensor]
      exact h0
    have := (IsLocalizedModule.eq_zero_iff (Submonoid.powers f)
      (AlgebraTensorModule.rTensor R I (TensorProduct.mk R R₂ M 1))).mp h1
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := this
    exact ⟨n, hn⟩
  let μ : I →ₗ[R] I := f ^ n • LinearMap.id
  have hμ_apply (x : I) : μ x = f ^ n • x := by simp [μ]
  have hμ : μ.rangeRestrict.lTensor M y = 0 := by
    refine h.lTensor_subtype_injective_of_pow_smul_mem hM (LinearMap.range μ) (n := n)
      (fun x ↦ ⟨x, hμ_apply x⟩) ?_
    rw [map_zero, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
      LinearMap.subtype_comp_codRestrict, LinearMap.lTensor_smul, LinearMap.lTensor_id]
    exact hn
  obtain ⟨z, rfl⟩ := (lTensor_exact M (LinearMap.exact_subtype_rangeRestrict μ)
    μ.surjective_rangeRestrict y).mp hμ
  -- `z` lives on the `f ^ n`-torsion `P` of `I`, where `R'` computes the tensor product
  suffices z = 0 by rw [this, map_zero]
  have hP (x : LinearMap.ker μ) : f ^ n • x = 0 := Subtype.ext <| by
    rw [Submodule.coe_smul, ZeroMemClass.coe_zero, ← hμ_apply, LinearMap.mem_ker.mp x.property]
  let c : LinearMap.ker μ →ₗ[R] R := I.subtype ∘ₗ (LinearMap.ker μ).subtype
  have hc : Function.Injective c := I.injective_subtype.comp (Submodule.injective_subtype _)
  have hcM : Function.Injective (c.rTensor M) := h.rTensor_injective_of_pow_smul_eq_zero hP hc
  have hz : c.lTensor M z = 0 := by
    rw [LinearMap.lTensor_comp, LinearMap.comp_apply, hy]
  refine (injective_iff_map_eq_zero _).mp ((LinearMap.lTensor_inj_iff_rTensor_inj M c).mpr hcM) z hz

/-- If `1 ⊗ t = 0` in `S ⊗[R] M` for every `t ∈ T`, then `M` and `M ⧸ T` have the same base change
to `S`. -/
private theorem baseChange_mkQ_bijective_of_forall_one_tmul_eq_zero {R S M : Type*} [CommRing R]
    [CommRing S] [Algebra R S] [AddCommGroup M] [Module R M] (T : Submodule R M)
    (hT : ∀ t ∈ T, (1 : S) ⊗ₜ[R] t = 0) : Function.Bijective (T.mkQ.baseChange S) := by
  have h0 : T.subtype.lTensor S = 0 :=
    TensorProduct.ext' fun r t ↦ by
      rw [LinearMap.lTensor_tmul, LinearMap.zero_apply, Submodule.subtype_apply,
        ← mul_one r, ← smul_eq_mul, ← smul_tmul', hT t t.property, smul_zero]
  rw [LinearMap.baseChange_eq_lTensor]
  refine ⟨?_, LinearMap.lTensor_surjective S T.mkQ_surjective⟩
  rw [← LinearMap.ker_eq_bot,
    LinearMap.exact_iff.mp (lTensor_exact S (LinearMap.exact_subtype_mkQ T) T.mkQ_surjective),
    h0, LinearMap.range_zero]

omit [Module.Flat R' (R' ⊗[R] M)] in
/-- The quotient of `M` by the kernel of the diagonal `M → (R' ⊗[R] M) × M_f` is glueable. -/
private theorem isGlueable_quotient_ker_patchingDiagonal :
    IsGlueable R' f (M ⧸ LinearMap.ker (patchingDiagonal R R' R₂ M)) := by
  let T : Submodule R M := LinearMap.ker (patchingDiagonal R R' R₂ M)
  have hT (t : M) (ht : t ∈ T) : (1 : R') ⊗ₜ[R] t = 0 ∧ (1 : R₂) ⊗ₜ[R] t = 0 := by
    rwa [LinearMap.mem_ker, patchingDiagonal_apply, Prod.mk_eq_zero] at ht
  have hb := baseChange_mkQ_bijective_of_forall_one_tmul_eq_zero (S := R') T fun t ht ↦ (hT t ht).1
  have hb₂ := baseChange_mkQ_bijective_of_forall_one_tmul_eq_zero (S := R₂) T
    fun t ht ↦ (hT t ht).2
  rw [isGlueable_iff_injective_patchingDiagonal R₂, injective_iff_map_eq_zero]
  intro q hq
  obtain ⟨m, rfl⟩ := T.mkQ_surjective q
  rw [patchingDiagonal_apply, Prod.mk_eq_zero] at hq
  refine (Submodule.Quotient.mk_eq_zero T).mpr (LinearMap.mem_ker.mpr ?_)
  rw [patchingDiagonal_apply, Prod.mk_eq_zero]
  exact ⟨hb.injective (by rw [LinearMap.baseChange_tmul, map_zero]; exact hq.1),
    hb₂.injective (by rw [LinearMap.baseChange_tmul, map_zero]; exact hq.2)⟩

omit [Module.Flat R' (R' ⊗[R] M)] in
/-- **Flatness is detected on the two pieces of a glueing pair** (Beauville–Laszlo). For a
glueing pair `(R → R', f)`, an `R`-module `M` is flat over `R` if and only if `R' ⊗[R] M` is flat
over `R'` and `R_f ⊗[R] M` is flat over `R_f`. The module need not be glueable. -/
theorem GlueingPair.flat_iff (h : GlueingPair R' f) :
    Module.Flat R M ↔ Module.Flat R' (R' ⊗[R] M) ∧ Module.Flat R₂ (R₂ ⊗[R] M) := by
  refine ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩, fun ⟨_, _⟩ ↦ ?_⟩
  -- `T` is the obstruction to glueability, and `M ⧸ T` is flat on both pieces and glueable
  let T : Submodule R M := LinearMap.ker (patchingDiagonal R R' R₂ M)
  have hT (t : T) : (1 : R') ⊗ₜ[R] (t : M) = 0 ∧ (1 : R₂) ⊗ₜ[R] (t : M) = 0 := by
    have := LinearMap.mem_ker.mp t.property
    rwa [patchingDiagonal_apply, Prod.mk_eq_zero] at this
  have hbT := baseChange_mkQ_bijective_of_forall_one_tmul_eq_zero (S := R') T
    fun t ht ↦ (hT ⟨t, ht⟩).1
  have hbT₂ := baseChange_mkQ_bijective_of_forall_one_tmul_eq_zero (S := R₂) T
    fun t ht ↦ (hT ⟨t, ht⟩).2
  have : Module.Flat R' (R' ⊗[R] (M ⧸ T)) :=
    Module.Flat.of_linearEquiv (LinearEquiv.ofBijective _ hbT).symm
  have : Module.Flat R₂ (R₂ ⊗[R] (M ⧸ T)) :=
    Module.Flat.of_linearEquiv (LinearEquiv.ofBijective _ hbT₂).symm
  have : Module.Flat R (M ⧸ T) :=
    h.flat_of_isGlueable R₂ (isGlueable_quotient_ker_patchingDiagonal R₂)
  -- since `M ⧸ T` is flat, `R' ⊗ T` embeds into `R' ⊗ M`, so it vanishes
  have hsub : Subsingleton (R' ⊗[R] T) := by
    have hTR := LinearMap.lTensor_injective_of_exact_of_flat T.mkQ T.mkQ_surjective T.subtype
      T.injective_subtype (LinearMap.exact_subtype_mkQ T) R'
    have h0 : T.subtype.lTensor R' = 0 := LinearMap.ext fun x ↦ by
      refine hbT.injective ?_
      rw [LinearMap.zero_apply, map_zero, LinearMap.baseChange_eq_lTensor,
        ← LinearMap.lTensor_comp_apply, (LinearMap.exact_subtype_mkQ T).linearMap_comp_eq_zero,
        LinearMap.lTensor_zero, LinearMap.zero_apply]
    rw [h0] at hTR
    exact ⟨fun x y ↦ hTR rfl⟩
  have hbot : T = ⊥ := by
    refine (Submodule.eq_bot_iff T).mpr fun t ht ↦ ?_
    have htor (x : T) : ∃ n : ℕ, f ^ n • x = 0 := by
      obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers f)
        (TensorProduct.mk R R₂ M 1)).mp (hT x).2
      exact ⟨n, Subtype.ext hn⟩
    have h0 : (⟨t, ht⟩ : T) = 0 :=
      h.mk_injective_of_forall_exists_pow_smul_eq_zero htor (Subsingleton.elim _ _)
    exact congrArg Subtype.val h0
  exact Module.Flat.of_linearEquiv (Submodule.quotEquivOfEqBot T hbot).symm

end Flat

end TauCeti
