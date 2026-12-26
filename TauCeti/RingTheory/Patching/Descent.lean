/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Patching.BeauvilleLaszlo
import TauCeti.LinearAlgebra.Exact
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension
import TauCeti.LinearAlgebra.TensorProduct.TensorKer
import TauCeti.LinearAlgebra.TensorProduct.Torsion
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.RingTheory.Flat.TensorProduct
import TauCeti.RingTheory.FormalGlueing.Detection
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Descent of finite projectivity and flatness along a glueing pair

Let `R → R'` be a map of commutative rings and `f ∈ R`, write `f'` for the image of `f` in `R'`
and `R_f` for a localization of `R` away from `f`. This file shows that, for a glueing pair
`(R → R', f)` (`TauCeti.GlueingPair`), an arbitrary `R`-module `M` is finite projective if and
only if `R' ⊗[R] M` and `R_f ⊗[R] M` are finite projective over `R'` and `R_f` (Stacks,
Lemma 15.92.19). No noetherian hypothesis and no flatness of `R → R'` is needed, so this applies
to the `f`-adic completion of any ring in which `f` is a nonzerodivisor.

Flatness descends in the same way: `M` is flat over `R` if and only if `R' ⊗[R] M` is flat over
`R'` and `R_f ⊗[R] M` is flat over `R_f`. The proof treats glueable modules first
(`TauCeti.IsGlueable`), and then shows that the kernel of
`M → (R' ⊗[R] M) × (R_f ⊗[R] M)` vanishes when both pieces are flat.

The Beauville–Laszlo theorem (`TauCeti.GlueingPair.bijective_compareLeft`) glues finite
projective pieces over `R'` and `R_f` to the module of sections of their patching datum, which is
finite projective over `R` (`TauCeti.GlueingPair.projective_sections`). The converse direction
proved here starts from an arbitrary `R`-module `M`, not assumed glueable, whose canonical datum
`Can M = (R' ⊗[R] M, R_f ⊗[R] M, can)` has finite projective pieces: then the unit
`M → sections (Can M)` is bijective, so `M` is finite projective and recovered from its canonical
datum.

The argument needs only that `R → R'` induces isomorphisms `R ⧸ (fⁿ) ≃ R' ⧸ (f'ⁿ)` for all `n`,
before the Beauville–Laszlo theorem is applied. Then:

* extension of scalars to `R'` does not change an `f`-power torsion module `X`: `x ↦ 1 ⊗ x` is a
  bijection `X → R' ⊗[R] X` (`TauCeti.tensorProduct_mk_bijective_of_isTorsion'`);
* hence a module `X` with `R' ⊗[R] X = 0` and `R_f ⊗[R] X = 0` vanishes, since the second
  condition says that `X` is `f`-power torsion
  (`TauCeti.subsingleton_of_baseChange_and_localized_of_quotientMap_bijective`);
* hence a linear map `g : M → N` to a flat module is bijective as soon as its two scalar
  extensions are, since these vanishing conditions hold for its cokernel and, `N` being flat,
  for its kernel (`LinearMap.bijective_of_baseChange_and_localized_of_quotientMap_bijective`).

These two detection steps live in `TauCeti.RingTheory.FormalGlueing.Detection`, beside their
flat-base-change versions.

The unit `M → sections (Can M)` has bijective scalar extensions by the Beauville–Laszlo theorem,
and its target is finite projective when the two pieces are.

## Main results

* `TauCeti.GlueingPair.bijective_canUnit_of_finite_projective_baseChange`: for a glueing pair, a
  module with finite projective extensions to `R'` and `R_f` is recovered from its canonical datum.
* `TauCeti.GlueingPair.finite_and_projective_iff`: for a glueing pair, a module is finite
  projective if and only if its extensions to `R'` and `R_f` are (Stacks, Lemma 15.92.19).
* `TauCeti.GlueingPair.flat_iff`: for a glueing pair, an `R`-module `M` is flat if and only if
  `R' ⊗[R] M` is flat over `R'` and `R_f ⊗[R] M` is flat over `R_f`.

## References

* [The Stacks Project, Section 15.92](https://stacks.math.columbia.edu/tag/0BNI), Lemma 15.92.19.
* A. Beauville and Y. Laszlo, *Un lemme de descente*, C. R. Acad. Sci. Paris Sér. I Math. 320
  (1995), 335–340: descent of flatness.
-/

public section

open TensorProduct

namespace TauCeti

section GlueingPair

universe u

variable {R R' R₂ : Type u} [CommRing R] [CommRing R'] [CommRing R₂] [Algebra R R']
  [Algebra R R₂] {f : R} [IsLocalization.Away f R₂] (h : GlueingPair R' f)
  (M : Type u) [AddCommGroup M] [Module R M]
include h

variable (R₂)

/-- **Finite projective modules are recovered from their canonical data.** For a glueing pair
`(R → R', f)` and an `R`-module `M` whose extensions of scalars to `R'` and `R_f` are finite
projective, the unit `M → sections (Can M)`, `m ↦ (1 ⊗ m, 1 ⊗ m)`, is bijective. In particular
`M` is glueable (`TauCeti.ExactSquare.isGlueable_iff_bijective_canUnit`). -/
theorem GlueingPair.bijective_canUnit_of_finite_projective_baseChange (L : Type u)
    [CommRing L] [Algebra R L] [Algebra R' L] [Algebra R₂ L] [IsScalarTower R R' L]
    [IsScalarTower R R₂ L]
    [IsLocalization.Away (algebraMap R R' f) L]
    [Module.Finite R' (R' ⊗[R] M)] [Module.Projective R' (R' ⊗[R] M)]
    [Module.Finite R₂ (R₂ ⊗[R] M)] [Module.Projective R₂ (R₂ ⊗[R] M)] :
    Function.Bijective (PatchingData.canUnit R R' R₂ L M) := by
  have := h.projective_sections (PatchingData.can R R' R₂ L M)
  refine LinearMap.bijective_of_baseChange_and_localized_of_quotientMap_bijective (R₂ := R₂)
    (N := (PatchingData.can R R' R₂ L M).sections)
    (PatchingData.canUnit R R' R₂ L M) h.quotientMap_bijective ?_ ?_
  · rw [← (h.bijective_compareLeft _).of_comp_iff', ← LinearMap.coe_comp,
      PatchingData.compareLeft_can_comp_baseChange_canUnit]
    exact Function.bijective_id
  · rw [← ((PatchingData.can R R' R₂ L M).bijective_compareRight f).of_comp_iff',
      ← LinearMap.coe_comp, PatchingData.compareRight_can_comp_baseChange_canUnit]
    exact Function.bijective_id

/-- **Finite projectivity descends along a glueing pair** (Stacks, Lemma 15.92.19). For a glueing
pair `(R → R', f)`, an arbitrary `R`-module `M` is finite projective if and only if `R' ⊗[R] M`
is finite projective over `R'` and `R_f ⊗[R] M` is finite projective over `R_f`. -/
theorem GlueingPair.finite_and_projective_iff :
    Module.Finite R M ∧ Module.Projective R M ↔
      (Module.Finite R' (R' ⊗[R] M) ∧ Module.Projective R' (R' ⊗[R] M)) ∧
        (Module.Finite R₂ (R₂ ⊗[R] M) ∧ Module.Projective R₂ (R₂ ⊗[R] M)) := by
  refine ⟨fun ⟨_, _⟩ ↦ ⟨⟨inferInstance, inferInstance⟩, inferInstance, inferInstance⟩,
    fun ⟨⟨_, _⟩, _, _⟩ ↦ ?_⟩
  obtain ⟨L, _, _, _, _, _, _, _, -⟩ := h.exists_exactSquare R₂
  let e := LinearEquiv.ofBijective _
    (h.bijective_canUnit_of_finite_projective_baseChange R₂ M L)
  have := h.finite_sections (PatchingData.can R R' R₂ L M)
  have := h.projective_sections (PatchingData.can R R' R₂ L M)
  exact ⟨Module.Finite.equiv e.symm, Module.Projective.of_equiv e.symm⟩

end GlueingPair

section Flat

universe u v

variable {R : Type u} {R' : Type v} [CommRing R] [CommRing R'] [Algebra R R'] {f : R}

/-- For a glueing pair, an `R`-module killed by a power of `f` is its own base change to
`R'`. -/
private theorem GlueingPair.mk_bijective_of_pow_smul_eq_zero (h : GlueingPair R' f)
    {N : Type*} [AddCommGroup N] [Module R N] {n : ℕ} (hN : ∀ x : N, f ^ n • x = 0) :
    Function.Bijective (TensorProduct.mk R R' N 1) :=
  tensorProduct_mk_bijective_of_isTorsionBySet (h.quotientMap_bijective n)
    ((Module.isTorsionBySet_span_singleton_iff _).mpr hN)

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
  obtain ⟨L, _, _, _, _, _, _, _, hsq⟩ := h.exists_exactSquare (Localization.Away f)
  have : Module.Flat R (Localization.Away f) :=
    IsLocalization.flat (Localization.Away f) (Submonoid.powers f)
  let φ (X : Type _) [AddCommGroup X] [Module R X] : R' ⊗[R] X →ₗ[R] L ⊗[R] X :=
    (IsScalarTower.toAlgHom R R' L).toLinearMap.rTensor X
  obtain ⟨c, hc⟩ : ∃ c : L, algebraMap R L f * c = 1 := by
    have := IsLocalization.Away.algebraMap_isUnit (S := L) (algebraMap R R' f)
    rw [← IsScalarTower.algebraMap_apply] at this
    exact this.exists_right_inv
  obtain ⟨⟨a, b⟩, hab⟩ := hsq.surjective_patchingDifference K (c • φ K t)
  -- the images of `a` and `b` in `F` agree over the overlap
  have hF : patchingDifference R R' (Localization.Away f) L F
      (i.baseChange R' a, i.baseChange (Localization.Away f) b) = 0 := by
    have key := congr(i.baseChange L $hab)
    have hφ : i.baseChange L (φ K t) = 0 := by
      rw [← LinearMap.rTensor_baseChange, ht, map_zero]
    rw [map_smul, hφ, smul_zero, patchingDifference_apply, map_sub] at key
    rw [patchingDifference_apply]
    dsimp only
    simp only [LinearMap.rTensor_baseChange]
    exact key
  obtain ⟨k, ha, hb⟩ := hsq.exists_eq_one_tmul_of_patchingDifference_eq_zero
    ((isGlueable_iff_injective_patchingDiagonal _).mp hM) hi hex hF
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
    have hinj : Function.Injective ((i.baseChange R').lTensor P) :=
      LinearMap.lTensor_injective_of_subsingleton_tensor_ker hexπ
        (LinearMap.baseChange_surjective R' hπ) P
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

omit [Module.Flat R' (R' ⊗[R] M)] in
/-- The kernel `T` of the diagonal `M → (R' ⊗[R] M) × M_f` vanishes on both pieces: the base changes
of `M → M ⧸ T` to `R'` and to `R₂` are bijective. -/
private theorem bijective_baseChange_mkQ_ker_patchingDiagonal :
    Function.Bijective ((LinearMap.ker (patchingDiagonal R R' R₂ M)).mkQ.baseChange R') ∧
      Function.Bijective ((LinearMap.ker (patchingDiagonal R R' R₂ M)).mkQ.baseChange R₂) := by
  have hT (t : M) (ht : t ∈ LinearMap.ker (patchingDiagonal R R' R₂ M)) :
      (1 : R') ⊗ₜ[R] t = 0 ∧ (1 : R₂) ⊗ₜ[R] t = 0 := by
    rwa [LinearMap.mem_ker, patchingDiagonal_apply, Prod.mk_eq_zero] at ht
  exact ⟨Submodule.baseChange_mkQ_bijective fun t ht ↦ (hT t ht).1,
    Submodule.baseChange_mkQ_bijective fun t ht ↦ (hT t ht).2⟩

omit [Module.Flat R' (R' ⊗[R] M)] in
/-- The quotient of `M` by the kernel of the diagonal `M → (R' ⊗[R] M) × M_f` is glueable. -/
private theorem isGlueable_quotient_ker_patchingDiagonal :
    IsGlueable R' f (M ⧸ LinearMap.ker (patchingDiagonal R R' R₂ M)) := by
  let T : Submodule R M := LinearMap.ker (patchingDiagonal R R' R₂ M)
  obtain ⟨hb, hb₂⟩ := bijective_baseChange_mkQ_ker_patchingDiagonal (R := R) (R' := R') (M := M) R₂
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
  obtain ⟨hbT, hbT₂⟩ :=
    bijective_baseChange_mkQ_ker_patchingDiagonal (R := R) (R' := R') (M := M) R₂
  have : Module.Flat R' (R' ⊗[R] (M ⧸ T)) :=
    Module.Flat.of_linearEquiv (LinearEquiv.ofBijective _ hbT).symm
  have : Module.Flat R₂ (R₂ ⊗[R] (M ⧸ T)) :=
    Module.Flat.of_linearEquiv (LinearEquiv.ofBijective _ hbT₂).symm
  have : Module.Flat R (M ⧸ T) :=
    h.flat_of_isGlueable R₂ (isGlueable_quotient_ker_patchingDiagonal R₂)
  exact Module.Flat.of_linearEquiv (LinearEquiv.ofBijective T.mkQ
    (LinearMap.bijective_of_baseChange_and_localized_of_quotientMap_bijective (R₂ := R₂) T.mkQ
      h.quotientMap_bijective hbT hbT₂))

end Flat

end TauCeti
