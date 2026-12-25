/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Monoidal.Tor
public import TauCeti.Algebra.Homology.Ext.Projective.Resolution
public import TauCeti.CategoryTheory.Abelian.LeftDerived
public import TauCeti.CategoryTheory.Abelian.Projective.Resolution
public import TauCeti.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.RingTheory.KoszulComplex.Basic

/-!
# Koszul resolutions, and the `Tor` and `Ext` modules they compute

Let `φ : M → R` be a linear functional on a projective module over a commutative ring, and let
`ε : R → X` be a surjective linear map with kernel `φ(M)`. If the Koszul complex `K(φ)` is exact in
positive degrees, for instance if `φ` is given by a weakly regular sequence
(`TauCeti.koszulComplex.exactAt_of_isWeaklyRegular`), then `K(φ)` augmented by `ε` is a projective
resolution of `X`.

If `φ(M)` annihilates an `R`-module `N`, the differentials of `N ⊗ K(φ)` and of `Hom(K(φ), N)`
vanish, because the Koszul differential has its values in `φ(M) · ⋀ M`. Hence
`Torₙ(N, X) ≅ N ⊗ ⋀ⁿ M` and `Extⁿ(X, N) ≅ Hom(⋀ⁿ M, N)` for every `n`.

## Main definitions

* `TauCeti.koszulComplex.projectiveResolution`: the Koszul resolution of `X`.
* `TauCeti.koszulComplex.torIso`: `Torₙ(N, X) ≅ N ⊗ ⋀ⁿ M` when `φ(M)` annihilates `N`.
* `TauCeti.koszulComplex.extLinearEquiv`: `Hom(⋀ⁿ M, N) ≃ Extⁿ(X, N)` when `φ(M)` annihilates `N`.

## Main results

* `TauCeti.lTensor_koszulDifferential_eq_zero`, `TauCeti.comp_koszulDifferential_eq_zero`: the
  differentials of `N ⊗ K(φ)` and of `Hom(K(φ), N)` vanish when `φ(M)` annihilates `N`.

## References

* [The Stacks Project, Tag 062F](https://stacks.math.columbia.edu/tag/062F)
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian MonoidalCategory
open scoped TensorProduct

universe w u v

namespace TauCeti

section ZeroDifferential

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {φ : Module.Dual R M}

/-- If the values of `φ` annihilate `N`, every linear map from an exterior power of `M` to `N`
vanishes on the image of the Koszul differential of `φ`. -/
theorem comp_koszulDifferential_eq_zero (hN : ∀ (m : M) (x : N), φ m • x = 0) (n : ℕ)
    (f : ⋀[R]^n M →ₗ[R] N) : f ∘ₗ koszulDifferential φ n = 0 :=
  exteriorPower.linearMap_ext (AlternatingMap.ext fun v ↦ by
    simp [koszulDifferential_ιMulti, mul_smul, hN])

/-- If the values of `φ` annihilate `N`, the Koszul differential of `φ` becomes zero after
tensoring with `N`. -/
theorem lTensor_koszulDifferential_eq_zero (hN : ∀ (m : M) (x : N), φ m • x = 0) (n : ℕ) :
    (koszulDifferential φ n).lTensor N = 0 :=
  TensorProduct.ext (LinearMap.ext fun x ↦
    exteriorPower.linearMap_ext (AlternatingMap.ext fun v ↦ by
      have h (r : R) (m : M) (y : ⋀[R]^n M) : x ⊗ₜ[R] ((r * φ m) • y) = 0 := by
        rw [mul_comm, mul_smul, ← TensorProduct.smul_tmul, hN, TensorProduct.zero_tmul]
      simp [koszulDifferential_ιMulti, TensorProduct.tmul_sum, h, -TensorProduct.tmul_smul]))

/-- If a linear map `ε` on `R` has kernel `φ(M)`, the first Koszul differential of `φ` is exact at
the augmentation `⋀⁰ M ≅ R → N` given by `ε`. -/
theorem exact_koszulDifferential_zero_comp_zeroEquiv {ε : R →ₗ[R] N} (h : Function.Exact φ ε) :
    Function.Exact (koszulDifferential φ 0) (ε ∘ₗ (exteriorPower.zeroEquiv R M).toLinearMap) := by
  rw [LinearMap.exact_iff, LinearMap.ker_comp, h.linearMap_ker_eq,
    ← map_zeroEquiv_range_koszulDifferential_zero]
  exact Submodule.comap_map_eq_of_injective (exteriorPower.zeroEquiv R M).injective _

end ZeroDifferential

namespace koszulComplex

section Resolution

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
  {φ : Module.Dual R M} {X : ModuleCat.{max u v} R} (ε : R →ₗ[R] X)

variable [Module.Projective R M]

/-- **The Koszul resolution.** If the Koszul complex of a functional `φ` on a projective module `M`
is exact in positive degrees, and `ε : R → X` is surjective with kernel `φ(M)`, then the Koszul
complex, augmented by `ε`, is a projective resolution of `X`. -/
-- Exposed so that its complex unfolds to the Koszul complex.
@[expose] def projectiveResolution (hε : Function.Surjective ε)
    (hφ : Function.Exact φ ε) (hex : ∀ n, (koszulComplex φ).ExactAt (n + 1)) :
    ProjectiveResolution X :=
  @ChainComplex.toProjectiveResolution _ _ _ _ (koszulComplex φ)
    (ModuleCat.ofHom (ε ∘ₗ (exteriorPower.zeroEquiv R M).toLinearMap))
    (by
      rw [koszulComplex_d]
      exact ModuleCat.hom_ext
        (exact_koszulDifferential_zero_comp_zeroEquiv hφ).linearMap_comp_eq_zero)
    (fun n ↦ (IsProjective.iff_projective (ModuleCat.of R (⋀[R]^n M))).1
      (inferInstanceAs (Module.Projective R (⋀[R]^n M))))
    ((ModuleCat.epi_iff_surjective _).2 (hε.comp (exteriorPower.zeroEquiv R M).surjective))
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 (by
      simp only [koszulComplex_d]
      exact exact_koszulDifferential_zero_comp_zeroEquiv hφ))
    hex

variable {ε} (hε : Function.Surjective ε) (hφ : Function.Exact φ ε)
  (hex : ∀ n, (koszulComplex φ).ExactAt (n + 1))

/-- The complex of the Koszul resolution is the Koszul complex. -/
@[simp]
theorem projectiveResolution_complex :
    (projectiveResolution ε hε hφ hex).complex = koszulComplex φ :=
  (rfl)

/-- The augmentation of the Koszul resolution is `ε`, read through `⋀⁰ M ≅ R`. -/
-- Not a simp lemma: `ChainComplex.single₀_obj_zero` rewrites the type of the left-hand side.
theorem projectiveResolution_π_f_zero_hom_apply (x : ⋀[R]^0 M) :
    ((projectiveResolution ε hε hφ hex).π.f 0).hom x = ε (exteriorPower.zeroEquiv R M x) :=
  congrArg (fun f : (koszulComplex φ).X 0 ⟶ X ↦ f.hom x)
    (ChainComplex.toSingle₀Equiv_symm_apply_f_zero (C := koszulComplex φ) _ _)

end Resolution

section TorExt

variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] [Module.Projective R M]
  {φ : Module.Dual R M} {X : ModuleCat.{u} R} {ε : R →ₗ[R] X} (hε : Function.Surjective ε)
  (hφ : Function.Exact φ ε) (hex : ∀ n, (koszulComplex φ).ExactAt (n + 1)) {N : ModuleCat.{u} R}
  (hN : ∀ (m : M) (x : N), φ m • x = 0)

omit [Module.Projective R M] in
include hN in
/-- If the values of `φ` annihilate `N`, the differentials of `N ⊗ K(φ)` vanish. -/
theorem whiskerLeft_d_eq_zero (i j : ℕ) : N ◁ (koszulComplex φ).d i j = 0 := by
  by_cases h : j + 1 = i
  · subst h
    rw [koszulComplex_d]
    exact ModuleCat.hom_ext (lTensor_koszulDifferential_eq_zero hN j)
  · rw [(koszulComplex φ).shape i j h]
    exact MonoidalPreadditive.whiskerLeft_zero

/-- **`Tor` from a Koszul resolution.** If the Koszul complex of `φ : M → R` resolves `X` and the
values of `φ` annihilate `N`, then `Torₙ(N, X) ≅ N ⊗ ⋀ⁿ M` for every `n`. -/
def torIso (n : ℕ) :
    ((Tor (ModuleCat.{u} R) n).obj N).obj X ≅ ModuleCat.of R (N ⊗[R] ⋀[R]^n M) :=
  (projectiveResolution ε hε hφ hex).leftDerivedObjIsoOfMapDEqZero
    ((tensoringLeft (ModuleCat.{u} R)).obj N) n
    (whiskerLeft_d_eq_zero hN (n + 1) n) (whiskerLeft_d_eq_zero hN n _)

/-- `torIso` sends the class of a cycle of `N ⊗ K(φ)` to that cycle, viewed in `N ⊗ ⋀ⁿ M`. -/
@[reassoc]
theorem homologyπ_isoLeftDerivedObj_inv_torIso_hom (n : ℕ) :
    ((((tensoringLeft (ModuleCat.{u} R)).obj N).mapHomologicalComplex _).obj
        (projectiveResolution ε hε hφ hex).complex).homologyπ n ≫
      ((projectiveResolution ε hε hφ hex).isoLeftDerivedObj
        ((tensoringLeft (ModuleCat.{u} R)).obj N) n).inv ≫ (torIso hε hφ hex hN n).hom =
      ((((tensoringLeft (ModuleCat.{u} R)).obj N).mapHomologicalComplex _).obj
        (projectiveResolution ε hε hφ hex).complex).iCycles n := by
  rw [torIso]
  exact ProjectiveResolution.homologyπ_isoLeftDerivedObj_inv_leftDerivedObjIsoOfMapDEqZero_hom
    _ _ n _ _

omit [Module.Projective R M] in
include hN in
/-- If the values of `φ` annihilate `N`, the differentials of `Hom(K(φ), N)` vanish. -/
theorem d_comp_eq_zero (n : ℕ) (f : (koszulComplex φ).X n ⟶ N) :
    (koszulComplex φ).d (n + 1) n ≫ f = 0 := by
  rw [koszulComplex_d]
  exact ModuleCat.hom_ext (comp_koszulDifferential_eq_zero hN n f.hom)

variable [HasExt.{w} (ModuleCat.{u} R)]

/-- **`Ext` from a Koszul resolution.** If the Koszul complex of `φ : M → R` resolves `X` and the
values of `φ` annihilate `N`, then `Extⁿ(X, N) ≅ Hom(⋀ⁿ M, N)` for every `n`. -/
def extLinearEquiv :
    ∀ n : ℕ, (ModuleCat.of R (⋀[R]^n M) ⟶ N) ≃ₗ[R] Ext.{w} X N n
  | 0 => ((projectiveResolution ε hε hφ hex).homLinearEquiv
      (d_comp_eq_zero hN 0)).symm ≪≫ₗ Ext.linearEquiv₀.symm
  | n + 1 => (projectiveResolution ε hε hφ hex).extLinearEquiv n
      (d_comp_eq_zero hN (n + 1)) (d_comp_eq_zero hN n)

/-- In degree zero, `extLinearEquiv` sends the composite of the augmentation `⋀⁰ M → X` with
`f : X → N` to the class of `f`. -/
@[simp]
theorem extLinearEquiv_zero_π_comp (f : X ⟶ N) :
    extLinearEquiv hε hφ hex hN 0 ((projectiveResolution ε hε hφ hex).π.f 0 ≫ f) =
      Ext.mk₀ f := by
  rw [extLinearEquiv]
  -- The complex of `projectiveResolution` is `koszulComplex φ` only after unfolding, so the lemmas
  -- on projective resolutions are applied as terms and not by `rw`.
  let e := (projectiveResolution ε hε hφ hex).homLinearEquiv (k := R) (d_comp_eq_zero hN 0)
  have h : e.symm ((projectiveResolution ε hε hφ hex).π.f 0 ≫ f) = f :=
    e.symm_apply_eq.mpr (ProjectiveResolution.homLinearEquiv_apply _ _ f).symm
  exact (congrArg Ext.linearEquiv₀.symm h).trans (Ext.linearEquiv₀_symm_apply f)

/-- In positive degrees, `extLinearEquiv` sends a map `⋀ⁿ⁺¹ M → N` to the class it represents as a
cocycle of the Koszul resolution. -/
@[simp]
theorem extLinearEquiv_succ_apply (n : ℕ) (f : ModuleCat.of R (⋀[R]^(n + 1) M) ⟶ N) :
    extLinearEquiv hε hφ hex hN (n + 1) f =
      (projectiveResolution ε hε hφ hex).extMk f (n + 2) rfl
        (d_comp_eq_zero hN (n + 1) f) := by
  rw [extLinearEquiv]
  -- As in degree zero, the complex of `projectiveResolution` is `koszulComplex φ` by unfolding.
  exact ProjectiveResolution.extLinearEquiv_apply (k := R) (projectiveResolution ε hε hφ hex) n
    (d_comp_eq_zero hN (n + 1)) (d_comp_eq_zero hN n) f

end TorExt

end koszulComplex

end TauCeti
