/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PicardGroup
public import TauCeti.Algebra.Homology.ModuleCat.CompletelyFlat.Basic
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete
import TauCeti.Algebra.Category.ModuleCat.Quotient
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import TauCeti.Algebra.Homology.ModuleCat.CompletelyFlat.Coefficients
import TauCeti.Algebra.Homology.ModuleCat.CompletelyFlat.Tor
import TauCeti.Algebra.Homology.ModuleCat.KFlat.Resolution
import TauCeti.Algebra.Module.Torsion.Ideal.Power
import TauCeti.LinearAlgebra.TensorProduct.Basic
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Coefficients
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.ProjectiveIdeal
import TauCeti.RingTheory.Ideal.Dual
import TauCeti.RingTheory.Ideal.Operations.LinearEquiv

/-!
# Completely flat complexes over a ring with bounded torsion

Let `I` be a finitely generated projective ideal of a commutative ring `A` and `r ∈ A` an element
such that `A ⧸ I` has bounded `r`-power torsion: `r ^ k` kills every element killed by a power of
`r`. For instance `(A, I)` is a bounded prism and `r = p`, or `I = 0` and `A` has bounded `r`-power
torsion. Let `M` be an object of `D(A)`, with no bound on its cohomology, which is derived
`(r, I)`-complete and `(r, I)`-completely flat. Then

* `M` is an `A`-module placed in degree zero;
* this module is classically `(r, I)`-adically complete;
* `H⁰(M) ⊗ I → H⁰(M)` is injective, so that `H⁰(M)` has no `I ^ n`-torsion if `I` is invertible;
* `r ^ (k * n)` kills the `r`-power torsion of `H⁰(M) ⧸ I ^ n H⁰(M)`.

For a bounded prism this is Lemma 3.7 (2) of Bhatt and Scholze. Derived completeness of
`M` is an explicit hypothesis here.

The proof uses the cohomology `Hⁱ(N ⊗^L M)` of `M` with coefficients in an `A`-module `N`, which
is concentrated in degree zero if `N` is killed by a power of `(r, I)`. Let `T` be the `r`-power
torsion of `A ⧸ I`, which is killed by `r ^ k`. As `r` acts injectively on `N = (A ⧸ I) ⧸ T` and
`N ⧸ r N` is killed by `(r, I)`, `r` acts surjectively on `Hⁱ(N ⊗^L M)` for `i ≠ 0`. This module is
derived `(r)`-complete, hence zero by the derived Nakayama lemma. So `Hⁱ((A ⧸ I) ⊗^L M) = 0` for
`i ≠ 0`, and by the same argument with `I` in place of `r`, `Hⁱ(M) = 0`. The source reduces to a
principal ideal `I` by localizing on `A`; here functionals on the projective module `I` replace
division by a generator.

## Main results

* `TauCeti.DerivedDeRham.IsCompletelyFlat.nonempty_iso_singleFunctor_homology`: `M` is the module
  `H⁰(M)` in degree zero.
* `TauCeti.DerivedDeRham.IsCompletelyFlat.isCompletelyFlatModule_homology`: `H⁰(M)` is a completely
  flat module.
* `TauCeti.DerivedDeRham.IsCompletelyFlatModule.isAdicComplete`,
  `TauCeti.DerivedDeRham.IsCompletelyFlatModule.lTensor_subtype_injective`,
  `TauCeti.DerivedDeRham.IsCompletelyFlatModule.pow_smul_mem_pow_smul_top`: completeness,
  injectivity of `M ⊗ I → M` and the torsion bound, for modules. They apply to `H⁰(M)`, which is
  completely flat by the previous statement and derived complete by
  `TauCeti.derivedComplete_iff_isDerivedComplete_homology`.
* `TauCeti.DerivedDeRham.IsCompletelyFlatModule.eq_zero_of_forall_mem_pow_smul_eq_zero`: absence of
  `I ^ n`-torsion, for `I` invertible.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Lemma 3.7.
-/

public section

noncomputable section

open CategoryTheory Limits DerivedCategory
open scoped Pointwise TensorProduct

universe w w' u

namespace TauCeti.DerivedDeRham

variable {A : Type u} [CommRing A] {I : Ideal A} {r : A} {k : ℕ}

section Complex

variable {P : CochainComplex (ModuleCat.{u} A) ℤ} (hP : ∀ n, Module.Flat A (P.X n))

include hP in
/-- The cohomology of a K-flat complex of flat modules which is derived `(r, I)`-complete and
`(r, I)`-completely flat, where `I` is finitely generated projective and `r ^ k` kills the `r`-power
torsion of `A ⧸ I`. -/
private lemma homologyCoefficients_self_of_isCompletelyFlat [P.IsKFlat] [Module.Finite A I]
    [Module.Projective A I]
    [HasDerivedCategory.{w} (ModuleCat.{u} A)]
    [HasDerivedCategory.{w'} (ModuleCat.{u} (A ⧸ (Ideal.span {r} ⊔ I)))]
    (hk : ∀ m x, r ^ m * x ∈ I → r ^ k * x ∈ I)
    (hc : ∀ n, IsDerivedComplete (Ideal.span {r} ⊔ I) ((P.homologyCoefficients n).obj (.of A A)))
    (h : IsCompletelyFlat.{w, w'} (Ideal.span {r} ⊔ I) (Q.obj P)) :
    (∀ n ≠ 0, IsZero ((P.homologyCoefficients n).obj (.of A A))) ∧
      Function.Injective (I.subtype.lTensor ((P.homologyCoefficients 0).obj (.of A A))) ∧
      ∀ m, ∀ x : (P.homologyCoefficients 0).obj (.of A A),
        r ^ m • x ∈ I • (⊤ : Submodule A ((P.homologyCoefficients 0).obj (.of A A))) →
          r ^ k • x ∈ I • (⊤ : Submodule A ((P.homologyCoefficients 0).obj (.of A A))) := by
  have hI : I.FG := Module.Finite.iff_fg.1 inferInstance
  let S := I.quotientShortComplex
  have hS : S.ShortExact := I.shortExact_quotientShortComplex
  have hcI (n : ℤ) := P.isDerivedComplete_homologyCoefficients_of_projective (.of A I) (hc n)
  have hcQ (n : ℤ) := P.isDerivedComplete_homologyCoefficients_X₃ hP hS (i := n) rfl (hcI n) (hc n)
    (hcI _) (hc _)
  have hk' (m : ℕ) (x : A ⧸ I) (hx : r ^ m • x = 0) : r ^ k • x = 0 := by
    obtain ⟨x, rfl⟩ := I.mkQ_surjective x
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx ⊢
    exact hk m x hx
  have hkill : Module.IsTorsionBySet A (A ⧸ I) I :=
    (Module.isTorsionBySet_quotient_iff _ _).2 fun x _ ha ↦ I.mul_mem_right x ha
  -- Cohomology with coefficients in `A ⧸ I` is concentrated in degree zero.
  let T := Submodule.torsionBy A (A ⧸ I) (r ^ k)
  have hT (n : ℤ) (hn : n ≠ 0) :
      IsZero ((P.homologyCoefficients n).obj (.of A (QuotSMulTop r ((A ⧸ I) ⧸ T)))) :=
    P.isZero_homologyCoefficients_of_isCompletelyFlat hP h (k := 1)
      (by rw [pow_one]; exact (hkill.quotient T).quotSMulTop r) hn
  have h₁ (n : ℤ) (hn : n ≠ 0) : IsZero ((P.homologyCoefficients n).obj (.of A (A ⧸ I))) :=
    P.isZero_homologyCoefficients_of_torsionBy_pow hP (j := n + 1) rfl (hk' (k + 1))
      ((hcQ n).of_le le_sup_left) ((hcQ _).of_le le_sup_left)
      (P.isZero_homologyCoefficients_of_isCompletelyFlat hP h (hkill.torsionBy_pow r k) hn)
      (hT n hn)
  have hzero (n : ℤ) (hn : n ≠ 0) : IsZero ((P.homologyCoefficients n).obj (.of A A)) := by
    have := ModuleCat.subsingleton_of_isZero (h₁ n hn)
    have := (hc n).of_le le_sup_right |>.subsingleton_of_smul_top_eq_top hI <|
      top_unique fun x _ ↦ by
        obtain ⟨y, rfl⟩ := (P.exact_homologyCoefficients hP hS n x).1 (Subsingleton.elim _ _)
        exact P.range_homologyCoefficients_map_subtype I _ ▸ LinearMap.mem_range_self _ y
    exact ModuleCat.isZero_of_subsingleton _
  refine ⟨hzero, (P.homologyCoefficients_map_subtype_injective_iff I 0).1
    (P.homologyCoefficients_map_f_injective hP hS (i := -1) (by simp) (h₁ (-1) (by simp))),
    fun m x hx ↦ ?_⟩
  · -- Multiples of `I` die with coefficients in `A ⧸ I`, and conversely.
    have h0 (y : (P.homologyCoefficients 0).obj (.of A A))
        (hy : y ∈ I • (⊤ : Submodule A ((P.homologyCoefficients 0).obj (.of A A)))) :
        (P.homologyCoefficients 0).map S.g y = 0 := by
      induction hy using Submodule.smul_induction_on' with
      | smul a ha y _ =>
        rw [map_smul]
        exact HomologicalComplex.smul_homologyCoefficients_eq_zero (fun x ↦ @hkill x ⟨a, ha⟩) _
      | add y _ z _ hy hz => rw [map_add, hy, hz, add_zero]
    obtain ⟨y, hy⟩ := (P.exact_homologyCoefficients hP hS 0 (r ^ k • x)).1 <| by
      rw [map_smul]
      exact P.pow_smul_homologyCoefficients_eq_zero hP (N := .of A (A ⧸ I)) (i := -1) (by simp)
        (hk' (k + 1)) (hT (-1) (by simp)) (m := m) (by rw [← map_smul]; exact h0 _ hx)
    rw [← hy]
    exact P.range_homologyCoefficients_map_subtype I _ ▸ LinearMap.mem_range_self _ y

end Complex

/-- The conclusions on torsion are invariant under linear isomorphisms. -/
private lemma torsion_of_linearEquiv {N N' : Type*} [AddCommGroup N] [Module A N] [AddCommGroup N']
    [Module A N'] (f : N ≃ₗ[A] N')
    (h : Function.Injective (I.subtype.lTensor N) ∧ ∀ m, ∀ x : N,
      r ^ m • x ∈ I • (⊤ : Submodule A N) → r ^ k • x ∈ I • (⊤ : Submodule A N)) :
    Function.Injective (I.subtype.lTensor N') ∧ ∀ m, ∀ x : N',
      r ^ m • x ∈ I • (⊤ : Submodule A N') → r ^ k • x ∈ I • (⊤ : Submodule A N') :=
  ⟨by simpa only [LinearMap.lTensor_inj_iff_rTensor_inj, LinearMap.injective_rTensor_congr _ f]
      using h.1,
    fun m ↦ f.forall_smul_mem_smul_top_imp_iff.1 (h.2 m)⟩

/-! ### Objects of the derived category -/

variable [Module.Finite A I] [Module.Projective A I]

section Derived

variable [HasDerivedCategory.{w} (ModuleCat.{u} A)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} (A ⧸ (Ideal.span {r} ⊔ I)))]
  {M : DerivedCategory (ModuleCat.{u} A)}

private lemma homology_of_isCompletelyFlat
    (h : IsCompletelyFlat.{w, w'} (Ideal.span {r} ⊔ I) M)
    (hM : derivedComplete (Ideal.span {r} ⊔ I) M) (hk : ∀ m x, r ^ m * x ∈ I → r ^ k * x ∈ I) :
    (∀ n ≠ 0, IsZero ((homologyFunctor (ModuleCat.{u} A) n).obj M)) ∧
      Function.Injective (I.subtype.lTensor ((homologyFunctor (ModuleCat.{u} A) 0).obj M)) ∧
      ∀ m, ∀ x : (homologyFunctor (ModuleCat.{u} A) 0).obj M,
        r ^ m • x ∈ I • (⊤ : Submodule A ((homologyFunctor (ModuleCat.{u} A) 0).obj M)) →
          r ^ k • x ∈ I • (⊤ : Submodule A ((homologyFunctor (ModuleCat.{u} A) 0).obj M)) := by
  obtain ⟨P, π, _, _, hP⟩ := CochainComplex.exists_quasiIso_isKFlat_moduleCat (Q.objPreimage M)
  let e : Q.obj P ≅ M := asIso (Q.map π) ≪≫ Q.objObjPreimageIso M
  -- the monoidal unit of `ModuleCat A` is `A` by definition
  let e' (n : ℤ) : (P.homologyCoefficients n).obj (.of A A) ≅
      (homologyFunctor (ModuleCat.{u} A) n).obj M :=
    P.homologyCoefficientsUnitIso n ≪≫ ((homologyFunctorFactors _ n).app P).symm ≪≫
      (homologyFunctor _ n).mapIso e
  obtain ⟨h₁, h₂, h₃⟩ := homologyCoefficients_self_of_isCompletelyFlat hP hk
    (fun n ↦ (derivedComplete_iff_isDerivedComplete_homology.1 hM n).of_linearEquiv
      (e' n).toLinearEquiv.symm) (h.of_iso e.symm)
  exact ⟨fun n hn ↦ (h₁ n hn).of_iso (e' n).symm,
    torsion_of_linearEquiv (e' 0).toLinearEquiv ⟨h₂, h₃⟩⟩

/-- **Completely flat complexes are discrete** (Bhatt and Scholze, Lemma 3.7 (2)). Let `I` be a
finitely generated projective ideal of `A` such that `r ^ k` kills the `r`-power torsion of `A ⧸ I`.
The cohomology of a derived `(r, I)`-complete and `(r, I)`-completely flat object of `D(A)` is
concentrated in degree zero. -/
theorem IsCompletelyFlat.isZero_homology
    (h : IsCompletelyFlat.{w, w'} (Ideal.span {r} ⊔ I) M)
    (hM : derivedComplete (Ideal.span {r} ⊔ I) M) (hk : ∀ m x, r ^ m * x ∈ I → r ^ k * x ∈ I)
    {n : ℤ} (hn : n ≠ 0) : IsZero ((homologyFunctor (ModuleCat.{u} A) n).obj M) :=
  (homology_of_isCompletelyFlat h hM hk).1 n hn

/-- **Completely flat complexes are modules** (Bhatt and Scholze, Lemma 3.7 (2)). Let `I` be a
finitely generated projective ideal of `A` such that `r ^ k` kills the `r`-power torsion of `A ⧸ I`.
A derived `(r, I)`-complete and `(r, I)`-completely flat object `M` of `D(A)` is the module `H⁰(M)`
placed in degree zero. -/
theorem IsCompletelyFlat.nonempty_iso_singleFunctor_homology
    (h : IsCompletelyFlat.{w, w'} (Ideal.span {r} ⊔ I) M)
    (hM : derivedComplete (Ideal.span {r} ⊔ I) M) (hk : ∀ m x, r ^ m * x ∈ I → r ^ k * x ∈ I) :
    Nonempty (M ≅ (singleFunctor _ 0).obj ((homologyFunctor (ModuleCat.{u} A) 0).obj M)) := by
  have : M.IsLE 0 := (isLE_iff _ _).2 fun i hi ↦ h.isZero_homology hM hk (by lia)
  have : M.IsGE 0 := (isGE_iff _ _).2 fun i hi ↦ h.isZero_homology hM hk (by lia)
  exact ⟨isoSingleFunctorHomology M 0⟩

/-- Let `I` be a finitely generated projective ideal of `A` such that `r ^ k` kills the `r`-power
torsion of `A ⧸ I`. The cohomology `H⁰(M)` of a derived `(r, I)`-complete and `(r, I)`-completely
flat object `M` of `D(A)` is a `(r, I)`-completely flat module. -/
theorem IsCompletelyFlat.isCompletelyFlatModule_homology
    (h : IsCompletelyFlat.{w, w'} (Ideal.span {r} ⊔ I) M)
    (hM : derivedComplete (Ideal.span {r} ⊔ I) M) (hk : ∀ m x, r ^ m * x ∈ I → r ^ k * x ∈ I) :
    IsCompletelyFlatModule A (Ideal.span {r} ⊔ I) ((homologyFunctor (ModuleCat.{u} A) 0).obj M) :=
  have ⟨e⟩ := h.nonempty_iso_singleFunctor_homology hM hk
  (ModuleCat.isCompletelyFlat_single_iff _).1 (h.of_iso e)

end Derived

/-! ### Modules -/

namespace IsCompletelyFlatModule

variable {M : ModuleCat.{u} A}

private lemma torsion_of_isDerivedComplete (h : IsCompletelyFlatModule A (Ideal.span {r} ⊔ I) M)
    (hM : IsDerivedComplete (Ideal.span {r} ⊔ I) M) (hk : ∀ m x, r ^ m * x ∈ I → r ^ k * x ∈ I) :
    Function.Injective (I.subtype.lTensor M) ∧ ∀ m, ∀ x : M,
      r ^ m • x ∈ I • (⊤ : Submodule A M) → r ^ k • x ∈ I • (⊤ : Submodule A M) := by
  let := HasDerivedCategory.standard (ModuleCat.{u} A)
  let := HasDerivedCategory.standard (ModuleCat.{u} (A ⧸ (Ideal.span {r} ⊔ I)))
  exact torsion_of_linearEquiv
    ((singleFunctorCompHomologyFunctorIso (ModuleCat.{u} A) 0).app M).toLinearEquiv
    (homology_of_isCompletelyFlat ((ModuleCat.isCompletelyFlat_single_iff M).2 h)
      (derivedComplete_singleFunctor_iff.2 hM) hk).2

/-- For a derived `(r, I)`-complete and `(r, I)`-completely flat module `M`, the map `M ⊗ I → M` is
injective. Here `I` is finitely generated projective and `r ^ k` kills the `r`-power torsion of
`A ⧸ I`. -/
theorem lTensor_subtype_injective (h : IsCompletelyFlatModule A (Ideal.span {r} ⊔ I) M)
    (hM : IsDerivedComplete (Ideal.span {r} ⊔ I) M)
    (hk : ∀ m x, r ^ m * x ∈ I → r ^ k * x ∈ I) : Function.Injective (I.subtype.lTensor M) :=
  (torsion_of_isDerivedComplete h hM hk).1

omit [Module.Finite A I] [Module.Projective A I] in
/-- A derived `(r, I)`-complete and `(r, I)`-completely flat module has no `I ^ n`-torsion
(Bhatt and Scholze, Lemma 3.7 (2)). Here `I` is invertible and `r ^ k` kills the `r`-power torsion
of `A ⧸ I`. -/
theorem eq_zero_of_forall_mem_pow_smul_eq_zero [Module.Invertible A I]
    (h : IsCompletelyFlatModule A (Ideal.span {r} ⊔ I) M)
    (hM : IsDerivedComplete (Ideal.span {r} ⊔ I) M) (hk : ∀ m x, r ^ m * x ∈ I → r ^ k * x ∈ I)
    {n : ℕ} {x : M} (hx : ∀ a ∈ I ^ n, a • x = 0) : x = 0 := by
  induction n generalizing x with
  | zero => simpa using hx 1 (by simp)
  | succ n ih =>
    refine ih fun a ha ↦ Ideal.lTensor_subtype_injective_iff_forall_smul_eq_zero.1
      (h.lTensor_subtype_injective hM hk) _ fun b hb ↦ ?_
    rw [smul_smul]
    exact hx _ (pow_succ' I n ▸ Ideal.mul_mem_mul hb ha)

/-- For a derived `(r, I)`-complete and `(r, I)`-completely flat module `M`, `r ^ (k * n)` kills the
`r`-power torsion of `M ⧸ I ^ n M` (Bhatt and Scholze, Lemma 3.7 (2)). Here `I` is finitely
generated projective and `r ^ k` kills the `r`-power torsion of `A ⧸ I`. -/
theorem pow_smul_mem_pow_smul_top (h : IsCompletelyFlatModule A (Ideal.span {r} ⊔ I) M)
    (hM : IsDerivedComplete (Ideal.span {r} ⊔ I) M) (hk : ∀ m x, r ^ m * x ∈ I → r ^ k * x ∈ I)
    {m n : ℕ} {x : M} (hx : r ^ m • x ∈ I ^ n • (⊤ : Submodule A M)) :
    r ^ (k * n) • x ∈ I ^ n • (⊤ : Submodule A M) := by
  rw [pow_mul]
  exact Ideal.pow_smul_mem_pow_smul_top_of_forall_smul_mem (h.lTensor_subtype_injective hM hk)
    ((torsion_of_isDerivedComplete h hM hk).2 m) n hx

/-- **Completely flat modules are classically complete** (Bhatt and Scholze, Lemma 3.7 (2)). A
derived `(r, I)`-complete and `(r, I)`-completely flat module is classically `(r, I)`-adically
complete. Here `I` is finitely generated projective and `r ^ k` kills the `r`-power torsion of
`A ⧸ I`. -/
theorem isAdicComplete (h : IsCompletelyFlatModule A (Ideal.span {r} ⊔ I) M)
    (hM : IsDerivedComplete (Ideal.span {r} ⊔ I) M)
    (hk : ∀ m x, r ^ m * x ∈ I → r ^ k * x ∈ I) : IsAdicComplete (Ideal.span {r} ⊔ I) M :=
  hM.isAdicComplete_span_singleton_sup_of_lTensor_subtype_injective
    (Module.Finite.iff_fg.1 inferInstance) (h.lTensor_subtype_injective hM hk)
    (torsion_of_isDerivedComplete h hM hk).2

end IsCompletelyFlatModule

end TauCeti.DerivedDeRham
