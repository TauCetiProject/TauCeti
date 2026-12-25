/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PicardGroup
public import TauCeti.Algebra.Homology.ModuleCat.CompletelyFlat.Basic
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete
import Mathlib.Algebra.GroupWithZero.Action.Regular
import Mathlib.RingTheory.Regular.Category
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import TauCeti.Algebra.Homology.ModuleCat.CompletelyFlat.Coefficients
import TauCeti.Algebra.Homology.ModuleCat.CompletelyFlat.Tor
import TauCeti.Algebra.Homology.ModuleCat.KFlat.Resolution
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.ProjectiveIdeal
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Quotient
import TauCeti.LinearAlgebra.Dual.FiniteProjective
import TauCeti.RingTheory.Ideal.Dual

/-!
# Completely flat complexes over a ring with bounded torsion

Let `I` be an invertible ideal of a commutative ring `A` and `r ∈ A` an element such that `A ⧸ I`
has bounded `r`-power torsion: `r ^ k` kills every element killed by a power of `r`. For instance
`(A, I)` is a bounded prism and `r = p`. Let `M` be an object of `D(A)`, with no bound on its
cohomology, which is derived `(r, I)`-complete and `(r, I)`-completely flat. Then

* `M` is an `A`-module placed in degree zero;
* this module is classically `(r, I)`-adically complete;
* it has no `I ^ n`-torsion;
* `r ^ (k * n)` kills the `r`-power torsion of `M ⧸ I ^ n M`.

This is Lemma 3.7 (2) of Bhatt and Scholze. Derived completeness of `M` is an explicit hypothesis
here.

The proof uses the cohomology `Hⁱ(N ⊗^L M)` of `M` with coefficients in an `A`-module `N`, which
is concentrated in degree zero if `N` is killed by a power of `(r, I)`. Let `T` be the `r`-power
torsion of `A ⧸ I`, which is killed by `r ^ k`. As `r` acts injectively on `N = (A ⧸ I) ⧸ T` and
`N ⧸ r N` is killed by `(r, I)`, `r` acts bijectively on `Hⁱ(N ⊗^L M)` for `i ≠ 0`, which is
derived `(r)`-complete, hence zero. So `Hⁱ((A ⧸ I) ⊗^L M) = 0` for `i ≠ 0`, and by the same argument
with `I` in place of `r`, `Hⁱ(M) = 0`. The source reduces to a principal ideal `I` by localizing on
`A`; here functionals on the invertible module `I` replace division by a generator.

## Main results

* `TauCeti.DerivedDeRham.IsCompletelyFlat.nonempty_iso_singleFunctor_homology`: `M` is the module
  `H⁰(M)` in degree zero.
* `TauCeti.DerivedDeRham.IsCompletelyFlatModule.isAdicComplete`,
  `TauCeti.DerivedDeRham.IsCompletelyFlatModule.eq_zero_of_forall_mem_pow_smul_eq_zero`,
  `TauCeti.DerivedDeRham.IsCompletelyFlatModule.pow_smul_mem_pow_smul_top`: completeness, absence
  of torsion and the torsion bound, for modules. The first statement gives them for `H⁰(M)`.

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

section Torsion

variable {N : Type*} [AddCommGroup N] [Module A N] (hN : ∀ x : N, ∀ a ∈ I, a • x = 0)
include hN

/-- In a module killed by `I`, the elements killed by `r ^ k` are killed by `(r, I) ^ (k + 1)`. -/
private lemma isTorsionBySet_torsionBy :
    Module.IsTorsionBySet A (Submodule.torsionBy A N (r ^ k))
      ((Ideal.span {r} ⊔ I) ^ (k + 1) : Ideal A) := by
  rintro ⟨x, hx⟩ ⟨a, ha⟩
  have ha' := Ideal.sup_pow_add_le_pow_sup_pow ha
  rw [Ideal.span_singleton_pow, pow_one] at ha'
  obtain ⟨_, hb, c, hc, rfl⟩ := Submodule.mem_sup.1 ha'
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hb
  have hx' : r ^ k • x = 0 := (Submodule.mem_torsionBy_iff _ _).1 hx
  exact Subtype.ext (by simp [add_smul, mul_smul, hx', hN x c hc])

/-- If `N` is killed by `I`, then `N ⧸ r N` is killed by `(r, I)`. -/
private lemma isTorsionBySet_quotSMulTop :
    Module.IsTorsionBySet A (QuotSMulTop r N) ((Ideal.span {r} ⊔ I) ^ 1 : Ideal A) := by
  rintro y ⟨a, ha⟩
  rw [pow_one] at ha
  obtain ⟨_, hb, c, hc, rfl⟩ := Submodule.mem_sup.1 ha
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hb
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
  -- The elements of the ideal act through the underlying elements of `A`.
  change (b * r + c) • _ = _
  rw [← map_smul, add_smul, hN y c hc, add_zero, mul_comm, mul_smul]
  exact (Submodule.Quotient.mk_eq_zero _).2
    (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top)

end Torsion

section Complex

variable {P : CochainComplex (ModuleCat.{u} A) ℤ} (hP : ∀ n, Module.Flat A (P.X n))

/-- A scalar acts on cohomology with coefficients in `N` through its action on `N`. -/
private lemma homologyCoefficients_map_smul_id (N : ModuleCat.{u} A) (f : A) {n : ℤ}
    (y : (P.homologyCoefficients n).obj N) :
    (P.homologyCoefficients n).map (f • 𝟙 N) y = f • y := by
  rw [Functor.map_smul, CategoryTheory.Functor.map_id]
  rfl

/-- If `f` acts as zero on `N`, it acts as zero on cohomology with coefficients in `N`. -/
private lemma smul_homologyCoefficients_eq_zero {N : ModuleCat.{u} A} {f : A}
    (hf : ∀ x : N, f • x = 0) {n : ℤ} (y : (P.homologyCoefficients n).obj N) : f • y = 0 := by
  have h : f • 𝟙 N = 0 := by ext x; exact hf x
  rw [← homologyCoefficients_map_smul_id, h, Functor.map_zero]
  rfl

include hP in
/-- If cohomology with coefficients in the first two terms of a short exact sequence is derived
`J`-complete, so is cohomology with coefficients in the last term. -/
private lemma isDerivedComplete_homologyCoefficients_X₃ {J : Ideal A}
    {S : ShortComplex (ModuleCat.{u} A)} (hS : S.ShortExact)
    (h₁ : ∀ n, IsDerivedComplete J ((P.homologyCoefficients n).obj S.X₁))
    (h₂ : ∀ n, IsDerivedComplete J ((P.homologyCoefficients n).obj S.X₂)) (n : ℤ) :
    IsDerivedComplete J ((P.homologyCoefficients n).obj S.X₃) := by
  obtain ⟨δ, h, h'⟩ := P.exists_exact_exact_homologyCoefficients hP hS (n := n) rfl
  exact .of_exact_of_exact_of_exact (P.exact_homologyCoefficients hP hS n) h h' (h₁ n) (h₂ n)
    (h₁ _) (h₂ _)

include hP in
/-- Let `r` act injectively on `N`. Suppose that cohomology with coefficients in `N` is derived
`(r)`-complete, and that cohomology with coefficients in `N ⧸ r N` is concentrated in degree zero.
Then cohomology with coefficients in `N` is concentrated in degree zero, and `r` acts injectively
on it. -/
private lemma homologyCoefficients_of_isSMulRegular {N : ModuleCat.{u} A} (hr : IsSMulRegular N r)
    (hc : ∀ n, IsDerivedComplete (Ideal.span {r}) ((P.homologyCoefficients n).obj N))
    (h : ∀ n ≠ 0, IsZero ((P.homologyCoefficients n).obj (.of A (QuotSMulTop r N)))) :
    (∀ n ≠ 0, IsZero ((P.homologyCoefficients n).obj N)) ∧
      IsSMulRegular ((P.homologyCoefficients 0).obj N) r := by
  have hS := hr.smulShortComplex_shortExact
  have hmap (n : ℤ) (y : (P.homologyCoefficients n).obj N) :
      (P.homologyCoefficients n).map (ModuleCat.smulShortComplex N r).f y = r • y :=
    homologyCoefficients_map_smul_id _ r y
  refine ⟨fun n hn ↦ ?_, fun y z hyz ↦ P.injective_homologyCoefficients_map_f hP hS
    (n := -1) (by simp) (h (-1) (by simp)) (by rw [hmap, hmap]; exact hyz)⟩
  -- `r` acts surjectively on `Hⁿ(N ⊗ P)`, which is therefore zero.
  have : Subsingleton ((P.homologyCoefficients n).obj (ModuleCat.smulShortComplex N r).X₃) :=
    ModuleCat.subsingleton_of_isZero (h n hn)
  have : Subsingleton ((P.homologyCoefficients n).obj N) :=
    Submodule.subsingleton_iff A |>.1 <| subsingleton_of_top_le_bot <|
      ((hc n).eq_bot_of_le_pointwise_smul (Ideal.mem_span_singleton_self r) fun y _ ↦ by
        obtain ⟨z, hz⟩ := (P.exact_homologyCoefficients hP hS n y).1 (Subsingleton.elim _ _)
        rw [← hz, hmap]
        exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top).le
  exact ModuleCat.isZero_of_subsingleton _

include hP in
/-- Let `N` be a module whose `r`-power torsion `T` is killed by `r ^ k`. Suppose that cohomology
with coefficients in `N` is derived `(r)`-complete, and that cohomology with coefficients in `T` and
in `(N ⧸ T) ⧸ r` is concentrated in degree zero. Then the same holds for `N`, and `r ^ k` kills
the `r`-power torsion of cohomology with coefficients in `N`. -/
private lemma homologyCoefficients_of_bounded_torsion {N : ModuleCat.{u} A}
    (hk : ∀ m, ∀ x : N, r ^ m • x = 0 → r ^ k • x = 0)
    (hc : ∀ n, IsDerivedComplete (Ideal.span {r}) ((P.homologyCoefficients n).obj N))
    (h₁ : ∀ n ≠ 0, IsZero ((P.homologyCoefficients n).obj
      (.of A (Submodule.torsionBy A N (r ^ k)))))
    (h₂ : ∀ n ≠ 0, IsZero ((P.homologyCoefficients n).obj
      (.of A (QuotSMulTop r (N ⧸ Submodule.torsionBy A N (r ^ k)))))) :
    (∀ n ≠ 0, IsZero ((P.homologyCoefficients n).obj N)) ∧
      ∀ m, ∀ y : (P.homologyCoefficients 0).obj N, r ^ m • y = 0 → r ^ k • y = 0 := by
  set T := Submodule.torsionBy A N (r ^ k)
  let S := ModuleCat.shortComplexOfCompEqZero T.subtype T.mkQ (by ext; simp)
  have hS : S.ShortExact := ModuleCat.shortComplex_shortExact _ (LinearMap.exact_subtype_mkQ T)
    T.injective_subtype T.mkQ_surjective
  -- `r` acts injectively on `N ⧸ T`.
  have hr : IsSMulRegular (N ⧸ T) r := (isSMulRegular_iff_right_eq_zero_of_smul).2 fun x hx ↦ by
    obtain ⟨x, rfl⟩ := T.mkQ_surjective x
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_torsionBy_iff, smul_smul, ← pow_succ] at hx
    exact (Submodule.Quotient.mk_eq_zero _).2 ((Submodule.mem_torsionBy_iff _ _).2 (hk _ x hx))
  have hT (n : ℤ) : IsDerivedComplete (Ideal.span {r}) ((P.homologyCoefficients n).obj S.X₁) :=
    .of_pow_smul_eq_bot (k := k) <| by
      rw [Ideal.span_singleton_pow, eq_bot_iff, Submodule.smul_le]
      intro a ha y _
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      rw [mul_smul, smul_homologyCoefficients_eq_zero (f := r ^ k)
        (fun x ↦ Submodule.smul_torsionBy _ x), smul_zero]
      exact zero_mem _
  obtain ⟨hzero, hreg⟩ := homologyCoefficients_of_isSMulRegular hP (N := S.X₃) hr
    (isDerivedComplete_homologyCoefficients_X₃ hP hS hT hc) h₂
  refine ⟨fun n hn ↦ P.isZero_homologyCoefficients_X₂ hP hS (h₁ n hn) (hzero n hn),
    fun m y hy ↦ ?_⟩
  obtain ⟨z, rfl⟩ := (P.exact_homologyCoefficients hP hS 0 y).1 <|
    (hreg.pow m).right_eq_zero_of_smul (by rw [← map_smul, hy, map_zero])
  rw [← map_smul, smul_homologyCoefficients_eq_zero (fun x ↦ Submodule.smul_torsionBy _ x),
    map_zero]

/-- The map `A → I` with value `a`, and a functional on `I`, as morphisms of `A`-modules. -/
private abbrev ofElem (a : I) : ModuleCat.of A A ⟶ .of A I :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton A I a)

/-- Suppose that cohomology with coefficients in `A` is derived `J`-complete and that `I` is
finitely generated and projective. Then cohomology with coefficients in `I` is derived
`J`-complete. -/
private lemma isDerivedComplete_homologyCoefficients_ideal {J : Ideal A} [Module.Finite A I]
    [Module.Projective A I] {n : ℤ}
    (h : IsDerivedComplete J ((P.homologyCoefficients n).obj (.of A A))) :
    IsDerivedComplete J ((P.homologyCoefficients n).obj (.of A I)) := by
  -- `I` is a direct summand of a finite free module.
  obtain ⟨m, b, φ, hb⟩ := exists_sum_dual_smul_eq (R := A) (M := I)
  let H := P.homologyCoefficients n
  refine (IsDerivedComplete.pi fun _ : Fin m ↦ h).of_comp_eq_smul (c := 1)
    (∑ i, (H.map (ofElem (b i))).hom ∘ₗ LinearMap.proj i)
    (LinearMap.pi fun i ↦ (H.map (ModuleCat.ofHom (φ i))).hom) (fun y ↦ ?_)
    (by simp [Ideal.radical_top])
  have hid : ∑ i, ModuleCat.ofHom (φ i) ≫ ofElem (b i) = 𝟙 (ModuleCat.of A I) := by
    ext x : 2
    simpa using hb x
  have h' := congrArg H.map hid
  simp only [Functor.map_sum, Functor.map_comp, CategoryTheory.Functor.map_id] at h'
  simpa using ConcreteCategory.congr_hom h' y

/-- For `I` finitely generated and projective, the image of cohomology with coefficients in `I` in
cohomology with coefficients in `A` lies in `I Hⁿ(A ⊗ P)`. -/
private lemma map_subtype_mem_smul_top [Module.Finite A I] [Module.Projective A I] {n : ℤ}
    (y : (P.homologyCoefficients n).obj (.of A I)) :
    (P.homologyCoefficients n).map (ModuleCat.ofHom I.subtype) y ∈
      I • (⊤ : Submodule A ((P.homologyCoefficients n).obj (.of A A))) := by
  obtain ⟨m, b, φ, hb⟩ := exists_sum_dual_smul_eq (R := A) (M := I)
  have hι : ModuleCat.ofHom I.subtype = ∑ i, (b i : A) • ModuleCat.ofHom (φ i) := by
    ext x : 2
    simpa [mul_comm] using congrArg Subtype.val (hb x).symm
  rw [hι, Functor.map_sum]
  simp only [Functor.map_smul, ModuleCat.hom_sum, ModuleCat.hom_smul, LinearMap.sum_apply,
    LinearMap.smul_apply]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem_smul (b i).property Submodule.mem_top

/-- For `I` invertible, a class with coefficients in `A` killed by `I` vanishes if cohomology with
coefficients in `I` embeds in cohomology with coefficients in `A`. -/
private lemma eq_zero_of_forall_smul_homologyCoefficients_eq_zero [Module.Invertible A I] {n : ℤ}
    (h : Function.Injective ((P.homologyCoefficients n).map (ModuleCat.ofHom I.subtype)))
    {x : (P.homologyCoefficients n).obj (.of A A)} (hx : ∀ a ∈ I, a • x = 0) : x = 0 := by
  let H := P.homologyCoefficients n
  -- The class of `a ⊗ x` with coefficients in `I` vanishes, as its image is `a • x`.
  have h0 (a : I) : H.map (ofElem a) x = 0 := h <| by
    have h1 : ofElem a ≫ ModuleCat.ofHom I.subtype = (a : A) • 𝟙 (ModuleCat.of A A) := by
      ext; simp
    have h2 := congrArg H.map h1
    rw [Functor.map_comp] at h2
    rw [map_zero]
    exact (ConcreteCategory.congr_hom h2 x).trans
      ((homologyCoefficients_map_smul_id _ _ x).trans (hx a a.property))
  -- The values `φ a` generate the unit ideal.
  have h3 (t : Module.Dual A I ⊗[A] I) : contractLeft A I t • x = 0 := by
    induction t with
    | add s t hs ht => rw [map_add, add_smul, hs, ht, add_zero]
    | tmul φ a =>
      have h1 : ofElem a ≫ ModuleCat.ofHom φ = φ a • 𝟙 (ModuleCat.of A A) := by
        ext; simp
      have h2 := congrArg H.map h1
      rw [Functor.map_comp] at h2
      rw [contractLeft_apply, ← homologyCoefficients_map_smul_id]
      exact (ConcreteCategory.congr_hom h2 x).symm.trans (by
        simp [h0 a])
  obtain ⟨t, ht⟩ := (Module.Invertible.bijective (R := A) (M := I)).2 1
  simpa [ht] using h3 t

include hP in
/-- The cohomology of a K-flat complex of flat modules which is derived `(r, I)`-complete and
`(r, I)`-completely flat, where `I` is invertible and `r ^ k` kills the `r`-power torsion of
`A ⧸ I`. -/
private lemma homologyCoefficients_self_of_isCompletelyFlat [P.IsKFlat] [Module.Invertible A I]
    [HasDerivedCategory.{w} (ModuleCat.{u} A)]
    [HasDerivedCategory.{w} (ModuleCat.{u} (A ⧸ (Ideal.span {r} ⊔ I)))]
    (hk : ∀ m x, r ^ m * x ∈ I → r ^ k * x ∈ I)
    (hc : ∀ n, IsDerivedComplete (Ideal.span {r} ⊔ I) ((P.homologyCoefficients n).obj (.of A A)))
    (h : IsCompletelyFlat.{w, w} (Ideal.span {r} ⊔ I) (Q.obj P)) :
    (∀ n ≠ 0, IsZero ((P.homologyCoefficients n).obj (.of A A))) ∧
      (∀ x : (P.homologyCoefficients 0).obj (.of A A), (∀ a ∈ I, a • x = 0) → x = 0) ∧
      ∀ m, ∀ x : (P.homologyCoefficients 0).obj (.of A A),
        r ^ m • x ∈ I • (⊤ : Submodule A ((P.homologyCoefficients 0).obj (.of A A))) →
          r ^ k • x ∈ I • (⊤ : Submodule A ((P.homologyCoefficients 0).obj (.of A A))) := by
  have hI : I.FG := Module.Finite.iff_fg.1 inferInstance
  let S := ModuleCat.shortComplexOfCompEqZero I.subtype I.mkQ
    (by ext; simp [Ideal.Quotient.eq_zero_iff_mem])
  have hS : S.ShortExact := ModuleCat.shortComplex_shortExact _ (LinearMap.exact_subtype_mkQ I)
    I.injective_subtype I.mkQ_surjective
  have hcQ := isDerivedComplete_homologyCoefficients_X₃ hP hS
    (fun n ↦ isDerivedComplete_homologyCoefficients_ideal (hc n)) hc
  have hk' (m : ℕ) (x : A ⧸ I) (hx : r ^ m • x = 0) : r ^ k • x = 0 := by
    obtain ⟨x, rfl⟩ := I.mkQ_surjective x
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx ⊢
    exact hk m x hx
  have hkill (x : A ⧸ I) (a : A) (ha : a ∈ I) : a • x = 0 := by
    obtain ⟨x, rfl⟩ := I.mkQ_surjective x
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact I.mul_mem_right _ ha
  -- Cohomology with coefficients in `A ⧸ I` is concentrated in degree zero.
  let T := Submodule.torsionBy A (A ⧸ I) (r ^ k)
  obtain ⟨h₁, h₂⟩ := homologyCoefficients_of_bounded_torsion hP (N := .of A (A ⧸ I)) hk'
    (fun n ↦ (hcQ n).of_le le_sup_left)
    (fun n hn ↦ P.isZero_homologyCoefficients_of_isCompletelyFlat hP h
      (isTorsionBySet_torsionBy hkill) hn)
    (fun n hn ↦ P.isZero_homologyCoefficients_of_isCompletelyFlat hP h (k := 1)
      (isTorsionBySet_quotSMulTop (T.mkQ_surjective.forall.2 fun x a ha ↦ by
        rw [← map_smul, hkill x a ha, map_zero])) hn)
  have hzero (n : ℤ) (hn : n ≠ 0) : IsZero ((P.homologyCoefficients n).obj (.of A A)) := by
    have := ModuleCat.subsingleton_of_isZero (h₁ n hn)
    have := (hc n).of_le le_sup_right |>.subsingleton_of_smul_top_eq_top hI <|
      top_unique fun x _ ↦ by
        obtain ⟨y, rfl⟩ := (P.exact_homologyCoefficients hP hS n x).1 (Subsingleton.elim _ _)
        exact map_subtype_mem_smul_top y
    exact ModuleCat.isZero_of_subsingleton _
  refine ⟨hzero, fun x hx ↦ ?_, fun m x hx ↦ ?_⟩
  · exact eq_zero_of_forall_smul_homologyCoefficients_eq_zero
      (P.injective_homologyCoefficients_map_f hP hS (n := -1) (by simp) (h₁ (-1) (by simp))) hx
  · -- Multiples of `I` die with coefficients in `A ⧸ I`, and conversely.
    have h0 (y : (P.homologyCoefficients 0).obj (.of A A))
        (hy : y ∈ I • (⊤ : Submodule A ((P.homologyCoefficients 0).obj (.of A A)))) :
        (P.homologyCoefficients 0).map S.g y = 0 := by
      induction hy using Submodule.smul_induction_on' with
      | smul a ha y _ =>
        rw [map_smul]
        exact smul_homologyCoefficients_eq_zero (fun x ↦ hkill x a ha) _
      | add y _ z _ hy hz => rw [map_add, hy, hz, add_zero]
    obtain ⟨y, hy⟩ := (P.exact_homologyCoefficients hP hS 0 (r ^ k • x)).1 <| by
      rw [map_smul]
      exact h₂ m _ (by rw [← map_smul]; exact h0 _ hx)
    rw [← hy]
    exact map_subtype_mem_smul_top y

end Complex

/-- The conclusions on torsion are invariant under linear isomorphisms. -/
private lemma torsion_of_linearEquiv {N N' : Type*} [AddCommGroup N] [Module A N] [AddCommGroup N']
    [Module A N'] (f : N ≃ₗ[A] N')
    (h : (∀ x : N, (∀ a ∈ I, a • x = 0) → x = 0) ∧ ∀ m, ∀ x : N,
      r ^ m • x ∈ I • (⊤ : Submodule A N) → r ^ k • x ∈ I • (⊤ : Submodule A N)) :
    (∀ x : N', (∀ a ∈ I, a • x = 0) → x = 0) ∧ ∀ m, ∀ x : N',
      r ^ m • x ∈ I • (⊤ : Submodule A N') → r ^ k • x ∈ I • (⊤ : Submodule A N') := by
  have hf (x : N) : f x ∈ I • (⊤ : Submodule A N') ↔ x ∈ I • (⊤ : Submodule A N) :=
    ⟨fun h ↦ by simpa using Submodule.smul_top_le_comap_smul_top I f.symm.toLinearMap h,
      fun h ↦ Submodule.smul_top_le_comap_smul_top I f.toLinearMap h⟩
  refine ⟨f.surjective.forall.2 fun x hx ↦ ?_, fun m ↦ f.surjective.forall.2 fun x hx ↦ ?_⟩
  · rw [h.1 x fun a ha ↦ f.injective (by rw [map_smul, hx a ha, map_zero]), map_zero]
  · rw [← map_smul, hf] at hx ⊢
    exact h.2 m x hx

/-! ### Objects of the derived category -/

variable [Module.Invertible A I]

section Derived

variable [HasDerivedCategory.{w} (ModuleCat.{u} A)]
  [HasDerivedCategory.{w} (ModuleCat.{u} (A ⧸ (Ideal.span {r} ⊔ I)))]
  {M : DerivedCategory (ModuleCat.{u} A)}

private lemma homology_of_isCompletelyFlat
    (h : IsCompletelyFlat.{w, w} (Ideal.span {r} ⊔ I) M)
    (hM : derivedComplete (Ideal.span {r} ⊔ I) M) (hk : ∀ m x, r ^ m * x ∈ I → r ^ k * x ∈ I) :
    (∀ n ≠ 0, IsZero ((homologyFunctor (ModuleCat.{u} A) n).obj M)) ∧
      (∀ x : (homologyFunctor (ModuleCat.{u} A) 0).obj M, (∀ a ∈ I, a • x = 0) → x = 0) ∧
      ∀ m, ∀ x : (homologyFunctor (ModuleCat.{u} A) 0).obj M,
        r ^ m • x ∈ I • (⊤ : Submodule A ((homologyFunctor (ModuleCat.{u} A) 0).obj M)) →
          r ^ k • x ∈ I • (⊤ : Submodule A ((homologyFunctor (ModuleCat.{u} A) 0).obj M)) := by
  obtain ⟨P, π, _, _, hP⟩ := CochainComplex.exists_quasiIso_isKFlat_moduleCat (Q.objPreimage M)
  let e : Q.obj P ≅ M := asIso (Q.map π) ≪≫ Q.objObjPreimageIso M
  let e' (n : ℤ) : (P.homologyCoefficients n).obj (.of A A) ≅
      (homologyFunctor (ModuleCat.{u} A) n).obj M :=
    P.homologyCoefficientsUnitIso n ≪≫ ((homologyFunctorFactors _ n).app P).symm ≪≫
      (homologyFunctor _ n).mapIso e
  obtain ⟨h₁, h₂, h₃⟩ := homologyCoefficients_self_of_isCompletelyFlat hP hk
    (fun n ↦ (derivedComplete_iff_isDerivedComplete_homology.1 hM n).of_linearEquiv
      (e' n).toLinearEquiv.symm) (h.of_iso e.symm)
  exact ⟨fun n hn ↦ (h₁ n hn).of_iso (e' n).symm,
    torsion_of_linearEquiv (e' 0).toLinearEquiv ⟨h₂, h₃⟩⟩

/-- **Completely flat complexes are discrete** (Bhatt and Scholze, Lemma 3.7 (2)). Let `I` be an
invertible ideal of `A` such that `r ^ k` kills the `r`-power torsion of `A ⧸ I`. The cohomology of
a derived `(r, I)`-complete and `(r, I)`-completely flat object of `D(A)` is concentrated in degree
zero. -/
theorem IsCompletelyFlat.isZero_homology
    (h : IsCompletelyFlat.{w, w} (Ideal.span {r} ⊔ I) M)
    (hM : derivedComplete (Ideal.span {r} ⊔ I) M) (hk : ∀ m x, r ^ m * x ∈ I → r ^ k * x ∈ I)
    {n : ℤ} (hn : n ≠ 0) : IsZero ((homologyFunctor (ModuleCat.{u} A) n).obj M) :=
  (homology_of_isCompletelyFlat h hM hk).1 n hn

/-- **Completely flat complexes are modules** (Bhatt and Scholze, Lemma 3.7 (2)). Let `I` be an
invertible ideal of `A` such that `r ^ k` kills the `r`-power torsion of `A ⧸ I`. A derived
`(r, I)`-complete and `(r, I)`-completely flat object `M` of `D(A)` is the module `H⁰(M)` placed in
degree zero, and `H⁰(M)` is a derived `(r, I)`-complete and `(r, I)`-completely flat module. -/
theorem IsCompletelyFlat.nonempty_iso_singleFunctor_homology
    (h : IsCompletelyFlat.{w, w} (Ideal.span {r} ⊔ I) M)
    (hM : derivedComplete (Ideal.span {r} ⊔ I) M) (hk : ∀ m x, r ^ m * x ∈ I → r ^ k * x ∈ I) :
    Nonempty (M ≅ (singleFunctor _ 0).obj ((homologyFunctor (ModuleCat.{u} A) 0).obj M)) ∧
      IsDerivedComplete (Ideal.span {r} ⊔ I) ((homologyFunctor (ModuleCat.{u} A) 0).obj M) ∧
      IsCompletelyFlatModule A (Ideal.span {r} ⊔ I)
        ((homologyFunctor (ModuleCat.{u} A) 0).obj M) := by
  have : M.IsLE 0 := (isLE_iff _ _).2 fun i hi ↦ h.isZero_homology hM hk (by lia)
  have : M.IsGE 0 := (isGE_iff _ _).2 fun i hi ↦ h.isZero_homology hM hk (by lia)
  have e := isoSingleFunctorHomology M 0
  exact ⟨⟨e⟩, derivedComplete_iff_isDerivedComplete_homology.1 hM 0,
    (ModuleCat.isCompletelyFlat_single_iff _).1 (h.of_iso e)⟩

end Derived

/-! ### Modules -/

namespace IsCompletelyFlatModule

variable {M : ModuleCat.{u} A}

private lemma torsion_of_isDerivedComplete (h : IsCompletelyFlatModule A (Ideal.span {r} ⊔ I) M)
    (hM : IsDerivedComplete (Ideal.span {r} ⊔ I) M) (hk : ∀ m x, r ^ m * x ∈ I → r ^ k * x ∈ I) :
    (∀ x : M, (∀ a ∈ I, a • x = 0) → x = 0) ∧ ∀ m, ∀ x : M,
      r ^ m • x ∈ I • (⊤ : Submodule A M) → r ^ k • x ∈ I • (⊤ : Submodule A M) := by
  let := HasDerivedCategory.standard (ModuleCat.{u} A)
  let := HasDerivedCategory.standard (ModuleCat.{u} (A ⧸ (Ideal.span {r} ⊔ I)))
  exact torsion_of_linearEquiv
    ((singleFunctorCompHomologyFunctorIso (ModuleCat.{u} A) 0).app M).toLinearEquiv
    (homology_of_isCompletelyFlat ((ModuleCat.isCompletelyFlat_single_iff M).2 h)
      (derivedComplete_singleFunctor_iff.2 hM) hk).2

/-- A derived `(r, I)`-complete and `(r, I)`-completely flat module has no `I ^ n`-torsion
(Bhatt and Scholze, Lemma 3.7 (2)). Here `I` is invertible and `r ^ k` kills the `r`-power torsion
of `A ⧸ I`. -/
theorem eq_zero_of_forall_mem_pow_smul_eq_zero
    (h : IsCompletelyFlatModule A (Ideal.span {r} ⊔ I) M)
    (hM : IsDerivedComplete (Ideal.span {r} ⊔ I) M) (hk : ∀ m x, r ^ m * x ∈ I → r ^ k * x ∈ I)
    {n : ℕ} {x : M} (hx : ∀ a ∈ I ^ n, a • x = 0) : x = 0 := by
  induction n generalizing x with
  | zero => simpa using hx 1 (by simp)
  | succ n ih =>
    refine ih fun a ha ↦ (torsion_of_isDerivedComplete h hM hk).1 _ fun b hb ↦ ?_
    rw [smul_smul]
    exact hx _ (pow_succ' I n ▸ Ideal.mul_mem_mul hb ha)

/-- For a derived `(r, I)`-complete and `(r, I)`-completely flat module `M`, the map `M ⊗ I → M` is
injective. Here `I` is invertible and `r ^ k` kills the `r`-power torsion of `A ⧸ I`. -/
theorem lTensor_subtype_injective (h : IsCompletelyFlatModule A (Ideal.span {r} ⊔ I) M)
    (hM : IsDerivedComplete (Ideal.span {r} ⊔ I) M)
    (hk : ∀ m x, r ^ m * x ∈ I → r ^ k * x ∈ I) : Function.Injective (I.subtype.lTensor M) :=
  Ideal.lTensor_subtype_injective_of_forall_smul_eq_zero
    (torsion_of_isDerivedComplete h hM hk).1

/-- For a derived `(r, I)`-complete and `(r, I)`-completely flat module `M`, `r ^ (k * n)` kills the
`r`-power torsion of `M ⧸ I ^ n M` (Bhatt and Scholze, Lemma 3.7 (2)). Here `I` is invertible and
`r ^ k` kills the `r`-power torsion of `A ⧸ I`. -/
theorem pow_smul_mem_pow_smul_top (h : IsCompletelyFlatModule A (Ideal.span {r} ⊔ I) M)
    (hM : IsDerivedComplete (Ideal.span {r} ⊔ I) M) (hk : ∀ m x, r ^ m * x ∈ I → r ^ k * x ∈ I)
    {m n : ℕ} {x : M} (hx : r ^ m • x ∈ I ^ n • (⊤ : Submodule A M)) :
    r ^ (k * n) • x ∈ I ^ n • (⊤ : Submodule A M) := by
  rw [pow_mul]
  exact Ideal.pow_smul_mem_pow_smul_top_of_forall_smul_mem (h.lTensor_subtype_injective hM hk)
    ((torsion_of_isDerivedComplete h hM hk).2 m) n hx

/-- **Completely flat modules are classically complete** (Bhatt and Scholze, Lemma 3.7 (2)). A
derived `(r, I)`-complete and `(r, I)`-completely flat module is classically `(r, I)`-adically
complete. Here `I` is invertible and `r ^ k` kills the `r`-power torsion of `A ⧸ I`. -/
theorem isAdicComplete (h : IsCompletelyFlatModule A (Ideal.span {r} ⊔ I) M)
    (hM : IsDerivedComplete (Ideal.span {r} ⊔ I) M)
    (hk : ∀ m x, r ^ m * x ∈ I → r ^ k * x ∈ I) : IsAdicComplete (Ideal.span {r} ⊔ I) M :=
  hM.isAdicComplete_span_singleton_sup_of_injective_lTensor (Module.Finite.iff_fg.1 inferInstance)
    (h.lTensor_subtype_injective hM hk) (torsion_of_isDerivedComplete h hM hk).2

end IsCompletelyFlatModule

end TauCeti.DerivedDeRham
