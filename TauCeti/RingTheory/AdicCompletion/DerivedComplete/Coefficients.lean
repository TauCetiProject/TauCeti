/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Tensor.Coefficients
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module.Basic
import Mathlib.RingTheory.Regular.Category
import TauCeti.Algebra.Category.ModuleCat.Quotient
import TauCeti.Algebra.Module.Torsion.Regular
import TauCeti.LinearAlgebra.Dual.FiniteProjective

/-!
# Derived completeness of homology with coefficients

Let `P` be a complex of modules over a commutative ring `A`, of any shape, and `J` an ideal of `A`.
We record how derived `J`-completeness of the homology of `P` with coefficients in a module
(`HomologicalComplex.homologyCoefficients`) depends on the module. If the terms of `P` are flat,
then for `r ∈ A` and derived `(r)`-complete homology, vanishing with coefficients in `N` can be
tested on `N ⧸ r N` if `r` is regular on `N`, by the derived Nakayama lemma, and on the `r`-power
torsion `T` of `N` and on `(N ⧸ T) ⧸ r` if that torsion is bounded.

## Main results

* `HomologicalComplex.isDerivedComplete_homologyCoefficients_X₃`: derived completeness passes to the
  last term of a short exact sequence of coefficients if the terms of `P` are flat.
* `HomologicalComplex.isDerivedComplete_homologyCoefficients_of_projective`: derived completeness
  passes from coefficients in `A` to coefficients in a finite projective module.
* `HomologicalComplex.isZero_homologyCoefficients_of_isSMulRegular`,
  `HomologicalComplex.isZero_homologyCoefficients_of_torsionBy_pow`: the two tests for vanishing, if
  the terms of `P` are flat.
-/

public section

open CategoryTheory Limits TauCeti
open scoped Pointwise

universe u

namespace HomologicalComplex

variable {A : Type u} [CommRing A] {ι : Type*} {c : ComplexShape ι}
  (P : HomologicalComplex (ModuleCat.{u} A) c) {J : Ideal A}

/-- Let `P` have flat terms. If homology with coefficients in the first two terms of a short exact
sequence is derived `J`-complete in degree `i` and in the next degree `j`, then homology with
coefficients in the last term is derived `J`-complete in degree `i`. -/
theorem isDerivedComplete_homologyCoefficients_X₃ (hP : ∀ i, Module.Flat A (P.X i))
    {S : ShortComplex (ModuleCat.{u} A)} (hS : S.ShortExact)
    {i j : ι} (hij : c.Rel i j)
    (h₁ : IsDerivedComplete J ((P.homologyCoefficients i).obj S.X₁))
    (h₂ : IsDerivedComplete J ((P.homologyCoefficients i).obj S.X₂))
    (h₁' : IsDerivedComplete J ((P.homologyCoefficients j).obj S.X₁))
    (h₂' : IsDerivedComplete J ((P.homologyCoefficients j).obj S.X₂)) :
    IsDerivedComplete J ((P.homologyCoefficients i).obj S.X₃) := by
  obtain ⟨δ, h, h'⟩ := P.exists_exact_exact_homologyCoefficients hP hS hij
  exact .of_exact_of_exact_of_exact (P.exact_homologyCoefficients hP hS i) h h' h₁ h₂ h₁' h₂'

/-- If homology with coefficients in `A` is derived `J`-complete, so is homology with
coefficients in a finite projective module. -/
theorem isDerivedComplete_homologyCoefficients_of_projective (N : ModuleCat.{u} A)
    [Module.Finite A N] [Module.Projective A N] {i : ι}
    (h : IsDerivedComplete J ((P.homologyCoefficients i).obj (.of A A))) :
    IsDerivedComplete J ((P.homologyCoefficients i).obj N) := by
  -- `N` is a direct summand of a finite free module.
  obtain ⟨m, b, φ, hb⟩ := exists_sum_dual_smul_eq (R := A) (M := N)
  let H := P.homologyCoefficients i
  let e (i : Fin m) : ModuleCat.of A A ⟶ N := ModuleCat.ofHom (LinearMap.toSpanSingleton A N (b i))
  refine (IsDerivedComplete.pi fun _ : Fin m ↦ h).of_comp_eq_smul (c := 1)
    (∑ i, (H.map (e i)).hom ∘ₗ LinearMap.proj i)
    (LinearMap.pi fun i ↦ (H.map (ModuleCat.ofHom (φ i))).hom) (fun y ↦ ?_)
    (by simp [Ideal.radical_top])
  have hid : ∑ i, ModuleCat.ofHom (φ i) ≫ e i = 𝟙 N := by
    ext x : 2
    simpa [e] using hb x
  have h' := congrArg H.map hid
  simp only [Functor.map_sum, Functor.map_comp, CategoryTheory.Functor.map_id] at h'
  simpa using ConcreteCategory.congr_hom h' y

section Vanishing

variable (hP : ∀ i, Module.Flat A (P.X i)) {N : ModuleCat.{u} A} {r : A} {i j : ι}
include hP

/-- Let `P` have flat terms and let `r` be regular on `N`. If homology with coefficients in `N` is
derived `(r)`-complete in degree `i`, and homology with coefficients in `N ⧸ r N` vanishes there,
then so does homology with coefficients in `N`. -/
theorem isZero_homologyCoefficients_of_isSMulRegular (hr : IsSMulRegular N r)
    (hc : IsDerivedComplete (Ideal.span {r}) ((P.homologyCoefficients i).obj N))
    (h : IsZero ((P.homologyCoefficients i).obj (.of A (QuotSMulTop r N)))) :
    IsZero ((P.homologyCoefficients i).obj N) := by
  -- the third term of `ModuleCat.smulShortComplex N r` is `N ⧸ r N` by definition
  have : Subsingleton ((P.homologyCoefficients i).obj (ModuleCat.smulShortComplex N r).X₃) :=
    ModuleCat.subsingleton_of_isZero h
  -- so `r` acts surjectively on the derived complete module `Hᵢ(N ⊗ P)`, which is therefore zero
  have : Subsingleton ((P.homologyCoefficients i).obj N) :=
    Submodule.subsingleton_iff A |>.1 <| subsingleton_of_top_le_bot <|
      (hc.eq_bot_of_le_pointwise_smul (Ideal.mem_span_singleton_self r) fun y _ ↦ by
        obtain ⟨z, rfl⟩ := (P.exact_homologyCoefficients hP hr.smulShortComplex_shortExact i y).1
          (Subsingleton.elim _ _)
        have hmap :
            (P.homologyCoefficients i).map (ModuleCat.smulShortComplex N r).f z = r • z := by
          rw [ModuleCat.smulShortComplex_f_eq_smul_id]
          exact homologyCoefficients_map_smul_id N r z
        rw [hmap]
        exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top).le
  exact ModuleCat.isZero_of_subsingleton _

/-- Let `P` have flat terms. Let `T` be the `r ^ k`-torsion of `N`, and suppose that it is all the
`r`-power torsion of `N`. Suppose that homology with coefficients in `N` is derived `(r)`-complete
in degree `i` and in the next degree `j`. If homology with coefficients in `T` and in `(N ⧸ T) ⧸ r`
vanishes in degree `i`, then so does homology with coefficients in `N`. -/
theorem isZero_homologyCoefficients_of_torsionBy_pow {k : ℕ} (hij : c.Rel i j)
    (hk : ∀ x : N, r ^ (k + 1) • x = 0 → r ^ k • x = 0)
    (hc : IsDerivedComplete (Ideal.span {r}) ((P.homologyCoefficients i).obj N))
    (hc' : IsDerivedComplete (Ideal.span {r}) ((P.homologyCoefficients j).obj N))
    (h₁ : IsZero ((P.homologyCoefficients i).obj (.of A (Submodule.torsionBy A N (r ^ k)))))
    (h₂ : IsZero ((P.homologyCoefficients i).obj
      (.of A (QuotSMulTop r (N ⧸ Submodule.torsionBy A N (r ^ k)))))) :
    IsZero ((P.homologyCoefficients i).obj N) := by
  let S := (Submodule.torsionBy A N (r ^ k)).quotientShortComplex
  have hS : S.ShortExact := Submodule.shortExact_quotientShortComplex _
  -- homology with coefficients in `T` is killed by `r ^ k`
  have hT (l : ι) : IsDerivedComplete (Ideal.span {r}) ((P.homologyCoefficients l).obj S.X₁) :=
    .of_pow_smul_eq_bot (k := k) <| by
      rw [Ideal.span_singleton_pow, eq_bot_iff, Submodule.smul_le]
      intro a ha y _
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      rw [mul_smul, smul_homologyCoefficients_eq_zero (f := r ^ k)
        (fun x ↦ Submodule.smul_torsionBy _ x), smul_zero]
      exact zero_mem _
  exact P.isZero_homologyCoefficients_X₂ hP hS h₁ <|
    P.isZero_homologyCoefficients_of_isSMulRegular hP (N := S.X₃) (.quotient_torsionBy_pow hk)
      (P.isDerivedComplete_homologyCoefficients_X₃ hP hS hij (hT i) hc (hT j) hc') h₂

end Vanishing

end HomologicalComplex
