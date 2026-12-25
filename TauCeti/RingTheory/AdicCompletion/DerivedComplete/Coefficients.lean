/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Coefficients
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module
import TauCeti.LinearAlgebra.Dual.FiniteProjective

/-!
# Derived completeness of cohomology with coefficients

Let `P` be a cochain complex of modules over a commutative ring `A` and `J` an ideal of `A`. We
record how derived `J`-completeness of the cohomology of `P` with coefficients in a module
(`CochainComplex.homologyCoefficients`) depends on the module.

## Main results

* `CochainComplex.isDerivedComplete_homologyCoefficients_X₃`: derived completeness passes to the
  last term of a short exact sequence of coefficients if the terms of `P` are flat.
* `CochainComplex.isDerivedComplete_homologyCoefficients_of_projective`: derived completeness passes
  from coefficients in `A` to coefficients in a finite projective module.
-/

public section

open CategoryTheory TauCeti

universe u

namespace CochainComplex

variable {A : Type u} [CommRing A] (P : CochainComplex (ModuleCat.{u} A) ℤ) {J : Ideal A}

/-- If cohomology with coefficients in the first two terms of a short exact sequence is derived
`J`-complete, so is cohomology with coefficients in the last term. -/
theorem isDerivedComplete_homologyCoefficients_X₃ (hP : ∀ n, Module.Flat A (P.X n))
    {S : ShortComplex (ModuleCat.{u} A)} (hS : S.ShortExact)
    (h₁ : ∀ n, IsDerivedComplete J ((P.homologyCoefficients n).obj S.X₁))
    (h₂ : ∀ n, IsDerivedComplete J ((P.homologyCoefficients n).obj S.X₂)) (n : ℤ) :
    IsDerivedComplete J ((P.homologyCoefficients n).obj S.X₃) := by
  obtain ⟨δ, h, h'⟩ := P.exists_exact_exact_homologyCoefficients hP hS (n := n) rfl
  exact .of_exact_of_exact_of_exact (P.exact_homologyCoefficients hP hS n) h h' (h₁ n) (h₂ n)
    (h₁ _) (h₂ _)

/-- If cohomology with coefficients in `A` is derived `J`-complete, so is cohomology with
coefficients in a finite projective module. -/
theorem isDerivedComplete_homologyCoefficients_of_projective (N : ModuleCat.{u} A)
    [Module.Finite A N] [Module.Projective A N] {n : ℤ}
    (h : IsDerivedComplete J ((P.homologyCoefficients n).obj (.of A A))) :
    IsDerivedComplete J ((P.homologyCoefficients n).obj N) := by
  -- `N` is a direct summand of a finite free module.
  obtain ⟨m, b, φ, hb⟩ := exists_sum_dual_smul_eq (R := A) (M := N)
  let H := P.homologyCoefficients n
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

end CochainComplex
