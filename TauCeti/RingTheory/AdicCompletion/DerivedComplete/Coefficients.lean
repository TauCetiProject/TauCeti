/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Tensor.Coefficients
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module
import TauCeti.LinearAlgebra.Dual.FiniteProjective

/-!
# Derived completeness of homology with coefficients

Let `P` be a complex of modules over a commutative ring `A`, of any shape, and `J` an ideal of `A`.
We record how derived `J`-completeness of the homology of `P` with coefficients in a module
(`HomologicalComplex.homologyCoefficients`) depends on the module.

## Main results

* `HomologicalComplex.isDerivedComplete_homologyCoefficients_X₃`: derived completeness passes to the
  last term of a short exact sequence of coefficients if the terms of `P` are flat.
* `HomologicalComplex.isDerivedComplete_homologyCoefficients_of_projective`: derived completeness
  passes from coefficients in `A` to coefficients in a finite projective module.
-/

public section

open CategoryTheory TauCeti

universe u

namespace HomologicalComplex

variable {A : Type u} [CommRing A] {ι : Type*} {c : ComplexShape ι}
  (P : HomologicalComplex (ModuleCat.{u} A) c) {J : Ideal A}

/-- If homology with coefficients in the first two terms of a short exact sequence is derived
`J`-complete in degree `i` and in the next degree `j`, then homology with coefficients in the last
term is derived `J`-complete in degree `i`. -/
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

end HomologicalComplex
