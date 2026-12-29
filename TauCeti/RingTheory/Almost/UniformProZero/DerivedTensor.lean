/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.KFlat.DerivabilityStructure
public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor.Linear
public import TauCeti.RingTheory.Almost.UniformProZero.Linear

/-!
# Uniform annihilation after derived tensor product

Given compatible maps of modules `V → Fₙ` over a commutative ring `V`, consider the maps
`Hⁱ(K) → Hⁱ(K ⊗ᴸ[V] Fₙ)` for an arbitrary object `K` of the unbounded derived category.
If the original maps form a uniform almost-pro-isomorphism, the kernels and cokernels of
these cohomology maps are uniformly almost-pro-zero, with constants independent of `K`
and `i`. In particular the step bound in quantitative Riemann extension still works after
derived base change (Bhatt, *On the direct summand conjecture and its derived variant*,
Remark 4.3).

We use the linearity of `TauCeti.derivedTensor` in the coefficient module. This lets us apply
the uniform bound for linear functors directly to cohomology in each degree.
-/

public section

open CategoryTheory Limits DerivedCategory TauCeti

universe w u

variable {V : Type u} [CommRing V] [HasDerivedCategory.{w} (ModuleCat.{u} V)]
  {F : ModuleTower.{u} V}

namespace DerivedCategory

/-- The comparison from the constant tower on `Hⁱ(K)` to the tower of `Hⁱ(K ⊗ᴸ[V] Fₙ)`
induced by compatible maps `fₙ : V → Fₙ`. The source is identified using the right unitor
of the derived tensor product. -/
noncomputable def toDerivedTensorCohomologyTower (K : DerivedCategory (ModuleCat.{u} V))
    (i : ℤ) (f : (Functor.const ℕᵒᵖ).obj (ModuleCat.of V V) ⟶ F) :
    (Functor.const ℕᵒᵖ).obj ((homologyFunctor _ i).obj K) ⟶
      F ⋙ singleFunctor _ 0 ⋙ (derivedTensor _).obj K ⋙ homologyFunctor _ i :=
  (Functor.const ℕᵒᵖ).map ((homologyFunctor _ i).map ((derivedTensorRightUnitor _).inv.app K)) ≫
    (Functor.constComp ℕᵒᵖ (ModuleCat.of V V)
      (singleFunctor _ 0 ⋙ (derivedTensor _).obj K ⋙ homologyFunctor _ i)).inv ≫
    Functor.whiskerRight f _

@[simp]
theorem toDerivedTensorCohomologyTower_app (K : DerivedCategory (ModuleCat.{u} V))
    (i : ℤ) (f : (Functor.const ℕᵒᵖ).obj (ModuleCat.of V V) ⟶ F) (n : ℕᵒᵖ) :
    (K.toDerivedTensorCohomologyTower i f).app n =
      (homologyFunctor _ i).map ((derivedTensorRightUnitor _).inv.app K) ≫
        (homologyFunctor _ i).map (((derivedTensor _).obj K).map
          ((singleFunctor _ 0).map (f.app n))) := by
  simp only [toDerivedTensorCohomologyTower, NatTrans.comp_app, Functor.const_map_app,
    Functor.constComp_inv_app, Functor.whiskerRight_app, Functor.comp_map]
  -- The source of the identity is written using the composite with the constant functor.
  erw [Category.id_comp]

end DerivedCategory

namespace TauCeti.Almost.BasicSetup.IsUniformAlmostProIso

/-- **Uniform annihilation survives derived tensor products** (Bhatt, Remark 4.3).
For every `K` and `i`, each `g k * ε` with `ε ∈ S.ideal` kills the `c k`-step transitions
of both the kernel and the cokernel towers of `Hⁱ(K) → Hⁱ(K ⊗ᴸ[V] Fₙ)`. -/
theorem isUniformlyAlmostProZero_derivedTensor {S : BasicSetup V} {g : ℕ → V} {c : ℕ → ℕ}
    {f : (Functor.const ℕᵒᵖ).obj (ModuleCat.of V V) ⟶ F} (hf : S.IsUniformAlmostProIso g c f)
    (K : DerivedCategory (ModuleCat.{u} V)) (i : ℤ) :
    S.IsUniformlyAlmostProZero g c (kernel (K.toDerivedTensorCohomologyTower i f)) ∧
      S.IsUniformlyAlmostProZero g c (cokernel (K.toDerivedTensorCohomologyTower i f)) := by
  let H := singleFunctor (ModuleCat.{u} V) 0 ⋙ (derivedTensor _).obj K ⋙ homologyFunctor _ i
  obtain ⟨hker, hcoker⟩ := hf.isUniformlyAlmostProZero_whiskerRight H
  -- Identifying the source by the unitor changes both towers by isomorphisms.
  rw [toDerivedTensorCohomologyTower, ← Category.assoc]
  exact ⟨hker.of_mono (kernelIsIsoComp _ _).hom, hcoker.of_mono (cokernelEpiComp _ _).hom⟩

end TauCeti.Almost.BasicSetup.IsUniformAlmostProIso
