/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GaloisGerb.Biproducts
public import TauCeti.RepresentationTheory.GaloisGerb.Cokernel
public import TauCeti.RepresentationTheory.GaloisGerb.Kernel
public import TauCeti.Algebra.Category.EquivariantModuleCat.Abelian
import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
import Mathlib.CategoryTheory.Preadditive.LeftExact

/-!
# Exactness of the forgetful functor on gerb representations

The functor `GroupExtension.GerbRep.forgetToEquivariant` forgets the weight decomposition. It
preserves finite limits and finite colimits. Its composite with
`TauCeti.EquivariantModuleCat.forget` to `K`-modules then does so by
`CategoryTheory.Limits.comp_preservesFiniteLimits` and its dual.

The kernel and the cokernel of a morphism of gerb representations have the linear kernel and the
linear quotient as underlying modules. The forgetful functor to `K`-modules reflects these limits
and colimits.

## References

* R. Kottwitz, *B(G) for all local and global fields* (2014), §2.
-/

public section

open CategoryTheory CategoryTheory.Limits TauCeti

namespace GroupExtension.GerbRep

universe f k x e v

variable {F : Type f} {K : Type k} {X : Type x} {E : Type e}
    [Field F] [Field K] [Algebra F K] [AddCommGroup X] [Group E]
    {S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K)}
    [DecidableEq X] {rho : Representation ℤ (K ≃ₐ[F] K) X}
    {V W : GerbRep.{f, k, x, e, v} S rho}

/-- Forgetting the weights preserves the kernel of each morphism. -/
instance forgetToEquivariant_preservesKernel (u : V ⟶ W) :
    PreservesLimit (parallelPair u 0) (forgetToEquivariant S rho) := by
  let := MulSemiringAction.compHom K S.rightHom
  let G := EquivariantModuleCat.forget.{v} K E
  have : PreservesLimit (parallelPair u 0) (forgetToEquivariant S rho ⋙ G) := by
    apply preservesLimit_of_preserves_limit_cone (isLimitKernelFork u)
    refine (isLimitMapConeForkEquiv' _ (kernelι_comp u)).symm ?_
    exact IsLimit.ofIsoLimit (ModuleCat.kernelIsLimit (G.map u.hom))
      (Fork.ext (Iso.refl _) (by ext x; exact kernelι_apply u x))
  have := reflectsLimit_of_reflectsIsomorphisms (parallelPair u 0 ⋙ forgetToEquivariant S rho) G
  exact preservesLimit_of_reflects_of_preserves (forgetToEquivariant S rho) G

/-- Forgetting the weights preserves the cokernel of each morphism. -/
instance forgetToEquivariant_preservesCokernel (u : V ⟶ W) :
    PreservesColimit (parallelPair u 0) (forgetToEquivariant S rho) := by
  let := MulSemiringAction.compHom K S.rightHom
  let G := EquivariantModuleCat.forget.{v} K E
  have : PreservesColimit (parallelPair u 0) (forgetToEquivariant S rho ⋙ G) := by
    apply preservesColimit_of_preserves_colimit_cocone (cokernelIsColimit u)
    refine (isColimitMapCoconeCoforkEquiv' _ (comp_cokernelπ u)).symm ?_
    exact IsColimit.ofIsoColimit (ModuleCat.cokernelIsColimit (G.map u.hom))
      (Cofork.ext (Iso.refl _) (by ext w; exact (cokernelπ_apply u w).symm))
  have := reflectsColimit_of_reflectsIsomorphisms (parallelPair u 0 ⋙ forgetToEquivariant S rho) G
  exact preservesColimit_of_reflects_of_preserves (forgetToEquivariant S rho) G

/-- Forgetting the weights preserves finite limits. -/
instance : PreservesFiniteLimits (forgetToEquivariant.{f, k, x, e, v} S rho) :=
  have := hasBinaryBiproducts_of_finite_biproducts (GerbRep.{f, k, x, e, v} S rho)
  have : HasEqualizers (GerbRep.{f, k, x, e, v} S rho) :=
    Preadditive.hasEqualizers_of_hasKernels
  Functor.preservesFiniteLimits_of_preservesKernels _

/-- Forgetting the weights preserves finite colimits. -/
instance : PreservesFiniteColimits (forgetToEquivariant.{f, k, x, e, v} S rho) :=
  have := hasBinaryBiproducts_of_finite_biproducts (GerbRep.{f, k, x, e, v} S rho)
  have : HasCoequalizers (GerbRep.{f, k, x, e, v} S rho) :=
    Preadditive.hasCoequalizers_of_hasCokernels
  Functor.preservesFiniteColimits_of_preservesCokernels _

end GroupExtension.GerbRep
