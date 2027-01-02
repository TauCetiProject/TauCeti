/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Kernels
public import Mathlib.RingTheory.Noetherian.Defs
public import TauCeti.Topology.Sheaves.Constructible.Morphism
import Mathlib.RingTheory.Noetherian.Basic
import TauCeti.CategoryTheory.Sites.Limits

/-!
# Kernels of morphisms of constructible sheaves

Let `Λ` be a noetherian ring and `X` a quasi-compact and quasi-separated space with a basis of
quasi-compact open sets, for example a spectral space. The kernel of a morphism of constructible
sheaves of `Λ`-modules on `X` is constructible: the morphism is constant on the members of a finite
stratification, and restriction to a subset and the constant sheaf functor are exact. The ring must
be noetherian, since a kernel of finitely generated modules has to be finitely generated.

## Main declarations

* `TopCat.Sheaf.IsFiniteConstantMapOn.kernel`: over a noetherian ring and on any space, the kernel
  of a morphism finite constant on a subset is finite constant on it.
* `TopCat.Sheaf.IsConstructible.kernel`: over a noetherian ring, on a quasi-compact and
  quasi-separated space with a basis of quasi-compact open sets, the kernel of a morphism of
  constructible sheaves is constructible.
* `TopCat.Sheaf.isClosedUnderKernels_isConstructible`: under the same hypotheses, constructible
  sheaves are closed under kernels.

## References

* P. Scholze, *Étale cohomology of diamonds*, arXiv:1709.07343, Remark 20.3.
* The formal template of the three proofs is the treatment of cokernels in
  `TauCeti.Topology.Sheaves.Constructible.Colimits`.
-/

public section

open CategoryTheory Limits TopologicalSpace Topology

universe u

namespace TopCat.Sheaf

variable {Λ : Type u} [Ring Λ] [IsNoetherianRing Λ] {X : TopCat.{u}}

/-- Over a noetherian ring, the kernel of a morphism finite constant on `A` is finite constant
on `A`. -/
theorem IsFiniteConstantMapOn.kernel {F G : X.Sheaf (ModuleCat.{u} Λ)} {f : F ⟶ G} {A : Set X}
    (h : IsFiniteConstantMapOn f A) : (Limits.kernel f).IsFiniteConstantOn A := by
  have := TopCat.Sheaf.pullback_additive (ModuleCat.{u} Λ) (subsetInclusion A)
  have := Functor.preservesZeroMorphisms_of_additive
    (TopCat.Sheaf.pullback (ModuleCat.{u} Λ) (subsetInclusion A))
  have := TopCat.Sheaf.preservesFiniteLimits_pullback (ModuleCat.{u} Λ) (subsetInclusion A)
  obtain ⟨M, N, φ, _, _, ⟨e⟩⟩ := isFiniteConstantMapOn_iff.1 h
  exact isFiniteConstantOn_iff.2 ⟨Limits.kernel φ,
    Module.Finite.equiv (ModuleCat.kernelIsoKer φ).toLinearEquiv.symm,
    ⟨PreservesKernel.iso (TopCat.Sheaf.pullback (ModuleCat.{u} Λ) (subsetInclusion A)) f ≪≫
      (Limits.ker _).mapIso e ≪≫
      (PreservesKernel.iso
        (constantSheaf (Opens.grothendieckTopology (TopCat.of A)) (ModuleCat.{u} Λ)) φ).symm⟩⟩

variable [CompactSpace X] [QuasiSeparatedSpace X] [PrespectralSpace X]

/-- Over a noetherian ring, on a quasi-compact and quasi-separated space with a basis of
quasi-compact open sets, the kernel of a morphism of constructible sheaves is constructible. -/
theorem IsConstructible.kernel {F G : X.Sheaf (ModuleCat.{u} Λ)} (hF : F.IsConstructible)
    (hG : G.IsConstructible) (f : F ⟶ G) : (Limits.kernel f).IsConstructible := by
  obtain ⟨ι, _, Z, hZ, hd, hU, h⟩ := hF.exists_partition_map hG f
  exact isConstructible_of_finite hZ hd hU fun i ↦ (h i).kernel

/-- Over a noetherian ring, constructible sheaves on a quasi-compact and quasi-separated space with
a basis of quasi-compact open sets are closed under kernels. -/
instance isClosedUnderKernels_isConstructible : ObjectProperty.IsClosedUnderKernels
    (IsConstructible : ObjectProperty (X.Sheaf (ModuleCat.{u} Λ))) where
  kernels_le := fun _ ⟨f, _, hk, hF, hG⟩ ↦
    (hF.kernel hG f).of_iso ((kernelIsKernel f).conePointUniqueUpToIso hk)

end TopCat.Sheaf
