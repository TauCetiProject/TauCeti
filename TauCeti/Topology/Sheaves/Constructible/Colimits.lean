/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Kernels
public import TauCeti.Topology.Sheaves.Constructible.Morphism
import TauCeti.Algebra.Category.FGModuleCat.Basic
import TauCeti.Algebra.Category.ModuleCat.Colimits
import TauCeti.CategoryTheory.ObjectProperty.FiniteProducts
import TauCeti.CategoryTheory.ObjectProperty.Kernels
import TauCeti.CategoryTheory.Sites.Limits

/-!
# Finite colimits of constructible sheaves

Let `Λ` be a ring. The constructible sheaves of `Λ`-modules on a topological space are closed under
finite direct sums. On a quasi-compact and quasi-separated space with a basis of quasi-compact open
sets, for example a spectral space, they are closed under finite colimits. The ring
need not be noetherian: a morphism between constant sheaves with finitely generated source is
locally given by a homomorphism of modules, so a morphism of
constructible sheaves on such a space is constant on the members of a finite stratification.

## Main declarations

* `TopCat.Sheaf.IsFiniteConstantOn.biprod`: the direct sum of two sheaves which are finite constant
  on a subset is finite constant on it.
* `TopCat.Sheaf.IsConstructible.biprod`: the direct sum of two constructible sheaves on a
  topological space is constructible.
* `TopCat.Sheaf.IsConstructible.cokernel`: on a quasi-compact and quasi-separated space with a
  basis of quasi-compact open sets, the cokernel of a morphism of constructible sheaves is
  constructible.
* `TopCat.Sheaf.isClosedUnderFiniteColimits_isConstructible`: on such a space, constructible
  sheaves are closed under finite colimits.

## References

* P. Scholze, *Étale cohomology of diamonds*, arXiv:1709.07343, Remark 20.3 and Lemma 20.4.
-/

public section

open CategoryTheory Limits TopologicalSpace Topology Opposite Function

universe u

namespace TopCat.Sheaf

variable {Λ : Type u} [Ring Λ] {X T Y : TopCat.{u}}

/-- The cokernel of a morphism finite constant on `A` is finite constant on `A`. -/
theorem IsFiniteConstantMapOn.cokernel {F G : X.Sheaf (ModuleCat.{u} Λ)} {f : F ⟶ G} {A : Set X}
    (h : IsFiniteConstantMapOn f A) : (Limits.cokernel f).IsFiniteConstantOn A := by
  have := TopCat.Sheaf.pullback_additive (ModuleCat.{u} Λ) (subsetInclusion A)
  have := Functor.preservesZeroMorphisms_of_additive
    (TopCat.Sheaf.pullback (ModuleCat.{u} Λ) (subsetInclusion A))
  obtain ⟨M, N, φ, _, _, ⟨e⟩⟩ := isFiniteConstantMapOn_iff.1 h
  refine isFiniteConstantOn_iff.2 ⟨Limits.cokernel φ, ModuleCat.finite_cokernel φ, ⟨?_⟩⟩
  -- Use the adjunction explicitly before instance search unfolds the subset inclusion.
  haveI : PreservesColimitsOfSize.{0, 0}
      (TopCat.Sheaf.pullback (ModuleCat.{u} Λ) (subsetInclusion A)) :=
    Adjunction.leftAdjoint_preservesColimits
      (pullbackPushforwardAdjunction (ModuleCat.{u} Λ) (subsetInclusion A))
  have := PreservesColimitsOfSize.preservesFiniteColimits.{0, 0}
    (TopCat.Sheaf.pullback (ModuleCat.{u} Λ) (subsetInclusion A))
  exact PreservesCokernel.iso (TopCat.Sheaf.pullback (ModuleCat.{u} Λ) (subsetInclusion A)) f ≪≫
    (Limits.coker _).mapIso e ≪≫
    (PreservesCokernel.iso
      (constantSheaf (Opens.grothendieckTopology (TopCat.of A)) (ModuleCat.{u} Λ)) φ).symm

/-- The direct sum of two sheaves which are finite constant on `Z` is finite constant on `Z`. -/
theorem IsFiniteConstantOn.biprod {F G : X.Sheaf (ModuleCat.{u} Λ)} {Z : Set X}
    (hF : F.IsFiniteConstantOn Z) (hG : G.IsFiniteConstantOn Z) :
    (F ⊞ G).IsFiniteConstantOn Z := by
  have := TopCat.Sheaf.pullback_additive (ModuleCat.{u} Λ) (subsetInclusion Z)
  have := Functor.preservesZeroMorphisms_of_additive
    (TopCat.Sheaf.pullback (ModuleCat.{u} Λ) (subsetInclusion Z))
  have := preservesBinaryBiproduct_of_preservesBinaryCoproduct (X := F) (Y := G)
    (TopCat.Sheaf.pullback (ModuleCat.{u} Λ) (subsetInclusion Z))
  obtain ⟨M, hM, ⟨eM⟩⟩ := isFiniteConstantOn_iff.1 hF
  obtain ⟨N, hN, ⟨eN⟩⟩ := isFiniteConstantOn_iff.1 hG
  have := preservesBinaryBiproduct_of_preservesBinaryCoproduct (X := M) (Y := N)
    (constantSheaf (Opens.grothendieckTopology (TopCat.of Z)) (ModuleCat.{u} Λ))
  exact isFiniteConstantOn_iff.2 ⟨M ⊞ N,
    (ModuleCat.isFG_iff _).mp ((ModuleCat.isFG Λ).prop_biprod_of_isClosedUnderBinaryProducts
      ((ModuleCat.isFG_iff M).mpr hM) ((ModuleCat.isFG_iff N).mpr hN)),
    ⟨(TopCat.Sheaf.pullback (ModuleCat.{u} Λ) (subsetInclusion Z)).mapBiprod F G ≪≫
      biprod.mapIso eM eN ≪≫
        ((constantSheaf (Opens.grothendieckTopology (TopCat.of Z))
          (ModuleCat.{u} Λ)).mapBiprod M N).symm⟩⟩

/-- The direct sum of two constructible sheaves on a topological space is constructible. -/
theorem IsConstructible.biprod {F G : X.Sheaf (ModuleCat.{u} Λ)} (hF : F.IsConstructible)
    (hG : G.IsConstructible) : (F ⊞ G).IsConstructible :=
  isConstructible_def.2 ((hF.hasConstructibleStratification_and hG).mono fun _ h ↦
    h.1.biprod h.2)

section Cokernel

variable [CompactSpace X] [QuasiSeparatedSpace X] [PrespectralSpace X]

/-- On a quasi-compact and quasi-separated space with a basis of quasi-compact open sets, the
cokernel of a morphism of constructible sheaves is constructible. -/
theorem IsConstructible.cokernel {F G : X.Sheaf (ModuleCat.{u} Λ)} (hF : F.IsConstructible)
    (hG : G.IsConstructible) (f : F ⟶ G) : (Limits.cokernel f).IsConstructible := by
  obtain ⟨ι, _, Z, hZ, hd, hU, h⟩ := hF.exists_partition_map hG f
  exact isConstructible_of_finite hZ hd hU fun i ↦ (h i).cokernel

end Cokernel

section ObjectProperty

/-- Constructible sheaves on a topological space are closed under finite direct sums. -/
instance isClosedUnderFiniteCoproducts_isConstructible :
    ObjectProperty.IsClosedUnderFiniteCoproducts
      (IsConstructible : ObjectProperty (X.Sheaf (ModuleCat.{u} Λ))) := by
  have : ObjectProperty.IsClosedUnderBinaryCoproducts
      (IsConstructible : ObjectProperty (X.Sheaf (ModuleCat.{u} Λ))) :=
    ObjectProperty.isClosedUnderBinaryCoproducts_of_prop_biprod _ fun _ _ hF hG ↦ hF.biprod hG
  exact .mk'

variable [CompactSpace X] [QuasiSeparatedSpace X] [PrespectralSpace X]

/-- Constructible sheaves on a quasi-compact and quasi-separated space with a basis of
quasi-compact open sets are closed under cokernels. -/
instance isClosedUnderCokernels_isConstructible : ObjectProperty.IsClosedUnderCokernels
    (IsConstructible : ObjectProperty (X.Sheaf (ModuleCat.{u} Λ))) where
  cokernels_le := fun _ ⟨f, _, hk, hF, hG⟩ ↦
    (hF.cokernel hG f).of_iso ((cokernelIsCokernel f).coconePointUniqueUpToIso hk)

/-- Constructible sheaves on a quasi-compact and quasi-separated space with a basis of
quasi-compact open sets are closed under finite colimits. -/
instance isClosedUnderFiniteColimits_isConstructible : ObjectProperty.IsClosedUnderFiniteColimits
    (IsConstructible : ObjectProperty (X.Sheaf (ModuleCat.{u} Λ))) :=
  ObjectProperty.isClosedUnderFiniteColimits_of_isClosedUnderCokernels _

end ObjectProperty

end TopCat.Sheaf
