/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GKModule.Compatible
public import TauCeti.RepresentationTheory.GKModule.PolarRestriction.RealReductive
import TauCeti.RepresentationTheory.Compact.Semisimple
import TauCeti.RepresentationTheory.Continuous.GFinite.TensorProduct

/-!
# Compatible modules finite over the centre are Harish-Chandra modules

Let `K` be a compact Lie group acting continuously on a Lie algebra `𝔤`, and let `M` be a finitely
generated `(𝔤, K)`-module on which `K` acts smoothly, with differential the action of `Lie K`. If
the annihilator of `M` in the centre of `U(𝔤)` has finite codimension and the pair `(𝔤, K)` has a
polar restriction (`TauCeti.GKModule.IsPolarRestriction`) which changes the elements of `𝔤` only by
the span of the image of `Lie K`, then `M` is admissible. This applies to the complexified pair of a
real reductive group with the fixed subgroup of a Cartan involution. The module need not be
irreducible; for irreducible modules the condition on the centre is not needed, see
`TauCeti/RepresentationTheory/GKModule/Irreducible/HarishChandra.lean`.

## Main statements

* `TauCeti.GKModule.IsCompatible.isHarishChandraModule_of_isPolarRestriction`: the theorem for a
  pair with a polar restriction.
* `TauCeti.GKModule.IsCompatible.isHarishChandraModule_of_cartanInvolution`: the theorem for a real
  reductive group.

## References

* Harish-Chandra, *Representations of a semisimple Lie group on a Banach space. I*, Trans. Amer.
  Math. Soc. 75 (1953), 185–243.
* N. R. Wallach, *Real Reductive Groups I*, Academic Press (1988), §3.4.
-/

public section

open Representation TauCeti.Lie TauCeti.UniversalEnvelopingAlgebra
open scoped ContDiff Manifold TensorProduct

attribute [local instance] ContMDiffMul.boundarylessManifold
  LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti.GKModule

section PolarRestriction

variable {k 𝔤 : Type*} [RCLike k] [LieRing 𝔤] [LieAlgebra k 𝔤] [Module ℝ 𝔤]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {K : Type*} [TopologicalSpace K] [ChartedSpace H K] [Group K]
  [IsTopologicalGroup K] [CompactSpace K]
  {Ad : Representation k K 𝔤} [Ad.IsLieAction] {V : Type*} [AddCommGroup V] [Module k V]
  [LieRingModule 𝔤 V] [LieModule k 𝔤 V] {M : GKModule Ad V} {ι : GroupLieAlgebra I K →ₗ[ℝ] 𝔤}
  {Q : Type*} [AddCommGroup Q] [Module k Q] [FiniteDimensional k Q]
  {r : 𝔤 →ₗ[k] Q} {π : 𝔤 →ₗ[k] 𝔤}

/-- **Finitely generated compatible modules finite over the centre are Harish-Chandra modules, given
a polar restriction** `r`, `π` such that every `x - π x` lies in the span of the image of `Lie K`,
for a compact Lie group `K` acting continuously on `𝔤`. -/
theorem IsCompatible.isHarishChandraModule_of_isPolarRestriction
    (hι : M.IsCompatible ι) (hAd : Ad.IsContinuousGFinite) (hr : IsPolarRestriction Ad r π)
    (hπ : ∀ x, x - π x ∈ Submodule.span k (Set.range ι)) {s : Finset V}
    (hs : LieSubmodule.lieSpan k 𝔤 (s : Set V) = ⊤)
    [FiniteDimensional k (Subalgebra.center k (UniversalEnvelopingAlgebra k 𝔤) ⧸
      RingHom.ker (centralAction k 𝔤 V :
        Subalgebra.center k (UniversalEnvelopingAlgebra k 𝔤) →+* Module.End k V))] :
    M.IsHarishChandraModule :=
  hr.isHarishChandraModule hs (fun E _ x _ he ↦ hι.lie_mem E (hπ x) he)
    fun E _ ↦ (hAd.symmetricAlgebra.tprod
      (hι.isContinuousGFinite.subrepresentation E)).isSemisimpleRepresentation

end PolarRestriction

section CartanInvolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

variable {D : CartanInvolution I G}
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [ChartedSpace H' D.fixedSubgroup]
  [LieGroup J ∞ D.fixedSubgroup]

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra I G) V]
  [LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) V]
  {M : GKModule ((complexAd I G).comp D.fixedSubgroup.subtype) V}

/-- **Finitely generated compatible modules finite over the centre are Harish-Chandra modules**, for
a real reductive group `G` and the fixed subgroup `K` of a Cartan involution of `G`. -/
theorem IsCompatible.isHarishChandraModule_of_cartanInvolution
    (hι : M.IsCompatible ((LieAlgebra.includeRight ℝ (GroupLieAlgebra I G) ℂ).toLinearMap ∘ₗ
      (D.fixedSubgroup.subtype.groupLieAlgebraMap J I).toLinearMap))
    {s : Finset V} (hs : LieSubmodule.lieSpan ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) (s : Set V) = ⊤)
    [FiniteDimensional ℂ
      (Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) ⧸
        RingHom.ker (centralAction ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) V :
          Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) →+*
            Module.End ℂ V))] :
    M.IsHarishChandraModule := by
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨𝔞, r, π, hr, hπ⟩ := D.exists_isPolarRestriction_complexAd (J := J)
  exact hι.isHarishChandraModule_of_isPolarRestriction
    (isContinuousGFinite_complexAd_comp continuous_subtypeVal) hr hπ hs

end CartanInvolution

end TauCeti.GKModule
