/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Representation.Complexification
public import TauCeti.Geometry.Lie.RealReductive.Basic
public import TauCeti.RepresentationTheory.GKModule.Compatible
public import TauCeti.RepresentationTheory.GKModule.InfinitesimalCharacter
public import TauCeti.RepresentationTheory.GKModule.Irreducible.Basic
import TauCeti.RepresentationTheory.GKModule.Irreducible.HarishChandra
import TauCeti.RepresentationTheory.GKModule.PolarRestriction.Compatible
import TauCeti.RepresentationTheory.GKModule.PolarRestriction.RealReductive

/-!
# Harish-Chandra's admissibility theorem for real reductive groups

Let `G` be a real reductive group, `K` the fixed subgroup of a Cartan involution of `G`, and
`𝔤 = ℂ ⊗ Lie G`. This file proves that every irreducible `(𝔤, K)`-module on which `K` acts smoothly,
with differential the action of `Lie K ⊆ 𝔤`, is admissible: each irreducible representation of `K`
occurs in it with finite multiplicity. Neither `G` nor `K` need be connected, and no infinitesimal
character is assumed. The theorems are stated for every compact Lie subgroup `L` of `G` containing
the identity component of `K`, so they cover both `(𝔤, K)`- and `(𝔤, K⁰)`-modules. The same holds
for finitely generated modules, irreducible or not, whose annihilator in the centre of `U(𝔤)` has
finite codimension.

The proofs combine the polar restriction of `G`
(`TauCeti.Lie.CartanInvolution.exists_isPolarRestriction_complexAd`) with the conditional theorems
of `TauCeti/RepresentationTheory/GKModule/Irreducible/HarishChandra.lean` and
`TauCeti/RepresentationTheory/GKModule/PolarRestriction/Compatible.lean`.

## Main statements

* `TauCeti.GKModule.IsIrreducible.hasFiniteMultiplicities_of_cartanInvolution`: **Harish-Chandra's
  admissibility theorem**.
* `TauCeti.GKModule.IsIrreducible.isHarishChandraModule_of_cartanInvolution`: an irreducible
  compatible `(𝔤, K)`-module is a Harish-Chandra module.
* `TauCeti.GKModule.IsCompatible.isHarishChandraModule_of_cartanInvolution`: so is a finitely
  generated compatible `(𝔤, K)`-module whose annihilator in the centre has finite codimension.

## References

* Harish-Chandra, *Representations of a semisimple Lie group on a Banach space. I*, Trans. Amer.
  Math. Soc. 75 (1953), 185–243.
* N. R. Wallach, *Real Reductive Groups I*, Academic Press (1988), §3.4.
-/

public section

open TauCeti.Lie TauCeti.UniversalEnvelopingAlgebra
open scoped ContDiff Manifold TensorProduct

attribute [local instance] ContMDiffMul.boundarylessManifold
  LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

namespace GKModule

variable [IsTopologicalGroup G] {D : CartanInvolution I G}
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {L : Subgroup G} [CompactSpace L] [ChartedSpace H' L]
  [LieGroup J ∞ L]

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra I G) V]
  [LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) V]
  {M : GKModule ((complexAd I G).comp L.subtype) V}

/-- **Harish-Chandra's admissibility theorem.** Let `K` be the fixed subgroup of a Cartan involution
of a real reductive group `G`, and `L` a compact Lie subgroup of `G` containing the identity
component of `K`, for instance `K` itself. Every irreducible `(ℂ ⊗ Lie G, L)`-module compatible with
the inclusion of `Lie L` is admissible. -/
theorem IsIrreducible.hasFiniteMultiplicities_of_cartanInvolution
    (hL : D.fixedSubgroup.ambientConnectedComponentOfOne ≤ L) (hM : M.IsIrreducible)
    (hι : M.IsCompatible ((LieAlgebra.includeRight ℝ (GroupLieAlgebra I G) ℂ).toLinearMap ∘ₗ
      (L.subtype.groupLieAlgebraMap J I).toLinearMap)) :
    M.ρ.HasFiniteMultiplicities := by
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  -- A manifold which is compact is modelled on a finite-dimensional space.
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : FiniteDimensional ℝ E' := .of_locallyCompact_manifold L J
  obtain ⟨𝔞, r, π, hr, hπ⟩ := D.exists_isPolarRestriction_complexAd (J := J) hL
  exact hM.hasFiniteMultiplicities_of_isCompatible_of_isPolarRestriction hι
    ((isContinuousGFinite_complexAd I G).comp continuous_subtypeVal) hr hπ

/-- **Irreducible compatible modules of a real reductive group are Harish-Chandra modules**, for a
compact Lie subgroup `L` of `G` containing the identity component of the fixed subgroup of a Cartan
involution. -/
theorem IsIrreducible.isHarishChandraModule_of_cartanInvolution
    (hL : D.fixedSubgroup.ambientConnectedComponentOfOne ≤ L) (hM : M.IsIrreducible)
    (hι : M.IsCompatible ((LieAlgebra.includeRight ℝ (GroupLieAlgebra I G) ℂ).toLinearMap ∘ₗ
      (L.subtype.groupLieAlgebraMap J I).toLinearMap)) :
    M.IsHarishChandraModule :=
  hM.isHarishChandraModule_iff.2 (hM.hasFiniteMultiplicities_of_cartanInvolution hL hι)

/-- Let `G` be a real reductive group and `L` a compact Lie subgroup of `G` containing the identity
component of the fixed subgroup of a Cartan involution. **A finitely generated compatible
`(ℂ ⊗ Lie G, L)`-module whose annihilator in the centre of `U(ℂ ⊗ Lie G)` has finite codimension is
a Harish-Chandra module.** -/
theorem IsCompatible.isHarishChandraModule_of_cartanInvolution
    (hL : D.fixedSubgroup.ambientConnectedComponentOfOne ≤ L)
    (hι : M.IsCompatible ((LieAlgebra.includeRight ℝ (GroupLieAlgebra I G) ℂ).toLinearMap ∘ₗ
      (L.subtype.groupLieAlgebraMap J I).toLinearMap))
    {s : Finset V} (hs : LieSubmodule.lieSpan ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) (s : Set V) = ⊤)
    [FiniteDimensional ℂ
      (Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) ⧸
        RingHom.ker (centralAction ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) V :
          Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) →+*
            Module.End ℂ V))] :
    M.IsHarishChandraModule := by
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  -- A manifold which is compact is modelled on a finite-dimensional space.
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : FiniteDimensional ℝ E' := .of_locallyCompact_manifold L J
  obtain ⟨𝔞, r, π, hr, hπ⟩ := D.exists_isPolarRestriction_complexAd (J := J) hL
  exact hι.isHarishChandraModule_of_isPolarRestriction
    ((isContinuousGFinite_complexAd I G).comp continuous_subtypeVal) hr hπ hs

end GKModule

end TauCeti
