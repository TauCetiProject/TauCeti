/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Representation.Complexification
public import TauCeti.RepresentationTheory.GKModule.InfinitesimalCharacter
import TauCeti.Geometry.Lie.EnvelopingAlgebra.Center
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Infinitesimal characters of `(𝔤, K)`-modules for `K` in the identity component

Let `G` be a real Lie group, `𝔤` its complexified Lie algebra, and `K` a group mapping to `G`. If
the image of `K` lies in the identity component of `G`, in particular if `G` is connected, then the
adjoint action of `K` fixes the centre `Z(U(𝔤))` pointwise, so the action of `Z(U(𝔤))` on a
`(𝔤, K)`-module commutes with `K`. By Schur's lemma an irreducible admissible `(𝔤, K)`-module has an
infinitesimal character.

The assumption on `K` cannot be omitted from the statement about the centre: for `G = O(2)` the Lie
algebra is abelian, so `Z(U(𝔤)) = U(𝔤)`, and a reflection acts on `𝔤` by `-1`. Accordingly the
two-dimensional irreducible representations of `O(2)` have no infinitesimal character.

## Main results

* `TauCeti.GKModule.map_centralAction_of_mem_connectedComponent`: the centre of `U(𝔤)` commutes with
  the elements of `K` mapping to the identity component of `G`.
* `TauCeti.GKModule.IsIrreducible.exists_hasInfinitesimalCharacter_of_mem_connectedComponent`,
  `TauCeti.GKModule.IsIrreducible.exists_hasInfinitesimalCharacter_of_preconnectedSpace`: the
  infinitesimal character of an irreducible admissible module.

## References

* J. Bernstein and B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, Israel J.
  Math. 199 (2014), 45–111, §4.1.
-/

public section

namespace TauCeti.GKModule

open Representation TauCeti.Lie
open scoped ContDiff Manifold TensorProduct

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {K : Type*} [Monoid K] {j : K →* G}
  {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra I G) V]
  [LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) V]

/-- The centre of `U(𝔤)` acts on a `(𝔤, K)`-module by operators commuting with every `g ∈ K` that
maps to the identity component of `G`. -/
theorem map_centralAction_of_mem_connectedComponent (M : GKModule ((complexAd I G).comp j) V)
    {g : K} (hg : j g ∈ connectedComponent (1 : G))
    (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))) (v : V) :
    M.ρ g (UniversalEnvelopingAlgebra.centralAction ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) V z v) =
      UniversalEnvelopingAlgebra.centralAction ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) V z (M.ρ g v) :=
  M.map_centralAction_of_map_eq (by
    rw [toLieHom_comp]
    exact map_complexAd_eq_self_of_mem_connectedComponent_of_mem_center hg z.property) v

/-- **An irreducible admissible `(𝔤, K)`-module has an infinitesimal character** when `K` maps to
the identity component of `G`. -/
theorem IsIrreducible.exists_hasInfinitesimalCharacter_of_mem_connectedComponent
    {M : GKModule ((complexAd I G).comp j) V} (hM : M.IsIrreducible)
    (hadm : M.ρ.HasFiniteMultiplicities) (hj : ∀ g, j g ∈ connectedComponent (1 : G)) :
    ∃ χ : Subalgebra.center ℂ
        (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) →ₐ[ℂ] ℂ,
      UniversalEnvelopingAlgebra.HasInfinitesimalCharacter ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) V χ :=
  hM.exists_hasInfinitesimalCharacter hadm fun g z ↦
    M.map_centralAction_of_mem_connectedComponent (hj g) z

/-- **An irreducible admissible `(𝔤, K)`-module has an infinitesimal character** when `G` is
connected. -/
theorem IsIrreducible.exists_hasInfinitesimalCharacter_of_preconnectedSpace [PreconnectedSpace G]
    {M : GKModule ((complexAd I G).comp j) V} (hM : M.IsIrreducible)
    (hadm : M.ρ.HasFiniteMultiplicities) :
    ∃ χ : Subalgebra.center ℂ
        (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) →ₐ[ℂ] ℂ,
      UniversalEnvelopingAlgebra.HasInfinitesimalCharacter ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) V χ :=
  hM.exists_hasInfinitesimalCharacter_of_mem_connectedComponent hadm fun g ↦ by
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact Set.mem_univ _

end TauCeti.GKModule
