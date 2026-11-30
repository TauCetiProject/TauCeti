/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Coefficients.Localization.Padic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.TopHomologySequence

/-!
# The sequence `T → V → W` and the torsion of lattice cohomology

Let `G` be a compact group, `T` a finitely generated topological `ℤ_p`-module with a continuous
`G`-action, `V = T ⊗ ℚ_p` with its `ℚ_p`-module topology, and `0 → T → V → W → 0` a topologically
short exact sequence of topological representations (`CategoryTheory.ShortComplex.TopShortExact`)
whose first map `ι : T → V` has bijective scalar extension `ℚ_p ⊗ T → V`. For instance `T` is open
in `V`, `W = V/T` is discrete, and every set-theoretic section of `V → W` is continuous
(`CategoryTheory.ShortComplex.TopShortExact.of_discreteTopology`).

The long exact sequence of continuous cohomology identifies the image of the connecting map
`δ : Hⁿ(G, W) → Hⁿ⁺¹(G, T)` with the kernel of `Hⁿ⁺¹(G, T) → Hⁿ⁺¹(G, V)`, which is the torsion
submodule of `Hⁿ⁺¹(G, T)` because `Hⁿ⁺¹(G, V)` is the rationalisation of `Hⁿ⁺¹(G, T)`
(`TauCeti.ContinuousCohomology.ker_coeffMap_eq_torsion`). In degree `0` this is the exact sequence
`V^G → W^G → H¹(G, T)_tors → 0` (Rubin, *Euler Systems*, Chapter I, §2, Lemma 2.2(ii)).

## Main results

* `CategoryTheory.ShortComplex.TopShortExact.of_discreteTopology`: a short complex with a
  topological embedding as first map, exact in the middle, with surjective second map onto a
  discrete term and a jointly continuous action on the middle term is topologically short exact.
* `TauCeti.ContinuousCohomology.range_delta_eq_torsion`: the image of
  `δ : Hⁿ(G, W) → Hⁿ⁺¹(G, T)` is the torsion submodule of `Hⁿ⁺¹(G, T)`.
* `TauCeti.ContinuousCohomology.exists_delta_eq_iff_exists_pow_smul_eq_zero`: elementwise, a class
  in `Hⁿ⁺¹(G, T)` is in the image of `δ` exactly when a power of `p` kills it.

## References

* K. Rubin, *Euler Systems*, Annals of Mathematics Studies 147, Princeton University Press (2000),
  Chapter I, §2, Lemma 2.2(ii).
-/

public section

open CategoryTheory TopRep Topology

namespace CategoryTheory.ShortComplex.TopShortExact

universe u v

variable {R : Type u} [Ring R] [TopologicalSpace R] {G : Type v} [Group G] [TopologicalSpace G]

/-- **Discrete quotients.** A short complex of topological representations is topologically short
exact as soon as its first map is a topological embedding, it is exact at the middle term, its
second map is surjective onto a discrete term and `G` acts jointly continuously on the middle term:
every set-theoretic section of the second map is continuous. -/
theorem of_discreteTopology {S : ShortComplex (TopRep.{v} R G)} [DiscreteTopology S.X₃]
    (hf : IsEmbedding S.f.hom) (hexact : Function.Exact S.f.hom S.g.hom)
    (hg : Function.Surjective S.g.hom)
    (hρ : Continuous fun p : G × S.X₂ ↦ S.X₂.ρ p.1 p.2) : S.TopShortExact where
  isEmbedding_f := hf
  exact := hexact
  exists_continuous_section :=
    ⟨Function.surjInv hg, continuous_of_discreteTopology, Function.surjInv_eq hg⟩
  continuous_ρ₂ := hρ

end CategoryTheory.ShortComplex.TopShortExact

namespace TauCeti.ContinuousCohomology

open _root_.ContinuousCohomology

universe v

variable {p : ℕ} [Fact p.Prime] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] {S : ShortComplex (TopRep.{v} ℤ_[p] G)} [Module ℚ_[p] S.X₂]
  [IsScalarTower ℤ_[p] ℚ_[p] S.X₂] [IsModuleTopology ℚ_[p] S.X₂] [Module.Finite ℤ_[p] S.X₁]
  (hS : S.TopShortExact) (hι : Function.Bijective (S.f.hom.toLinearMap.liftBaseChange ℚ_[p]))
include hι

/-- **The image of the connecting map is the torsion.** For a topologically short exact sequence
`0 → T → V → W → 0` with `ℚ_p ⊗ T → V` bijective, the image of the connecting map
`δ : Hⁿ(G, W) → Hⁿ⁺¹(G, T)` is the torsion submodule of `Hⁿ⁺¹(G, T)`: it is the kernel of
`Hⁿ⁺¹(G, T) → Hⁿ⁺¹(G, V)`, the rationalisation map. In degree `0` this gives the exact sequence
`V^G → W^G → H¹(G, T)_tors → 0`, the first part being `TopShortExact.longExact_exact₃`. -/
theorem range_delta_eq_torsion (n : ℕ) :
    LinearMap.range (hS.delta n).hom =
      Submodule.torsion ℤ_[p] (continuousCohomology (n + 1) S.X₁) := by
  ext x
  rw [LinearMap.mem_range, ← ker_coeffMap_eq_torsion hι (n + 1), LinearMap.mem_ker]
  exact ((hS.longExact_exact₁ n) x).symm

/-- A class in `Hⁿ⁺¹(G, T)` is the image under the connecting map of a class in `Hⁿ(G, W)` exactly
when a power of `p` kills it. -/
theorem exists_delta_eq_iff_exists_pow_smul_eq_zero (n : ℕ)
    (x : continuousCohomology (n + 1) S.X₁) :
    (∃ y, hS.delta n y = x) ↔ ∃ k : ℕ, (p : ℤ_[p]) ^ k • x = 0 := by
  rw [← coeffMap_eq_zero_iff hι (n + 1)]
  exact ((hS.longExact_exact₁ n) x).symm

end TauCeti.ContinuousCohomology
