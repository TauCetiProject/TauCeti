/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GKModule.Compatible
public import TauCeti.RepresentationTheory.GKModule.PolarRestriction.Finiteness
import TauCeti.RepresentationTheory.Compact.Semisimple
import TauCeti.RepresentationTheory.Continuous.GFinite.TensorProduct

/-!
# Finitely generated compatible modules with a central annihilator of finite codimension

Let `K` be a compact Lie group acting continuously on a Lie algebra `𝔤`, and let `M` be a finitely
generated `(𝔤, K)`-module on which `K` acts smoothly, with differential the action of `Lie K`. If
the annihilator of `M` in the centre of `U(𝔤)` has finite codimension and the pair `(𝔤, K)` has a
polar restriction `r : 𝔤 → Q`, `π : 𝔤 → 𝔤` (`Representation.IsPolarRestriction`) with `Q`
finite-dimensional and every `x - π x` in the span of the image of `Lie K`, then `M` is admissible.
The module need not be irreducible; for irreducible modules the condition on the centre is not
needed, see `TauCeti/RepresentationTheory/GKModule/Irreducible/HarishChandra.lean`. Both are applied
to real reductive groups in `TauCeti/RepresentationTheory/GKModule/RealReductive.lean`.

## Main statements

* `TauCeti.GKModule.IsCompatible.isHarishChandraModule_of_isPolarRestriction`: the theorem
  above.

## References

* Harish-Chandra, *Representations of a semisimple Lie group on a Banach space. I*, Trans. Amer.
  Math. Soc. 75 (1953), 185–243.
* N. R. Wallach, *Real Reductive Groups I*, Academic Press (1988), §3.4.
-/

public section

open Representation TauCeti.UniversalEnvelopingAlgebra

namespace TauCeti.GKModule

variable {k 𝔤 : Type*} [RCLike k] [LieRing 𝔤] [LieAlgebra k 𝔤] [Module ℝ 𝔤]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {K : Type*} [TopologicalSpace K] [ChartedSpace H K] [Group K]
  [IsTopologicalGroup K] [CompactSpace K]
  {Ad : Representation k K 𝔤} [Ad.IsLieAction] {V : Type*} [AddCommGroup V] [Module k V]
  [LieRingModule 𝔤 V] [LieModule k 𝔤 V] {M : GKModule Ad V} {ι : GroupLieAlgebra I K →ₗ[ℝ] 𝔤}
  {Q : Type*} [AddCommGroup Q] [Module k Q] [FiniteDimensional k Q]
  {r : 𝔤 →ₗ[k] Q} {π : 𝔤 →ₗ[k] 𝔤}

/-- Let `K` be a compact Lie group acting continuously on `𝔤`, and let `r : 𝔤 → Q`, `π` be a polar
restriction with `Q` finite-dimensional such that every `x - π x` lies in the span of the image of
`Lie K`. **A finitely generated compatible `(𝔤, K)`-module whose annihilator in the centre of `U(𝔤)`
has finite codimension is a Harish-Chandra module.** -/
theorem IsCompatible.isHarishChandraModule_of_isPolarRestriction
    (hι : M.IsCompatible ι) (hAd : Ad.IsContinuousGFinite) (hr : IsPolarRestriction Ad r π)
    (hπ : ∀ x, x - π x ∈ Submodule.span k (Set.range ι)) {s : Finset V}
    (hs : LieSubmodule.lieSpan k 𝔤 (s : Set V) = ⊤)
    [FiniteDimensional k (Subalgebra.center k (UniversalEnvelopingAlgebra k 𝔤) ⧸
      RingHom.ker (centralAction k 𝔤 V :
        Subalgebra.center k (UniversalEnvelopingAlgebra k 𝔤) →+* Module.End k V))] :
    M.IsHarishChandraModule := by
  obtain ⟨E, _, hsE⟩ := exists_finiteDimensional_subrepresentation_of_finset s
    fun v _ ↦ M.isGFinite v
  have := (hAd.symmetricAlgebra.tprod
    (hι.isContinuousGFinite.subrepresentation E)).isSemisimpleRepresentation
  exact hr.isHarishChandraModule E (top_unique (hs ▸ LieSubmodule.lieSpan_mono hsE))
    fun x _ he ↦ hι.lie_mem E (hπ x) he

end TauCeti.GKModule
