/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.LocallyConstant.Distribution.Basic
public import TauCeti.Algebra.Category.ModuleCat.Smooth.LocallyConstant
import TauCeti.Topology.Spectral.Prespectral

/-!
# Smooth locally constant distributions

The smooth vectors for the locally constant action on module-valued distributions are precisely
those supported on a compact open subset. On a Hausdorff space with a basis of compact opens,
these are exactly the distributions supported on a compact set. This applies in particular to
locally profinite spaces.

## References

* David Hansen, Tasho Kaletha and Jared Weinstein, *On the Kottwitz conjecture for local
  shtuka spaces*, Forum of Mathematics, Pi 10 (2022), Example 4.2.1 and Appendix B.2.
-/

public section

open TopologicalSpace LocallyConstant

namespace TauCeti.LocallyConstantDistribution

variable {R X M : Type*} [TopologicalSpace X] [T2Space X]
  [CommRing R] [AddCommGroup M] [Module R M]

/-- The smooth part of the distribution module consists of distributions supported on a
compact open subset. -/
theorem mem_smoothPart_iff_exists_compactOpen (μ : LocallyConstantDistribution R X M) :
    μ ∈ smoothPart (compactOpenIdeal X R) (LocallyConstantDistribution R X M) ↔
      ∃ U : CompactOpens X, μ.IsSupportedOn (U : Set X) := by
  simp only [mem_smoothPart_compactOpenIdeal_iff, compactOpen_charFn_smul_eq_iff]

/-- On a Hausdorff space with a basis of compact opens, the smooth distributions are exactly
those supported on a compact set. In particular this applies to locally profinite spaces,
using `PrespectralSpace.of_locallyCompactSpace_of_zeroDimensionalSpace`. -/
theorem mem_smoothPart_iff_exists_isCompact [PrespectralSpace X]
    (μ : LocallyConstantDistribution R X M) :
    μ ∈ smoothPart (compactOpenIdeal X R) (LocallyConstantDistribution R X M) ↔
      ∃ K : Set X, IsCompact K ∧ μ.IsSupportedOn K := by
  rw [mem_smoothPart_iff_exists_compactOpen]
  constructor
  · rintro ⟨U, hU⟩
    exact ⟨U, U.isCompact, hU⟩
  · rintro ⟨K, hK, hμ⟩
    obtain ⟨U, hUc, hUo, hKU, -⟩ := PrespectralSpace.exists_isCompact_and_isOpen_between
      hK isOpen_univ (Set.subset_univ K)
    exact ⟨⟨⟨U, hUc⟩, hUo⟩, hμ.mono hKU⟩

end TauCeti.LocallyConstantDistribution
