/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import
  TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.GroupExtension
public import
  TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.ContinuousMulEquiv
import Mathlib.Topology.Separation.Connected
import TauCeti.Algebra.Group.Subgroup.Prod
import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv
import TauCeti.Topology.Algebra.ContinuousMulEquiv

/-!
# Cohomological dimension of a product of profinite groups

For profinite groups `G` and `H` and any `p : ℕ`, `TauCeti.cohomologicalDimensionAt_prod_le`
bounds the cohomological dimension at `p` of `G × H` by the sum of those of `G` and `H`.
This is the product step in the rank bound of Scholze, *Étale cohomology of diamonds*,
Proposition 21.16, p. 127.
-/

public section

namespace TauCeti

universe u

variable {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H]

/-- For profinite groups `G` and `H` and any `p : ℕ`, the inequality
`cd_p (G × H) ≤ cd_p G + cd_p H` holds in `ℕ∞`. -/
theorem cohomologicalDimensionAt_prod_le (p : ℕ) :
    cohomologicalDimensionAt.{u} p (G × H) ≤
      cohomologicalDimensionAt.{u} p G + cohomologicalDimensionAt.{u} p H := by
  let f := ContinuousMonoidHom.fst G H
  let g := (MulEquiv.refl (G × H)).kerFstEquivSnd (f := f.toMonoidHom) rfl
  have hg : Continuous g := by
    have h : ⇑g = fun x : f.ker ↦ x.val.2 := by
      funext x
      exact (MulEquiv.refl (G × H)).kerFstEquivSnd_apply (f := f.toMonoidHom) rfl x
    rw [h]
    exact continuous_snd.comp continuous_subtypeVal
  have : CompactSpace f.ker := isCompact_iff_compactSpace.mp f.isClosed_ker.isCompact
  let e := ContinuousMulEquiv.ofBijectiveOfCompact g hg g.bijective
  let q := f.quotientKerEquivOfSurjective Prod.fst_surjective
  calc
    _ ≤ cohomologicalDimensionAt.{u} p f.ker + cohomologicalDimensionAt.{u} p ((G × H) ⧸ f.ker) :=
      cohomologicalDimensionAt_le_add_quotient (p := p) f.isClosed_ker
    _ = cohomologicalDimensionAt.{u} p H + cohomologicalDimensionAt.{u} p G :=
      congrArg₂ (· + ·) (cohomologicalDimensionAt_congr e) (cohomologicalDimensionAt_congr q)
    _ = _ := add_comm _ _

end TauCeti
