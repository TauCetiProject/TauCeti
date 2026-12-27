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
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv
import TauCeti.Topology.Algebra.ContinuousMulEquiv

/-!
# Cohomological dimension of a product of profinite groups

`TauCeti.cohomologicalDimensionAt_le_add_prod` bounds the dimension of a product by the sum of
the dimensions of the factors. This is the product step in the rank bound of Scholze,
*Étale cohomology of diamonds*, Proposition 21.16, p. 127. The theorem concerns arbitrary
profinite factors and leaves the identification of the tame inertia characters to the application.
-/

public section

namespace TauCeti

universe u

variable {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G] [TotallyDisconnectedSpace G] [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] [T2Space H] [CompactSpace H] [TotallyDisconnectedSpace H]

/-- The kernel of the first projection is the second factor and the quotient is the first.
Thus `cd_p (G × H) ≤ cd_p G + cd_p H`. -/
theorem cohomologicalDimensionAt_le_add_prod (p : ℕ) :
    cohomologicalDimensionAt.{u} p (G × H) ≤
      cohomologicalDimensionAt.{u} p G + cohomologicalDimensionAt.{u} p H := by
  let f := ContinuousMonoidHom.fst G H
  let g := (MonoidHom.snd G H).comp f.ker.subtype
  have hbij : Function.Bijective g := by
    constructor
    · intro x y h
      exact Subtype.ext (Prod.ext (x.property.trans y.property.symm) h)
    · exact fun y ↦ ⟨⟨(1, y), rfl⟩, rfl⟩
  have : CompactSpace f.ker := isCompact_iff_compactSpace.mp f.isClosed_ker.isCompact
  let e := ContinuousMulEquiv.ofBijectiveOfCompact g
    (continuous_snd.comp continuous_subtypeVal) hbij
  let q := ContinuousMulEquiv.quotientKerEquivOfSurjective f.toMonoidHom
    (isOpenMap_fst.isStrictMap continuous_fst) (fun x ↦ ⟨(x, 1), rfl⟩)
  calc
    _ ≤ cohomologicalDimensionAt.{u} p f.ker + cohomologicalDimensionAt.{u} p ((G × H) ⧸ f.ker) :=
      cohomologicalDimensionAt_le_add_quotient (p := p) f.isClosed_ker
    _ = _ := by
      rw [cohomologicalDimensionAt_congr e, cohomologicalDimensionAt_congr q, add_comm]

end TauCeti
