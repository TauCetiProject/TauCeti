/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Conjugation.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree.Module

/-!
# Semilinearity of conjugation on first continuous cohomology

The conjugation action on first cohomology inherits a semilinear scalar relation
from the action on the coefficient module.
-/

public section

namespace TauCeti.ContCohomology

variable {G M : Type*} [Group G] [TopologicalSpace G]
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]

section Conjugation

variable [IsTopologicalGroup G]
variable {L : Type*} [Semiring L] [Module L M] [ContinuousConstSMul L M]
  (U : Subgroup G) [U.Normal] [SMulCommClass U L M]

/-- Conjugation of cohomology classes inherits the semilinearity of conjugation on coefficients. -/
theorem explicitConj1_smul_of_semilinear (g : G) (a b : L)
    (h : ∀ m : M, g • (a • m) = b • (g • m)) (x : H1 U M) :
    explicitConj1 U g (a • x) = b • explicitConj1 U g x := by
  induction x using QuotientAddGroup.induction_on with
  | H c =>
    simp only [H1.smul_mk, explicitConj1_apply_eq_smul, smul_mk]
    apply congrArg (fun z : Z1 U M ↦ (z : H1 U M))
    apply Subtype.ext
    funext n
    simp only [cocyclesMap1_apply, DistribSMul.toAddMonoidHom_apply, Pi.smul_apply]
    exact h _

end Conjugation

end TauCeti.ContCohomology
