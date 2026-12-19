/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Conjugation.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree.Module

/-!
# Semilinearity of conjugation on first continuous cohomology

The conjugation action on first cohomology inherits a semilinear scalar relation
from the action on the coefficient module. When the ambient group acts linearly over a
coefficient semiring, this action is a representation whose kernel contains the normal
subgroup. It therefore factors through the quotient group and transports to any isomorphic
quotient specified by a surjective homomorphism.
-/

public section

namespace TauCeti.ContCohomology

variable {G M : Type*} [Group G] [TopologicalSpace G]
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]

section Conjugation

variable [SeparatelyContinuousMul G]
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

section LinearConjugation

variable [SeparatelyContinuousMul G]
variable {k : Type*} [Semiring k] [Module k M] [SMulCommClass G k M] [ContinuousConstSMul k M]
  (U : Subgroup G) [U.Normal]

/-- Conjugation induces a linear representation of the ambient group on first cohomology. -/
noncomputable def conjRepresentation : Representation k G (H1 U M) where
  toFun g :=
    { toFun := explicitConj1 U g
      map_add' := map_add (explicitConj1 U g)
      map_smul' := fun a x ↦ explicitConj1_smul_of_semilinear U g a a
        (fun m ↦ smul_comm g a m) x }
  map_one' := LinearMap.ext fun x ↦ DFunLike.congr_fun (explicitConj1_one (M := M) U) x
  map_mul' g h := LinearMap.ext fun x ↦ DFunLike.congr_fun (explicitConj1_mul (M := M) U g h) x

/-- The linear representation acts by conjugation of cohomology classes. -/
@[simp]
theorem conjRepresentation_apply (g : G) (x : H1 U M) :
    conjRepresentation (k := k) U g x = explicitConj1 U g x := by
  rw [conjRepresentation]
  rfl

/-- Inner conjugation by the subgroup is trivial on its first cohomology. -/
theorem le_ker_conjRepresentation : U ≤ (conjRepresentation (k := k) (M := M) U).ker := by
  intro g hg
  apply MonoidHom.mem_ker.mpr
  apply LinearMap.ext
  intro x
  rw [conjRepresentation_apply]
  exact DFunLike.congr_fun (explicitConj1_eq_id_of_mem (M := M) U ⟨g, hg⟩) x

end LinearConjugation

end TauCeti.ContCohomology

namespace TauCeti

open ContCohomology

variable {G M : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]
  {k : Type*} [Semiring k] [Module k M] [SMulCommClass G k M] [ContinuousConstSMul k M]
  {N : Subgroup G} [N.Normal]

/-- The linear conjugation representation on first cohomology factors through the quotient
because inner conjugation by the normal subgroup fixes all classes. -/
noncomputable def h1ConjRepresentation : Representation k (G ⧸ N) (H1 N M) :=
  letI : Representation.IsTrivial ((conjRepresentation (k := k) (M := M) N).comp N.subtype) :=
    ⟨fun n ↦ MonoidHom.mem_ker.mp (le_ker_conjRepresentation (k := k) (M := M) N n.property)⟩
  (conjRepresentation (k := k) (M := M) N).ofQuotient N

/-- The quotient representation evaluated on the class of `g` is conjugation by `g`. -/
@[simp]
theorem h1ConjRepresentation_quotient_mk_apply (g : G) (x : H1 N M) :
    h1ConjRepresentation (k := k) (N := N) (g : G ⧸ N) x = explicitConj1 N g x := by
  rw [h1ConjRepresentation, Representation.ofQuotient_coe_apply, conjRepresentation_apply]

end TauCeti

namespace TauCeti.ContCohomology

variable {G M : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]
  {k Γ : Type*} [Semiring k] [Group Γ] [Module k M]
  [SMulCommClass G k M] [ContinuousConstSMul k M]
  (U : Subgroup G) [U.Normal]
  (γ : G →* Γ) (hγ : Function.Surjective γ) (hker : U = γ.ker)

/-- The linear conjugation representation on first cohomology transported to the target of a
surjective homomorphism whose kernel is the subgroup. -/
noncomputable def quotientConjRepresentation : Representation k Γ (H1 U M) :=
  (h1ConjRepresentation (k := k) (M := M) (N := U)).comp
    (QuotientGroup.liftEquiv U hγ hker).symm.toMonoidHom

/-- The transported representation evaluated at the image of an ambient element acts by
conjugation of cohomology classes. -/
@[simp]
theorem quotientConjRepresentation_apply (g : G) (x : H1 U M) :
    quotientConjRepresentation (k := k) U γ hγ hker (γ g) x = explicitConj1 U g x := by
  have he : (QuotientGroup.liftEquiv U hγ hker).symm (γ g) = (g : G ⧸ U) := by
    apply (QuotientGroup.liftEquiv U hγ hker).injective
    rw [MulEquiv.apply_symm_apply, QuotientGroup.liftEquiv_mk]
  rw [quotientConjRepresentation, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, he,
    h1ConjRepresentation_quotient_mk_apply]

end TauCeti.ContCohomology
